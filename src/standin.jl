# The opaque stand-in and the check of a method at it (the design of fully typed packages, rule 7; its implementation
# plan §3.2; traits §14.1; compiler §7.1). Built from FT-0's audit tool (`experiments/implementation/ft-audit/`).
#
# A method is checked at its check signature: the box at an argument at a trait, an opaque stand-in at each open
# variable, concrete types as written. A variable is parametric where the code calls nothing that needs a method at
# its stand-in. A type test on a stand-in in the checked module's own code narrows it, branch by branch; in code
# followed into Base or a plain package the tests met are listed ("rests on …").

"""
    Opaque{N}

The opaque stand-in for an open variable (rule 7): a concrete type with no method but those at `Any`, one `N` per
variable, so that two variables do not unify. Mutable, so that `x === y` at two of its values does not fold, as it
would at a singleton. Inference reads a value of it as one known by its set (compiler §7.1): a declared function's call
that takes one has the declared result.
"""
mutable struct Opaque{N} end

"""
    OpaqueBits{N}

The second stand-in: immutable, with a field, so that a test of layout (`isbitstype(T)`, `ismutable(x)`) takes the
branch `Opaque{N}` does not. The check reads a variable at it where a test of layout is met in code it lists.
"""
struct OpaqueBits{N}
    x::UInt64
end

# the runtime's bit (compiler §7.1): set where the type is defined, kept by the image
_set_standin(@nospecialize(T)) = (try ccall(:jl_set_standin, Cvoid, (Any,), T) catch end; T)
_set_standin(Opaque)
_set_standin(OpaqueBits)

"Whether `T` is a stand-in: `Opaque{N}`, `OpaqueBits{N}`, or a fresh stand-in under an abstract type."
is_standin(@nospecialize(T)) = standin_id(T) != 0

# A stand-in for a tuple type that is no value's (the arguments of a `Callable` whose signature is not stated): its elements' number is not
# known, nor any of their types, and it is under `Tuple`
tuple_standin(k::Int) = (T = Tuple{Opaque{k}, Vararg{Opaque{k}}}; _UNDER_OF[T] = (Tuple, k); T)

# The module the fresh stand-ins under an abstract type, and the check's entries, are defined in
module StandIns end

const _UNDER = Dict{Tuple{Any,Int},Any}()       # (abstract type S, number) => a fresh stand-in under S
const _UNDER_OF = IdDict{Any,Tuple{Any,Int}}()  # the reverse
const _NEXT_STANDIN = Ref(100_000)               # the fresh numbers (narrowed variables, values read from a place)
_fresh_number() = (_NEXT_STANDIN[] += 1)

"""
    opaque_under(S, k) -> Type or nothing

A fresh stand-in under the abstract type `S` for the variable numbered `k`: a `mutable struct <: S` with `S`'s generic
methods only.
"""
function opaque_under(@nospecialize(S), k::Int)
    get!(_UNDER, (S, k)) do
        name = Symbol("Opaque_", k, "_under_", replace(string(S), r"[^A-Za-z0-9]" => "")[1:min(end, 40)])
        T = try _unbound_type(name, S) catch; nothing end
        T === nothing || (_UNDER_OF[T] = (S, k); _set_standin(T))
        T
    end
end
# A `mutable struct <: S end` made with no binding (traits §14.1, the check leaves nothing in the world): lowering's
# builtins, called directly, define no global, so they work while another package's module is closed to evaluation
function _unbound_type(name::Symbol, @nospecialize(S))
    T = Core._structtype(StandIns, name, Core.svec(), Core.svec(), Core.svec(), true, 0)
    Core._setsuper!(T, S)
    return Core._typebody!(false, T, Core.svec())
end

"The number of the variable a stand-in stands for, or 0."
function standin_id(@nospecialize(T))
    T isa DataType || return 0
    (T.name === _OPAQUE_NAME || T.name === _BITS_NAME) && return (k = T.parameters[1]; k isa Int ? k : 0)   # (two joined: no number)
    u = get(_UNDER_OF, T, nothing)
    return u === nothing ? 0 : u[2]
end
const _OPAQUE_NAME = (Opaque.body::DataType).name
const _BITS_NAME = (OpaqueBits.body::DataType).name

"The numbers of the stand-ins that occur in `T`, at any depth."
function standins_in(@nospecialize(T), acc::Set{Int} = Set{Int}(), depth::Int = 0)
    depth > 12 && return acc
    if T isa CC.Const
        v = T.val
        standins_in(v isa Type ? v : typeof(v), acc, depth + 1)
        return acc
    end
    T isa TypeVar && return standins_in(T.ub, acc, depth + 1)
    T isa Core.TypeofVararg && return (isdefined(T, :T) && standins_in(T.T, acc, depth + 1); acc)
    T = try CC.widenconst(T) catch; return acc end
    if T isa DataType
        k = standin_id(T)
        k != 0 && (push!(acc, k); return acc)
        for p in T.parameters
            p isa Type && standins_in(p, acc, depth + 1)
            p isa TypeVar && standins_in(p.ub, acc, depth + 1)
            p isa Core.TypeofVararg && isdefined(p, :T) && standins_in(p.T, acc, depth + 1)
        end
    elseif T isa Union
        standins_in(T.a, acc, depth + 1); standins_in(T.b, acc, depth + 1)
    elseif T isa UnionAll
        standins_in(T.body, acc, depth + 1)
    end
    return acc
end
mentions_standin(@nospecialize(T)) = !isempty(standins_in(T))

# --- types: traits, contracts, rule 6 --------------------------------------------------------------------------------

_istrait_type(@nospecialize(T)) = _trait_of(T) !== nothing
_has_contract(@nospecialize(T)) = (u = Base.unwrap_unionall(T); u isa DataType && ccall(:jl_has_contract, Cint, (Any,), u) != 0)
_is_operation_fn(@nospecialize(F)) = F isa DataType && F <: Function && isdefined(F.name, :singletonname) &&
    ccall(:jl_binding_open_operation_p, Cint, (Any, Any), F.name.module, F.name.singletonname) != 0
const _KEPT_NAMES = (Base.unwrap_unionall(Core.Dynamic).name, Base.unwrap_unionall(Compiled).name)
_has_free(@nospecialize(T)) = T isa Type && Base.has_free_typevars(T)

"""
    is_declared_type(T; top = false) -> Bool

Rule 6: whether `T` is built from concrete types, traits, types with a contract (`IO`: its operations' results are
what the contract declares) and `where` variables, each parameter bound at every depth: `Vector{Any}`,
`Vector{Real}` and `AbstractVector{T}` are not. A trait with an open parameter (`Vector{Column}`) counts: its parameter
is an existential variable, which rule 7 checks at fresh stand-ins. A union of at most four such types counts.
A struct's parameter that none of its fields mentions may be `Any` (a `Table{Any}` whose schema is not stated): the type
is concrete, and no value read from it is of an unknown type.
`top`: an argument's own type, where `Any` is an implicit variable (an untyped argument).
"""
function is_declared_type(@nospecialize(T); top::Bool = false, depth::Int = 0)
    depth > 10 && return true
    T isa TypeVar && return true                       # a variable: rule 7 decides
    T isa Type || return true                          # a value parameter (an Int, a Symbol)
    T === Any && return top
    T === Union{} && return false
    T isa Core.TypeofVararg && return isdefined(T, :T) ? is_declared_type(T.T; top, depth = depth + 1) : top
    if T isa Union
        ts = Base.uniontypes(T)
        return length(ts) <= 4 && all(t -> is_declared_type(t; depth = depth + 1), ts)
    end
    if T isa UnionAll
        _istrait_type(T) && return true                # a trait with an open parameter: an existential variable
        return is_declared_type(Base.unwrap_unionall(T); top, depth = depth + 1)
    end
    T isa DataType || return false
    (_istrait_type(T) || _has_contract(T) || T <: Core.Dynamic || is_standin(T)) && return true
    T <: Type && return all(p -> is_declared_type(p; depth = depth + 1), T.parameters)
    isabstracttype(T) && return false
    return all(i -> is_declared_type(T.parameters[i]; depth = depth + 1) || (T.parameters[i] === Any && _in_no_field(T, i)), eachindex(T.parameters))
end
# whether no field of the struct `T` mentions its parameter `i` (a type of Core's holds more than its fields say: `Memory{Any}`)
function _in_no_field(T::DataType, i::Int)
    (isstructtype(T) && T.name.module !== Core) || return false
    u = Base.unwrap_unionall(T.name.wrapper)::DataType
    v = u.parameters[i]
    v isa TypeVar || return false
    return !any(F -> Base.has_typevar(F, v), fieldtypes(u)) && !any(p -> p isa TypeVar && p !== v && Base.has_typevar(p.ub, v), u.parameters)
end

# --- the check signature ---------------------------------------------------------------------------------------------

"""
    StandInVar

A variable of a method at its check signature: a `where` variable, an untyped argument, a trait's parameter the
signature leaves open, or the open parameter of a trait at a place (an existential, `kind` `:place`). `kind`:
`:trait` (bounded by a trait; read at its box), `:member` (bounded by a trait with a same-type operation; at a fresh
`mutable struct <: X`, which the compiler reads as a member of `X`), `:open` (at `Opaque{k}`), `:under` (bounded by an abstract type that is
no trait; at a fresh `mutable struct <: S`), `:contract` (a type with a contract, `IO`; read at the type),
`:concrete`, `:count` (a vararg's length), `:place`.
"""
mutable struct StandInVar
    k::Int
    name::String
    kind::Symbol
    bound::Any
    standin::Any
end

mutable struct _SigBuild
    vars::Vector{StandInVar}
    next::Int
    overrides::Dict{Int,Any}
    unhandled::Vector{String}
    members::Bool       # a variable bounded by a trait with a same-type operation at a stand-in under it (not at a place)
    counts::Bool        # (the bounds check) a number of elements stays open, as Julia writes it (`Vararg{T}`), and a variable under a trait
                        # that stands inside a type is at a stand-in; else a number is read at one, a variable at its box (the present check)
end
_SigBuild(overrides = Dict{Int,Any}(); members::Bool = true, counts::Bool = false) = _SigBuild(StandInVar[], 0, overrides, String[], members, counts)

# Whether the trait instance `X`, or a supertrait, has a same-type operation (traits §14.1, T-199): an operation whose
# result is `Self` beside a receiver typed `Self`, or that types two arguments `Self` (`a + b::Self`, `one(a)::Self`),
# read from the marks of the compiler's entries (compiler §7.1).
function _same_type_trait(@nospecialize(X))
    u = Base.unwrap_unionall(X)
    # (a trait instance; an intersection keeps its box, traits T-200: a stand-in declared under `All{X, Y}` is no subtype
    # of its components)
    (u isa DataType && isabstracttype(u) && !_has_free(X) && istrait(u)) || return false
    return CC.same_type_set(X) || _at_type_trait(X)
end
# Whether it has an operation at the type (`tryparse(::Type{Self}, s)::Union{Nothing, Self}`): the box has none, since its type
# says no member's, so a variable of the trait is read at a stand-in, a member's type.
function _at_type_trait(@nospecialize(X))
    es = Any[]
    CC.operation_entries!(es, Any, X, 0)
    for e in es
        (length(e::Core.SimpleVector) >= 5 && e[2] isa UnionAll) || continue
        ps = (Base.unwrap_unionall(e[2])::DataType).parameters
        for i in 2:length(ps)
            p = ps[i]
            (e[5]::Int) & (1 << (i - 1)) != 0 && p isa DataType && p.name === Type.body.name && p.parameters[1] isa TypeVar && return true
        end
    end
    return false
end

# The stand-in of a variable bounded by the trait instance `Xc` (traits §14.1): where the trait has a same-type operation, or
# one at the type,
# one opaque stand-in declared under it, which the compiler reads as a member (compiler §7.1), so that two values of the
# variable are of one type, as at every member (`length(xs) + one(length(xs))` at `HasLength`'s `L`, `a + b` at
# `T <: Arithmetic`); else the box, a value known by its trait. A narrowed variable takes its override.
# `inside`: the variable stands inside a type (`Wr{T}`, `Vector{T}`). The box is right for a value, whose member the box forwards to;
# inside a type it is none of the members' types: `Wr{Dynamic{X}}` is one type, and what holds at `Wr{Int}`, a membership or a
# method of its own, is not seen there (findings 418, 420). (But under a `Callable`: a function is kept in its box or its wrapper, which
# the code may ask, `F <: Dynamic`; and under an intersection, where no stand-in stands, traits T-200.)
function _bounded_standin!(b::_SigBuild, vv::StandInVar, @nospecialize(Xc); inside::Bool = true)
    o = get(b.overrides, vv.k, nothing)
    if b.members && (b.counts && inside && !_is_all(Xc) && !_is_callable(Xc) || _same_type_trait(Xc))
        S = o === nothing ? opaque_under(Xc, vv.k) : o
        if S !== nothing
            vv.kind = :member
            vv.bound = Xc
            return vv.standin = S
        end
    end
    # (an intersection's members too are traits at some parameters: `All{Src, Named{Symbol}}` is read at `All{Src{U}, Named{Symbol}}`,
    # whose box is a member of it)
    if Xc isa DataType && Xc.name === Base.unwrap_unionall(Core.All).name && any(c -> c isa UnionAll, _components(Xc))
        cs = Any[_close_trait!(b, c, vv.name) for c in _components(Xc)]
        any(isnothing, cs) || (Xc = Core.All{Tuple{cs...}})
    end
    return vv.standin = Core.Dynamic{Xc}
end

function _newvar!(b::_SigBuild, name, kind::Symbol, @nospecialize(bound))
    b.next += 1
    k = b.next
    s = get(b.overrides, k, nothing)
    if s === nothing
        s = kind === :open ? Opaque{k} :
            kind === :under ? opaque_under(bound, k) :
            bound
    end
    v = StandInVar(k, string(name), kind, bound, s)
    push!(b.vars, v)
    return v
end

# the box of a trait, its open parameters at stand-ins (or boxes, where a parameter is bounded by a trait)
function _close_trait!(b::_SigBuild, @nospecialize(X), label)
    while X isa UnionAll
        v = X.var
        ub = v.ub
        val = if _istrait_type(ub)
            vv = _newvar!(b, "$(v.name) of $label", :trait, ub)
            Xc = _close_trait!(b, ub, "$(v.name) of $label")
            Xc === nothing ? nothing : _bounded_standin!(b, vv, Xc)
        elseif ub === Any
            _newvar!(b, "$(v.name) of $label", :open, Any).standin
        elseif ub isa Type && isabstracttype(ub) && !_has_free(ub)
            _newvar!(b, "$(v.name) of $label", :under, ub).standin
        elseif ub isa Type && Base.isdispatchelem(ub)
            ub
        elseif ub === Tuple
            # (`f::Callable`, a function kept before its signature is known: at a signature of its own, of one argument, as an
            # argument at `Tuple` is read; no call the code makes of it is at that one)
            b.counts ? tuple_standin(_newvar!(b, "$(v.name) of $label", :open, Any).k) : Tuple{_newvar!(b, "$(v.name) of $label", :open, Any).standin}
        else
            push!(b.unhandled, "parameter $(v.name) of $label bounded by $ub"); nothing
        end
        val === nothing && return nothing
        X = try X{val} catch; push!(b.unhandled, "parameter $(v.name) of $label"); return nothing end
    end
    return X
end

# any number of elements: two of them are of two types where the type written says no more (`xs...`), of one at a variable (`xs::T...`)
function _check_elements!(b::_SigBuild, @nospecialize(p), label, depth::Int = 0)
    x, y = _check_arg!(b, p, label, depth), _check_arg!(b, p, label, depth)
    return x === nothing ? nothing : Vararg{Union{x, y}}
end

# an argument's type at the check: the box at a trait, a stand-in at an implicit variable, a type under an abstract type
function _check_arg!(b::_SigBuild, @nospecialize(p), label, depth::Int = 0)
    depth > 6 && return p
    p isa TypeVar && return _upper(p)
    p isa DataType && p <: Core.Dynamic && return p
    X = _box_trait(p)
    if X !== nothing
        vv = _newvar!(b, label, :trait, X)
        Xc = _close_trait!(b, X, label)
        Xc === nothing && return nothing
        D = try Core.Dynamic{Xc} catch; push!(b.unhandled, "box of $X"); return nothing end
        vv.standin = D
        return D
    end
    p === Any && return _newvar!(b, label, :open, Any).standin
    if p isa Union
        arms = Any[_check_arg!(b, t, label, depth + 1) for t in Base.uniontypes(p)]
        return any(x -> x === nothing, arms) ? nothing : Union{arms...}      # (an arm that cannot be formed: `b.unhandled` says why)
    end
    if p isa UnionAll && b.counts && _counts(p)
        # (the number of a tuple's elements stays open)
        q = _check_arg!(b, p.body, label, depth + 1)
        return q isa Type && Base.has_typevar(q, p.var) ? UnionAll(p.var, q) : q
    end
    if p isa UnionAll
        # a family written bare (`Vector`, `AbstractVector`): its variables at stand-ins
        v = p.var
        ub = v.ub
        # (a value known by its trait, written `Dynamic{<:X}`, as a joint method's receiver is: at the box, as `x::X`)
        p.body isa DataType && p.body.name === _KEPT_NAMES[1] && p.body.parameters[1] === v && _istrait_type(ub) && return _check_arg!(b, ub, label, depth + 1)
        val = _istrait_type(ub) ? (vv = _newvar!(b, "$(v.name) of $label", :trait, ub); Xc = _close_trait!(b, ub, label);
                                   Xc === nothing ? nothing : _bounded_standin!(b, vv, Xc)) :      # (as `Vector{T}` with `T <: X`)
              ub === Any ? _newvar!(b, "$(v.name) of $label", :open, Any).standin :
              # (a family as a bound, `AbstractVector{<:AbstractVector{<:Integer}}`: an argument built from it, as in the `where`)
              ub isa UnionAll && !_has_free(ub) ? _check_arg!(b, ub, "$(v.name) of $label", depth + 1) :
              (ub isa Type && isabstracttype(ub) && !_has_free(ub)) ? _newvar!(b, "$(v.name) of $label", :under, ub).standin :
              ub
        q = val === nothing ? nothing : try p{val} catch; nothing end
        q === nothing && (push!(b.unhandled, "$label: $p"); return nothing)
        return _check_arg!(b, q, label, depth + 1)
    end
    p isa DataType || return p
    Base.isdispatchelem(p) && return p
    _has_contract(p) && return _newvar!(b, label, :contract, p).standin
    if p <: Tuple
        ps = Any[]
        for q in p.parameters
            va = q isa Core.TypeofVararg
            va && (q = isdefined(q, :T) ? q.T : Any)
            x = va && b.counts ? _check_elements!(b, q, label, depth + 1) : _check_arg!(b, q, label, depth + 1)
            x === nothing && return nothing
            push!(ps, x)
        end
        return Tuple{ps...}
    end
    if isabstracttype(p) && !_has_free(p) && !(p <: Type)
        return _newvar!(b, label, :under, p).standin
    end
    return p
end

"""
    CheckSignature

What [`check_signature`](@ref) returns: the method, its signature for the check (`sig`, `nothing` where it cannot be
formed: `unhandled` says why), and its variables with their stand-ins.
"""
struct CheckSignature
    method::Method
    sig::Any
    vars::Vector{StandInVar}
    unhandled::Vector{String}
end

"""
    check_signature(m::Method; overrides) -> CheckSignature

`m`'s signature for the check (rule 7): `Dynamic{X}` at an argument at a trait `X`, its open parameters at stand-ins; an
opaque stand-in `Opaque{k}` at each open variable (a `where` variable with no bound, an untyped argument, a family's
parameter written bare, a trait's parameter left open); a fresh `mutable struct <: S` for a variable or an argument
bounded by an abstract type `S` that is no trait; a type with a contract (`IO`) as written, read at its contract;
concrete types as written; a vararg as one value (`counts`: at any number of them, as each number of elements). A variable that only bounds others from above (`X` of `x::S where {X,
S<:X}`) is read out of the signature: `S` is at `X`'s own bound. One that another argument fixes, with a variable below it
(`v::Vector{X}, x::S`), is at the union of its own stand-in and that one's: `S` is one of the types under `X`, not `X`; so
is a variable with a lower bound (`v::Vector{S}` with `S>:T`). `overrides` replaces the stand-in of the variable numbered `k` (a
narrowed variable).
"""
function check_signature(m::Method; overrides = Dict{Int,Any}(), sig = m.sig, counts::Bool = false)
    b = _SigBuild(overrides; counts)
    vars = TypeVar[]
    while sig isa UnionAll
        push!(vars, sig.var)
        sig = sig.body
    end
    ps = Any[(sig::DataType).parameters...]
    countvars = Set{TypeVar}()
    for p in ps
        _countvars!(countvars, p)
    end
    for v in vars
        _countvars!(countvars, v.lb); _countvars!(countvars, v.ub)
    end
    vals = IdDict{TypeVar,Any}()         # a variable => its value; `nothing` while it is computed, or where it is read out
    failed = false
    substituted(@nospecialize(t)) = (for w in vars
        x = get(vals, w, nothing)
        x === nothing || (t = _substv(t, w, x))
    end; t)
    # the first variable of `v`'s chain above it that the arguments fix, or nothing
    function limit(v::TypeVar)
        while v.ub isa TypeVar
            v = v.ub
            _limits_below(v, ps) && return v
        end
        return nothing
    end
    # The bound of `v`, with the variables it names at their values, and within what the types it is a parameter of state
    # of it: `f(x::N{L}) where {L}` takes no `L` outside `struct N{L <: Shape}`'s bound, and `W{T,A}` with `A<:Vector` is a
    # type only where `A<:Vector{T}`, as `struct W{T, A<:AbstractVector{T}}` says
    function implied(v::TypeVar)
        ub = substituted(_upper(v))
        for p in ps
            d = _declared_bound(v, p)
            d === nothing && continue
            for w in _free_vars(d)
                w !== v && any(x -> x === w, vars) || continue
                value!(w)                         # (`T` may stand after `A` in the `where`)
                failed && return ub
            end
            d = substituted(d)
            (_has_free(d) || ub <: d) && continue
            t = d <: ub ? d : typeintersect(ub, d)
            t === Union{} || (ub = t)
        end
        return ub
    end
    function value!(v::TypeVar)
        haskey(vals, v) && return
        vals[v] = nothing
        # read out: it only bounds others from above
        !any(p -> p === v, ps) && any(w -> w.ub === v, vars) && !_limits_below(v, ps) && return
        ub = implied(v)
        failed && return
        b.counts && ub isa Type && foreach(w -> Base.has_typevar(ub, w) && (ub = UnionAll(w, ub)), countvars)
        val = if v in countvars
            b.counts ? v : _newvar!(b, v.name, :count, 1).standin
        elseif _istrait_type(ub)
            vv = _newvar!(b, v.name, :trait, ub)
            Xc = _close_trait!(b, ub, string(v.name))
            # the parameter of a kept form (`c::Dynamic{<:Column{T}}`) is the trait itself; elsewhere the box, or a stand-in
            # under a trait with a same-type operation
            Xc === nothing ? nothing : _in_kept_form(v, ps) ? (vv.standin = Xc) :
                _bounded_standin!(b, vv, Xc; inside = any(p -> p !== v && Base.has_typevar(Base.unwrapva(p), v), ps))
        elseif ub === Any
            _newvar!(b, v.name, :open, Any).standin
        elseif ub isa Type && Base.isdispatchelem(ub)
            _newvar!(b, v.name, :concrete, ub).standin
        elseif ub isa Type && _has_contract(ub)
            _newvar!(b, v.name, :contract, ub).standin
        elseif ub isa Type && isabstracttype(ub) && !(ub isa UnionAll) && !_has_free(ub)
            _newvar!(b, v.name, :under, ub).standin
        elseif ub isa Union && all(Base.isdispatchelem, Base.uniontypes(ub))
            _newvar!(b, v.name, :concrete, ub).standin
        elseif ub isa Type && !_has_free(ub)
            # a family as a bound (`T <: AbstractVector`, `T <: Tuple`): an argument built from it
            vv = _newvar!(b, v.name, :under, ub)
            vv.standin = _check_arg!(b, ub, string(v.name))
        else
            push!(b.unhandled, "variable $(v.name) <: $ub"); nothing
        end
        val === nothing && (failed = true; return)
        if val isa Type && _limits_below(v, ps)      # (a variable that counts is read at a number)
            # what lies below it: the variables whose chain it is the first fixed one of, and its lower bound
            for w in vars
                limit(w) === v || continue
                value!(w)
                x = vals[w]
                x isa Type && (val = Union{val, x})
            end
            for w in _free_vars(v.lb)
                value!(w)
            end
            lb = substituted(v.lb)
            lb isa Type && !_has_free(lb) ? (val = Union{val, lb}) :
                (push!(b.unhandled, "variable $(v.name) >: $(v.lb)"); failed = true; return)
        end
        vals[v] = val
        return
    end
    for v in vars
        value!(v)
        failed && return CheckSignature(m, nothing, b.vars, b.unhandled)
    end
    out = Any[]
    for (i, p) in enumerate(ps)
        p = p isa Core.TypeofVararg && isdefined(p, :T) ? Vararg{substituted(p.T)} : substituted(p)
        if i == 1
            push!(out, p); continue
        end
        label = "arg $(i - 1)"
        va = p isa Core.TypeofVararg
        if va
            p = isdefined(p, :T) ? p.T : Any
            label *= " (vararg)"
        end
        q = va && b.counts ? _check_elements!(b, p, label) : _check_arg!(b, p, label)
        q === nothing && return CheckSignature(m, nothing, b.vars, b.unhandled)
        # (a variable that counts is open in each argument apart)
        b.counts && q isa Type && foreach(v -> Base.has_typevar(q, v) && (q = UnionAll(v, q)), countvars)
        push!(out, q)
    end
    S = try Tuple{out...} catch; push!(b.unhandled, "the tuple"); nothing end
    (S === nothing || Base.has_free_typevars(S)) && return CheckSignature(m, nothing, b.vars, b.unhandled)
    return CheckSignature(m, S, b.vars, b.unhandled)
end
# The bound that a type declares for its parameter where `p` has the variable `v` there, in the variables of `p`'s other
# parameters; nothing where no type in `p` declares one
function _declared_bound(v::TypeVar, @nospecialize(p))
    p = Base.unwrap_unionall(Base.unwrapva(p))
    if p isa Union
        b = _declared_bound(v, p.a)
        return b === nothing ? _declared_bound(v, p.b) : b
    end
    p isa DataType || return nothing
    for i in 1:length(p.parameters)
        q = p.parameters[i]
        if q !== v
            b = _declared_bound(v, q)
            b === nothing || return b
        elseif p.name !== Tuple.name
            W = p.name.wrapper
            for j in 1:i-1
                W isa UnionAll || break
                W = try W{p.parameters[j]} catch; nothing end
            end
            W isa UnionAll && W.var.ub !== Any && W.var.ub isa Type && return W.var.ub
        end
    end
    return nothing
end
function _in_kept_form(v::TypeVar, ps)
    for p in ps
        p isa DataType && p.name in _KEPT_NAMES && !isempty(p.parameters) && p.parameters[1] === v && return true
    end
    return false
end
_counts(p::UnionAll) = (vs = Set{TypeVar}(); _countvars!(vs, p.body); p.var in vs)
function _countvars!(acc, @nospecialize(p), depth = 0)
    depth > 6 && return
    if p isa Core.TypeofVararg
        isdefined(p, :N) && p.N isa TypeVar && push!(acc, p.N)
        isdefined(p, :T) && _countvars!(acc, p.T, depth + 1)
    elseif p isa DataType
        for q in p.parameters; _countvars!(acc, q, depth + 1); end
        # (a struct's parameter that counts in a field's type: `S{N}` with a field `NTuple{N,T}`)
        w = p.name.wrapper
        if any(q -> q isa TypeVar, p.parameters) && !isabstracttype(p) && p.name !== Tuple.name && isdefined(p.name.wrapper, :body) && isdefined(Base.unwrap_unionall(w), :types)
            for (i, q) in enumerate(p.parameters)
                q isa TypeVar && i <= length(Base.unwrap_unionall(w).parameters) || continue
                own = Set{TypeVar}()
                foreach(t -> _countvars!(own, t, depth + 1), Base.unwrap_unionall(w).types)
                Base.unwrap_unionall(w).parameters[i] in own && push!(acc, q)
            end
        end
    elseif p isa Union
        _countvars!(acc, p.a, depth + 1); _countvars!(acc, p.b, depth + 1)
    elseif p isa UnionAll
        _countvars!(acc, p.var.ub, depth + 1); _countvars!(acc, p.body, depth + 1)
    end
end

# --- a trait's open parameter at a place: an existential, opened at fresh stand-ins ---------------------------------

# The traits whose parameter a place leaves open (`Table.cols::Vector{Column}`), in the fields of the types of the
# check signature, at any depth, each type once
function _open_places(@nospecialize(sig))
    out = Any[]
    seen = IdSet{Any}()                 # (by identity: a `Set` compiles its insertion for each type)
    queue = Any[p for p in (sig::DataType).parameters[2:end]]
    while !isempty(queue) && length(seen) < 200
        T = popfirst!(queue)
        T isa Core.TypeofVararg && (T = isdefined(T, :T) ? T.T : Any)
        T isa Type || continue
        T in seen && continue
        push!(seen, T)
        if T isa UnionAll
            _istrait_type(T) && !_in_by_identity(T, out) && push!(out, T)
            continue
        end
        T isa Union && (append!(queue, Base.uniontypes(T)); continue)
        T isa DataType || continue
        T <: Core.Dynamic && continue
        for p in T.parameters
            p isa Type && push!(queue, p)
        end
        if isstructtype(T) && !isabstracttype(T) && T.name.module !== Core && !(T.name.module === Base && T <: Array)
            for i in 1:fieldcount(T)
                push!(queue, fieldtype(T, i))
            end
        end
    end
    return out
end

# A family member of the trait instance `Xc` (whose parameters hold stand-ins), from the trait's members: a member type
# with one of its parameters replaced by the stand-in that is a member of `Xc`
function _family_member(@nospecialize(Xc))
    Xb = bare(Xc)
    ps = (Base.unwrap_unionall(Xc)::DataType).parameters
    sis = Any[p for p in ps if p isa Type && mentions_standin(p)]
    isempty(sis) && return nothing
    # a family pattern in force (`Vector{T} where {T}`), at the stand-in
    for P in ccall(:jl_set_member_patterns, Any, (Any,), Xb)::Vector{Any}
        P isa UnionAll || continue
        u = Base.unwrap_unionall(P)
        (u isa DataType && !(u.name in _KEPT_NAMES)) || continue
        nv = 0; Q = P
        while Q isa UnionAll; nv += 1; Q = Q.body; end
        for s in sis
            M = try P{fill(s, nv)...} catch; continue end
            (M isa DataType && Base.isdispatchelem(M) && M <: Xc) && return M
        end
    end
    for C in members_of(Xb)
        C isa DataType || continue
        for (i, p) in enumerate(C.parameters)
            p isa Type || continue
            for s in sis
                q = Any[C.parameters...]; q[i] = s
                M = try C.name.wrapper{q...} catch; continue end
                (M isa DataType && Base.isdispatchelem(M) && M <: Xc) && return M
            end
        end
    end
    return nothing
end

# Values read from a place typed by a trait with an open parameter: two members at two fresh stand-ins, so that code
# mixing two values read from the place (`push!(c1, cell(c2, 1))`) meets the mismatched pair. Returns (place, member)
# pairs and their variables; a trait with no family member gets none (its operations' calls have their declared
# results there, rule 16).
function _place_seeds(@nospecialize(sig), nopen::Int = 2)
    seeds = Tuple{Any,Any}[]
    vars = StandInVar[]
    for X in _open_places(sig)
        b = _SigBuild(; members = false)     # (an existential at a place, opened anew at each read: its box)
        for _ in 1:nopen
            b.next = _fresh_number() - 1
            n0 = length(b.vars)
            Xc = _close_trait!(b, X, string(nameof(bare(X))))
            _NEXT_STANDIN[] = max(_NEXT_STANDIN[], b.next)
            Xc === nothing && break
            M = _family_member(Xc)
            M === nothing && break
            push!(seeds, (X, M))
            for v in b.vars[n0+1:end]
                v.kind === :open || v.kind === :under || continue
                push!(vars, StandInVar(v.k, "the open parameter $(split(v.name, ' ')[1]) of $(nameof(bare(X))) at a place", :place, X, v.standin))
            end
        end
    end
    return seeds, vars
end

# --- the check of a method at its check signature ---------------------------------------------------------------------

"""
    StandInFault

A fault of a method at its check signature (rule 7): the variable it names (`k`, 0 for none), its kind (`:refusal`, a
call a closed build refuses; `:nomethod`, a call no method takes; `:test`, a branch decided by the type of an open
variable that is no type test; `:bymethods`, a test by methods; `:generated`, a generated function at an open value),
and what it is. `branch`: the type test whose branch it was found in, or "".
"""
struct StandInFault
    k::Int
    kind::Symbol
    what::String
    branch::String
end

"""
    MethodCheck

A method checked at its check signature (rule 7): the signature, its variables and their verdicts (`:bounded` by a
trait, `:parametric`, `:fault`; `:none` for a concrete or counted one), the faults, the type tests narrowed (each with the
stand-in its branch was checked at), the tests and calls in code followed into Base or a plain package that the verdict
rests on (`rests_on`), notes for the author, and the result inferred at the check signature.
"""
struct MethodCheck
    method::Method
    sig::Any
    vars::Vector{StandInVar}
    verdicts::Dict{Int,Symbol}
    faults::Vector{StandInFault}
    narrowed::Vector{String}
    rests_on::Vector{String}
    notes::Vector{String}
    result::Any
    unhandled::String
end

"Whether the method is fully typed at its check signature: a signature formed and no fault."
isfullytyped(c::MethodCheck) = c.sig !== nothing && isempty(c.faults)

const _LAYOUT_PREDICATES = Set{Any}([isbitstype, isconcretetype, isprimitivetype, ismutabletype, ismutable,
    Base.isstructtype, Base.allocatedinline, Base.datatype_pointerfree, Base.isbitsunion, Base.issingletontype,
    Base.datatype_alignment, sizeof, fieldcount, Base.ismutationfree])
const _BY_METHODS = Set{Any}([hasmethod, applicable, Core._hasmethod, Base.which])

"""
    check_method(m::Method; root = the package of m's module) -> MethodCheck

`m` checked at its check signature (rule 7): the closed check of a package (`fully_typed(…; package = true)`) there,
with two values read from each place whose trait leaves a parameter open; a walk of `root`'s own code at the stand-ins
for the type tests, each narrowed and its branch checked again at a fresh stand-in under the tested type; the tests
and the tests by methods and generated functions met in code followed into Base or a plain package, listed.
"""
# the package a module is in: its outermost module below `Main`
function _package_root(mod::Module)
    while true
        p = parentmodule(mod)
        (p === mod || p === Main) && return mod
        mod = p
    end
end

function check_method(m::Method; root::Module = _package_root(m.module), depth::Int = 0, overrides = Dict{Int,Any}(),
                      branch::String = "", nopen::Int = 2, strict_base::Bool = false)
    return _check_methods([m]; root, depth, overrides, branch, nopen, strict_base)[1]
end

# Where a call's types hold a union of stand-ins: a member of the union's product that holds two stand-ins and that no
# method takes, as a tuple type with the function's type first; else nothing
function _mismatched_standins(ts::Vector{Any}, world::UInt, places::Set{Int})
    isempty(places) && return nothing
    any(t -> t isa Union && !isempty(intersect(standins_in(t), places)), ts[2:end]) || return nothing
    comps = Any[t isa Union ? Base.uniontypes(t) : Any[t] for t in ts]
    prod(length, comps) > 64 && return nothing
    for c in Iterators.product(comps...)
        length(intersect(standins_in(Tuple{c[2:end]...}), places)) >= 2 || continue
        tt = try Tuple{c...} catch; continue end
        ms = try Base._methods_by_ftype(tt, -1, world) catch; continue end
        ms isa Vector && isempty(ms) && return tt
    end
    return nothing
end
function _ci_argtype(@nospecialize(a), src, spt, mi)
    if a isa Core.Argument && src.slottypes === nothing && mi.def isa Method
        ps = Any[(Base.unwrap_unionall(mi.specTypes)::DataType).parameters...]
        n = Int(mi.def.nargs)
        mi.def.isva && (ps = Any[ps[1:n-1]..., Tuple{ps[n:end]...}])
        return a.n <= length(ps) ? ps[a.n] : Any
    end
    return try CC.widenconst(CC.argextype(a, src, spt)) catch; Any end
end

# the variable a fault's text names by its stand-in, or 0
function _named_standin(txt::AbstractString)
    for mt in eachmatch(r"OpaqueBits\{(\d+)\}|Opaque\{(\d+)\}|Opaque_(\d+)_under_", txt)
        return parse(Int, something(mt.captures[1], mt.captures[2], mt.captures[3]))
    end
    return 0
end
# the check kept for an entry of the stand-ins (fullytyped.jl keeps one per entry signature): not kept past the check
function _forget_check!(@nospecialize(esig))
    for k in collect(keys(_CHECKS_KEPT))
        (k isa Tuple && !isempty(k) && k[1] === esig) && delete!(_CHECKS_KEPT, k)
    end
end

# The stand-ins a variable is narrowed to in the branch where its value is an `S`: under the intersection of `S` and the
# variable's bound; a concrete type as is; a trait at its box; an abstract type at a fresh stand-in under it; each
# member of a small union. `nothing` for a dead branch; a string where the branch is not followed.
function _narrowed_standins(@nospecialize(S), v::StandInVar)
    ub = v.kind in (:under, :member) ? v.bound : Any
    I = ub === Any ? S : typeintersect(S, ub)
    I === Union{} && return Any[nothing]
    I isa Union && return Any[_narrowed_one(t) for t in Base.uniontypes(I)][1:min(end, 4)]
    return Any[_narrowed_one(I)]
end
function _narrowed_one(@nospecialize(I))
    I isa Type || return "not a type"
    Base.isdispatchelem(I) && return I
    if _istrait_type(I)
        b = _SigBuild(); b.next = _fresh_number()
        Xc = _close_trait!(b, I, "the narrowed variable")
        _NEXT_STANDIN[] = max(_NEXT_STANDIN[], b.next)
        return Xc === nothing ? "the trait's parameters" : Core.Dynamic{Xc}
    end
    (I isa DataType && isabstracttype(I) && !_has_free(I)) && return something(opaque_under(I, _fresh_number()), "no stand-in under $I")
    # a family (`AbstractVector`, `Pair`): at a fresh stand-in for each parameter, under its bound; then a concrete type
    # as is, an abstract one at a stand-in under it
    if I isa UnionAll && Base.unwrap_unionall(I) isa DataType
        J = I
        while J isa UnionAll
            ub = J.var.ub
            val = ub === Any ? Opaque{_fresh_number()} :
                  (ub isa DataType && isabstracttype(ub) && !_has_free(ub)) ? opaque_under(ub, _fresh_number()) : nothing
            val === nothing && return string(I)
            J = try J{val} catch; return string(I) end
        end
        (J isa DataType && !_has_free(J)) || return string(I)
        Base.isdispatchelem(J) && return J
        isabstracttype(J) && return something(opaque_under(J, _fresh_number()), "no stand-in under $I")
    end
    return string(I)
end

# --- the walk: type tests at the stand-ins ----------------------------------------------------------------------------

struct _WalkResult
    tests::Vector{Tuple{Int,Any,String}}     # (variable, the type its branch narrows it to, the test) in the module's code
    faults::Vector{Tuple{Int,Symbol,String}}
    rests::Vector{String}
    layout::Set{Int}                         # variables a test of layout reads in code followed elsewhere
    notes::Vector{String}
    # (variable, the abstract type tested, the test) in Julia's code: a test a type another package declares under the
    # tested type turns (rule 19's residual, traits §14.4)
    tested::Vector{Tuple{Int,Any,String}}
    called::Set{Any}                         # the callee types of the calls at an open value the walk met (the reach)
    # the calls the walk stopped at a checked package's declaration, `(call's types, the method that takes them)`: the
    # callee's residuals carry up to the entry, as at the calls the closed check settled (traits §14.3)
    settled::Vector{Any}
end
_WalkResult(tests, faults, rests, layout, notes, tested) = _WalkResult(tests, faults, rests, layout, notes, tested, Set{Any}(), Any[])
_WalkResult(tests, faults, rests, layout, notes, tested, called) = _WalkResult(tests, faults, rests, layout, notes, tested, called, Any[])

# a stand-in replaced by a variable under its bound: the signature at which nothing is known of the variable
function _generalize(@nospecialize(X))
    vs = TypeVar[]
    body = _gen(X, vs, Dict{Any,TypeVar}())
    body === nothing && return nothing
    for v in reverse(vs); body = UnionAll(v, body); end
    return body
end
function _gen(@nospecialize(T), vs, map, depth = 0)
    depth > 8 && return T
    if T isa DataType
        k = standin_id(T)
        if k != 0
            return get!(map, T) do
                u = get(_UNDER_OF, T, nothing)
                v = TypeVar(Symbol("V", k), u === nothing ? Any : u[1]); push!(vs, v); v
            end
        end
        isempty(T.parameters) && return T
        ps = Any[p isa Type ? _gen(p, vs, map, depth + 1) : p for p in T.parameters]
        any(x -> x === nothing, ps) && return nothing
        return try T.name.wrapper{ps...} catch; nothing end
    elseif T isa Union
        a = _gen(T.a, vs, map, depth + 1); b = _gen(T.b, vs, map, depth + 1)
        (a === nothing || b === nothing) && return nothing
        return Union{a, b}
    end
    return T
end
# whether a test of a type that holds stand-ins depends on them: not true for every instantiation, nor for none
function _depends(@nospecialize(X), @nospecialize(S))
    mentions_standin(X) || mentions_standin(S) || return false     # (it is Julia's own test of the value)
    if mentions_standin(S)
        # a test against a type that holds the same stand-ins (`isa(v, Vector{T})` at `v::Vector{T}`, a declared
        # result's check): read with each stand-in a variable shared by both sides
        G = _generalize(Tuple{X, S})
        G === nothing && return true
        R = Tuple{A, B} where {B, A <: B}
        (try G <: R catch; false end) && return false
        (try typeintersect(G, R) === Union{} catch; false end) && return false
        return true
    end
    G = _generalize(X)
    G === nothing && return true
    (G <: S) && return false
    typeintersect(G, S) === Union{} && return false
    return true
end

# The walk's inference: Julia's own, with an ephemeral cache, so that the code it infers at the stand-ins stays out of
# the session's cache and out of a package's image (traits §14.1, the check leaves nothing in the world)
# A fresh one per reading: a shared cache would answer a later reading of a callee's instance with its optimized code,
# where the walk reads the code as written (its branches). Sharing it cut a module's check by four fifths and lost
# three of TableCore's four narrowed tests (X-5, r3): a performance exploration, not taken
const _WALK_INTERP = Ref{Any}(nothing)
_walk_interp(world::UInt) = CC.DefinitionCheckInterpreter(world, _no_hook, nothing)
_no_hook(interp, @nospecialize(f), argtypes, sv) = nothing
function _unopt(@nospecialize(T), world::UInt; interp = _walk_interp(world))
    ct = try Base.code_typed_by_type(T; optimize = false, world, interp) catch; return nothing end
    (length(ct) == 1 && ct[1].first isa Core.CodeInfo) || return nothing
    return ct[1].first::Core.CodeInfo
end

# The walk's readings (GT-39, proposal (a)): an instance at the stand-ins is read from the package check's own inference
# (`ClosedCheck(…; unopt = true)` keeps each frame's typed code as written, compiler §2.7); where the check made no frame
# at that instance, it is read apart. A reading where nothing is known of the variables (at the generalized signature)
# is read apart, by one interpreter for the whole walk: only the top frame's code is read, so its callees' cached
# (optimized) code serves every reading.
mutable struct _WalkReadings
    unopt::Union{Nothing,IdDict{Core.MethodInstance,Core.CodeInfo}}
    ginterp::Any
    native::Any
    hits::Int
    misses::Int
    # one package check's memos (GT-39; the review of FT-S1, §4): each walked instance's result by `(T, method)`, so a
    # narrowed branch walks only the frames that hold its narrowed stand-in; the readings where nothing is known by
    # `(T, method)`; `_may_return_at_bound` by the call
    root::Union{Nothing,Module}
    walked::Dict{Any,Any}
    gmemo::Dict{Any,Any}
    rmemo::Dict{Any,Bool}
end
_WalkReadings(world::UInt) = _WalkReadings(nothing, _walk_interp(world), CC.NativeInterpreter(world), 0, 0, nothing,
                                           Dict{Any,Any}(), Dict{Any,Any}(), Dict{Any,Bool}())
function _read_at(rd::_WalkReadings, @nospecialize(T), mi, world::UInt)
    if rd.unopt !== nothing && mi isa Core.MethodInstance
        src = get(rd.unopt, mi, nothing)
        src === nothing || (rd.hits += 1; return src::Core.CodeInfo)
    end
    rd.misses += 1
    return _unopt_mi(mi, world, rd.ginterp)
end
# a method instance's typed code as written, read apart (no dispatch: an invoked method too)
function _unopt_mi(mi, world::UInt, interp)
    mi isa Core.MethodInstance || return nothing
    frame = try Base.invoke_in_typeinf_world(CC.typeinf_frame, interp, mi, false) catch; nothing end
    frame === nothing && return nothing
    src = frame.src
    return src isa Core.CodeInfo ? src : nothing
end
# The reading of the method walked where nothing is known of the variables: the method `m` itself at the generalized
# signature met with its own (the review of FT-S1, S3: a callee with a second method matches two methods there)
function _general_reading(rd::_WalkReadings, @nospecialize(T), m::Method, world::UInt)
    key = (T, m)
    haskey(rd.gmemo, key) && return rd.gmemo[key]
    src = nothing
    G = _generalize(T)
    if G !== nothing
        Gm = try typeintersect(G, m.sig) catch; Union{} end
        if Gm !== Union{}
            ms = try Base._methods_by_ftype(Gm, nothing, -1, world, true, Ref{UInt}(typemin(UInt)), Ref{UInt}(typemax(UInt)), Ptr{Int32}(C_NULL)) catch; nothing end
            if ms isa Vector
                k = findfirst(x -> (x::Core.MethodMatch).method === m, ms)
                if k !== nothing
                    mi = try CC.specialize_method(ms[k]::Core.MethodMatch) catch; nothing end
                    src = _unopt_mi(mi, world, rd.ginterp)
                end
            end
        end
    end
    rd.gmemo[key] = src
    return src
end
function _may_return_memo(rd::_WalkReadings, @nospecialize(tt), world::UInt)
    get!(rd.rmemo, tt) do
        _may_return_at_bound(tt, world; interp = rd.ginterp)
    end
end

# the mode of the module a method is in (compiler §2.7): a fully typed dependency's code is covered by its own check
_in_fully_typed_mode(m::Method) = _method_mode(m) != 0

"""
The walk of the code at the check signature: by plain inference, unoptimized, through the checked module's own code
and the callees that take a stand-in. In the module's own code, a branch whose condition folds at the stand-in and not
where nothing is known of the variable is decided by the variable's type: a type test (`isa`, `<:`, `===` against a
singleton or a typed value, `typeof(x) === S`, a test inside a function such as `isnothing`, `ismissing`) narrows; any
other is a fault. A type assertion that leaves the rest dead narrows too. A test by methods and a generated function at
an open value are faults. In code followed into Base or a plain package the tests are listed, not narrowed.
"""
function _walk_tests(@nospecialize(sig), root::Module; bound::Int = 200, readings::Union{Nothing,_WalkReadings} = nothing)
    world = Base.get_world_counter()
    rd = readings === nothing ? _WalkReadings(world) : readings
    rd.root === root || (rd.root = root; empty!(rd.walked))
    res = _WalkResult(Tuple{Int,Any,String}[], Tuple{Int,Symbol,String}[], String[], Set{Int}(), String[],
                      Tuple{Int,Any,String}[])
    queue = Any[(sig, nothing)]
    seen = Set{Any}()
    first_m = true
    while !isempty(queue)
        if length(seen) >= bound
            # a walk cut at its bound makes no claim for what it did not walk: a fault (the review of FT-S1, S2)
            ks = standins_in(sig)
            push!(res.faults, (isempty(ks) ? 0 : minimum(ks), :bound, string("the walk stopped at its bound (", bound,
                " instances): the check cannot read what lies past it; bound the variable by a trait")))
            break
        end
        item = popfirst!(queue)
        item in seen && continue
        push!(seen, item)
        iw = get(rd.walked, item, nothing)
        if iw === nothing
            iw = _walk_instance(item[1], item[2], root, rd, world)
            rd.walked[item] = iw
        end
        iw = iw::_InstanceWalk
        append!(res.tests, iw.tests); append!(res.faults, iw.faults); append!(res.rests, iw.rests)
        union!(res.layout, iw.layout); append!(res.tested, iw.tested); append!(res.notes, iw.notes)
        first_m && append!(res.notes, iw.asserts)
        union!(res.called, iw.called)
        append!(res.settled, iw.settled)
        first_m = false
        append!(queue, iw.pushes)
    end
    return res
end

# what the walk found at one instance (memoized per package check by `(T, method)`)
struct _InstanceWalk
    tests::Vector{Tuple{Int,Any,String}}
    faults::Vector{Tuple{Int,Symbol,String}}
    rests::Vector{String}
    layout::Set{Int}
    tested::Vector{Tuple{Int,Any,String}}
    notes::Vector{String}
    asserts::Vector{String}      # notes read only at the walk's first instance
    pushes::Vector{Any}          # the instances it follows, `(T, method or nothing)`
    called::Set{Any}             # the callee types of its calls at an open value
    settled::Vector{Any}         # the calls it stopped at a checked package's declaration
end
_InstanceWalk() = _InstanceWalk(Tuple{Int,Any,String}[], Tuple{Int,Symbol,String}[], String[], Set{Int}(),
                                Tuple{Int,Any,String}[], String[], String[], Any[], Set{Any}(), Any[])

# the builtins that call a function: what they call is the walk's to follow
const _CALLING_BUILTINS = Set{Any}([Core.invoke, Core._apply_iterate, Core._call_latest, Core._call_in_world,
    Core._call_in_world_total, Core.invoke_in_world, Core.invokelatest, Core.finalizer, Core.modifyfield!,
    Core.modifyglobal!, Core.memoryrefmodify!])

"""
One instance of the walk (traits §14.1): the method that takes `T` (or `mfix`, an invoked method), read from the check's
own inference. The walk is default-deny at an open value (the review of FT-S1): in the module's own code, a call, a
branch or a value it cannot follow or compare is a fault. It follows a call by its callee's type (a function, a closure,
a callable struct, a keyword call's sorter, a constructor), `invoke` at its signature, a splat whose tuple's types are
known, and a call at a union per member.
"""
function _walk_instance(@nospecialize(T), mfix, root::Module, rd::_WalkReadings, world::UInt)
    iw = _InstanceWalk()
    if mfix === nothing
        ms = try Base._methods_by_ftype(T, 1, world) catch; nothing end
        (ms isa Vector && length(ms) == 1) || return iw     # no method, or ambiguous: the closed check reports it
        m = (ms[1]::Core.MethodMatch).method
        mi = try CC.specialize_method(ms[1]::Core.MethodMatch) catch; nothing end
    elseif mfix isa Core.MethodMatch
        # a method at an abstract argument, walked at its own meeting with the call (its match: spec types and sparams)
        m = mfix.method
        mi = try CC.specialize_method(mfix) catch; nothing end
    else
        m = mfix::Method
        env = try ccall(:jl_type_intersection_with_env, Any, (Any, Any), T, m.sig)::Core.SimpleVector catch; nothing end
        mi = env === nothing ? nothing : try CC.specialize_method(m, T, env[2]) catch; nothing end
    end
    own = _within_module(m.module, root) && m.module !== StandIns
    loc = string(m.name, " (", basename(string(m.file)), ":", m.line, ")")
    k0 = (ks = standins_in(T); isempty(ks) ? 0 : minimum(ks))
    if isdefined(m, :generator) && mentions_standin(T)
        what = string("a generated function at an open value: ", m.module, ".", m.name, " at ", _tstr(T))
        own ? push!(iw.faults, (k0, :generated, what)) : push!(iw.rests, what)
        return iw
    end
    src = mi === nothing ? nothing : _read_at(rd, T, mi, world)
    if src === nothing
        own && mentions_standin(T) && push!(iw.faults, (k0, :unread, string("the check cannot read ", loc, " at ", _tstr(T))))
        return iw
    end
    spt = CC.sptypes_from_meth_instance(mi)
    gsrc = nothing
    if own
        gsrc = Base.has_free_typevars(T) ? nothing : _general_reading(rd, T, m, world)
        (gsrc !== nothing && length(gsrc.code) != length(src.code)) && (gsrc = nothing)
    end
    reach = _reachable(src, spt)
    res = _WalkResult(iw.tests, iw.faults, iw.rests, iw.layout, iw.notes, iw.tested)
    own && _folded_values!(res, src, spt, gsrc, reach, loc)
    for (i, st) in enumerate(src.code)
        reach[i] || continue
        if st isa Core.GotoIfNot && own
            _bool_condition!(res, src, spt, st.cond, k0, loc)
            _branch_test!(res, src, spt, gsrc, i, st.cond, loc, world)
            continue
        end
        Meta.isexpr(st, :(=)) && (st = st.args[2])
        if Meta.isexpr(st, :foreigncall) && own
            ks = Set{Int}()
            for a in st.args[6:end]
                (a isa Core.SSAValue || a isa Core.Argument || a isa Core.SlotNumber) || continue
                standins_in(try CC.widenconst(CC.argextype(a, src, spt)) catch; Any end, ks)
            end
            isempty(ks) || push!(iw.faults, (minimum(ks), :unfollowed, string("a foreign call at an open value, in ", loc)))
            continue
        end
        Meta.isexpr(st, :call) || continue
        fT = try CC.argextype(st.args[1], src, spt) catch; nothing end
        ats = Any[try CC.argextype(a, src, spt) catch; Any end for a in st.args[2:end]]
        ks = Set{Int}()
        for a in ats; standins_in(a, ks); end
        fT === nothing || standins_in(CC.widenconst(fT), ks)
        isempty(ks) && !own && continue
        if fT === nothing
            own && !isempty(ks) && push!(iw.faults, (minimum(ks), :unfollowed, string("a call whose callee the check cannot type, at an open value, in ", loc)))
            continue
        end
        f = fT isa Core.Const ? fT.val : (fT isa DataType && isdefined(fT, :instance)) ? fT.instance : nothing
        rt = src.ssavaluetypes isa Vector ? src.ssavaluetypes[i] : Any
        if f === typeassert && length(ats) == 2 && ats[2] isa Core.Const && ats[2].val isa Type && rt === Union{}
            k = standin_id(CC.widenconst(ats[1]))
            if k != 0
                what = string("x::", ats[2].val, " in ", loc)
                own ? push!(iw.tests, (k, ats[2].val, what)) : push!(iw.rests, "the assertion " * what)
                own && push!(iw.asserts, string("the assertion ", what, " leaves the rest of the method to `",
                    ats[2].val, "`: its signature is wider than its body"))
            end
            continue
        end
        isempty(ks) && continue
        if f !== nothing && f in _BY_METHODS
            what = string("a test by methods, ", f, ", at ", _tstr(CC.widenconst(ats[end])), " in ", loc)
            own ? push!(iw.faults, (minimum(ks), :bymethods, what)) : push!(iw.rests, what)
            continue
        end
        if !own && f !== nothing
            if f in _LAYOUT_PREDICATES
                push!(iw.rests, string("a test of layout, ", f, " at ", _tstr(CC.widenconst(ats[1])), " in ", m.module, ".", loc))
                union!(iw.layout, ks)
                continue
            end
            if f isa Core.Builtin && rt isa Core.Const && rt.val isa Bool && (bt = _builtin_test(f, ats)) !== nothing &&
               bt[2] !== :independent
                what = string("a type test, ", bt[3], ", in ", m.module, ".", loc)
                push!(iw.rests, what)
                bt[1] != 0 && bt[2] isa Type && !Base.isdispatchelem(bt[2]) && bt[2] !== Any && push!(iw.tested, (bt[1], bt[2], what))
                continue
            end
        end
        if f isa Core.Builtin
            # in the module's own code, a builtin that only raises at the open value and may return at its bound (the
            # stand-in has no field: `getfield(x, 1)`): what follows it is dead at the stand-in only (traits §14.1)
            if own && rt === Union{} && _builtin_may_return_at_bound(f, ats, world; interp = rd.native)
                push!(iw.faults, (minimum(ks), :throws, string(_builtin_form(f, ats), " only raises at the open value and may return at its bound, in ", loc)))
                continue
            end
            f in _CALLING_BUILTINS || continue
            if f === Core.invoke && length(ats) >= 2 && ats[2] isa Core.Const && ats[2].val isa Type
                # `invoke(g, sig, args…)`: the method `sig` selects, walked at the arguments' types
                gT = CC.widenconst(ats[1])
                sigt = ats[2].val
                tsig = try Tuple{gT, (Base.unwrap_unionall(sigt)::DataType).parameters...} catch; nothing end
                im = tsig === nothing ? nothing : try Base._methods_by_ftype(tsig, 1, world) catch; nothing end
                T2 = try Tuple{gT, Any[CC.widenconst(a) for a in ats[3:end]]...} catch; nothing end
                if im isa Vector && length(im) == 1 && T2 !== nothing
                    cm = (im[1]::Core.MethodMatch).method
                    !_within_module(cm.module, root) && _in_fully_typed_mode(cm) && continue
                    push!(iw.pushes, (T2, cm))
                    continue
                end
            elseif f === Core._apply_iterate && length(ats) >= 2
                # a splat whose tuples' types are known: the call of the splatted function at their elements
                els = Any[]
                known = true
                for a in ats[3:end]
                    t = CC.widenconst(a)
                    if t isa DataType && t <: Tuple && !Base.isvatuple(t)
                        append!(els, t.parameters)
                    else
                        known = false; break
                    end
                end
                if known
                    _walk_call!(iw, ats[2], els, ks, rt, own, loc, root, rd, world)
                    continue
                end
            end
            if own
                push!(iw.faults, (minimum(ks), :unfollowed, string("`", f, "` at an open value calls what the check cannot follow, in ", loc,
                                                                   ": call the function directly")))
            else
                push!(iw.rests, string("`", f, "` at an open value, in ", m.module, ".", loc))
            end
            continue
        end
        _walk_call!(iw, fT, Any[CC.widenconst(a) for a in ats], ks, rt, own, loc, root, rd, world)
    end
    return iw
end

# whether the call `tt` is typed by its callee's declarations (an operation, a declared function): rule 10 holds its methods
function _typed_by_declaration(@nospecialize(FT), @nospecialize(tt))
    FT isa DataType || return false
    _is_operation_fn(FT) && return true
    _has_declared(FT) && (f = _callee_object(FT); f === nothing || !_declared_in_part(f) || any(e -> tt <: (e::Core.SimpleVector)[1], _entries_at(FT))) && return true
    isdefined(FT, :instance) || return false
    return _trait_machinery(FT.instance)
end

# A call at an open value, by its callee's type: split at a union's members; each a dispatch tuple followed with the
# dispatch test, or, at an abstract argument, followed where one method covers it; else a fault in the module's own code
function _walk_call!(iw::_InstanceWalk, @nospecialize(fT), wts::Vector{Any}, ks::Set{Int}, @nospecialize(rt), own::Bool, loc,
                     root::Module, rd::_WalkReadings, world::UInt)
    FT = fT isa Core.Const ? Core.Typeof(fT.val) : CC.widenconst(fT)
    k = minimum(ks)
    unfollowed(why) = (own && push!(iw.faults, (k, :unfollowed, string("a call at an open value the check cannot follow (", why, "), in ", loc))); nothing)
    any(w -> w isa Core.TypeofVararg, wts) && return unfollowed("a vararg")
    # a value known by its trait is passed as its box (traits §7.1; the check signature's convention, §14.1): the call is
    # taken at `Dynamic{X}`, where its kept form dispatches
    wts = Any[(_trait_of(w) !== nothing && w isa DataType && !Base.has_free_typevars(w)) ? Core.Dynamic{w} : w for w in wts]
    combos = Any[FT, wts...]
    cs = _combinations(combos)
    cs === nothing && return unfollowed("more than 64 combinations of its arguments' unions")
    for c in cs
        tt = try Tuple{c...} catch; nothing end
        tt === nothing && (unfollowed("its types form no call"); continue)
        _walk_one_call!(iw, tt, rt, own, loc, root, rd, world, k)
    end
    return nothing
end
# The modular check (traits §14.3, §10.5): whether a call at `tt` lies within a declared signature of a declared function
# whose methods are held to it (Base's, by Base's gate; a module's whose package check passed), so that the check takes
# the declaration and reads no further. `_MODULAR[] = false` is a measurement's control: the check reads on, as before.
const _MODULAR = Ref(true)
const _MODULAR_CC = Ref(true)        # (a diagnosis: the compiler's stop alone off, the walk's kept)
function _declaration_settles(@nospecialize(tt), root::Module)
    _MODULAR[] || return false
    u = Base.unwrap_unionall(tt)
    (u isa DataType && !isempty(u.parameters)) || return false
    FT = u.parameters[1]
    tn = CC.declared_typename(FT)
    (tn !== nothing && _has_declared(FT)) || return false
    CC.declared_entries_trusted(tn) || return false
    # (not where an argument carries the module's own code, a function, a closure or a callable of the module: the callee
    # runs it, so its body is the module's check, the review of FT-S3, V1)
    for i in 2:length(u.parameters)
        CC.carries_module_code(u.parameters[i], root) && return false
    end
    return any(e -> tt <: (e::Core.SimpleVector)[1], _entries_at(FT))
end

# Whether a call at `tt` is an operation of the set a stand-in in it is declared under (traits §14.1): an entry of the set
# for the function applies at the call's types, `Self` positions included (compiler §7.1). The member's own method serves
# it, so it needs no method at the stand-in (`isless(a, b)` at `T <: Comparable`, a declared function too).
function _standin_operation(@nospecialize(tt))
    u = Base.unwrap_unionall(tt)
    (u isa DataType && !isempty(u.parameters)) || return false
    FT = u.parameters[1]
    es = Any[]
    for i in 2:length(u.parameters)
        X = CC.standin_set(u.parameters[i])
        X === nothing || CC.operation_entries!(es, FT, X, 0)
    end
    return any(e -> (try CC.operation_entry_result(e::Core.SimpleVector, tt) !== nothing catch; false end), es)
end

function _walk_one_call!(iw::_InstanceWalk, @nospecialize(tt), @nospecialize(rt), own::Bool, loc, root::Module,
                         rd::_WalkReadings, world::UInt, k::Int)
    disp = Base.isdispatchtuple(tt)
    FT = (tt::DataType).parameters[1]
    push!(iw.called, FT)
    if _typed_by_declaration(FT, tt)
        # an operation's or a declared function's call is settled by its declaration (traits §14.3: rule 10 and the
        # membership's check hold its methods): followed where one method takes it at its types, else left to it
        got = disp ? (try Base._methods_by_ftype(tt, 1, world) catch; nothing end) : nothing
        # ... where a method takes it: a declaration types a call's result, it makes no method. In the module's own code
        # a declared call at an open value that no method takes at the stand-in only raises there (§14.1), whatever its
        # declaration: a declared signature takes an unbounded variable only where a method covers every type (§14.3)
        if own && got isa Vector && isempty(got) && mentions_standin(tt) && !_standin_operation(tt)
            push!(iw.faults, (k, :needs_method, string(_callform(tt), " has no method at the open value: its declaration ",
                "types the result, no method covers the variable; bound it by a trait whose contract has the function, in ", loc)))
            return
        end
        # the check stops at a declaration (traits §14.3): a declared function's call within a declared signature whose
        # methods are held to it (Base's; a checked package's) is not followed into its method
        if _declaration_settles(tt, root)
            got isa Vector && length(got) == 1 && push!(iw.settled, (tt, (got[1]::Core.MethodMatch).method))
            return
        end
        if got isa Vector && length(got) == 1
            callee = (got[1]::Core.MethodMatch).method
            if !_within_module(callee.module, root) && _in_fully_typed_mode(callee)
                push!(iw.settled, (tt, callee))     # a fully typed dependency's: its residuals carry up (V4)
            else
                push!(iw.pushes, (tt, nothing))
            end
        end
        return
    end
    got = try Base._methods_by_ftype(tt, disp ? 1 : -1, world) catch; nothing end
    got isa Vector || (own && push!(iw.faults, (k, :unfollowed, string("the methods at ", _callform(tt), " cannot be listed, in ", loc))); return)
    # in the module's own code, a call at an open value that a method takes and that only raises: the generic code it
    # reaches raises for every type the variable may take. It needs a method the stand-in has not: a "no method" in
    # disguise. A raise on purpose raises at the variable's bound too (rule 7)
    if own && disp && rt === Union{} && !isempty(got) && _may_return_memo(rd, tt, world) &&
       !(length(got) == 1 && _within_module((got[1]::Core.MethodMatch).method.module, root))
        push!(iw.faults, (k, :throws, string(_callform(tt), " only raises at the open value and may return at its bound, in ", loc)))
        return
    end
    isempty(got) && return                     # no method: the closed check reports it
    if !disp
        # an abstract argument (a value known by its trait, an abstract field): every method that may take the call runs
        # somewhere, each walked at its own meeting with the call (at most 32); the dispatch test asks the rest
        length(got) > 32 && (own && push!(iw.faults, (k, :unfollowed, string(_callform(tt), " may take more than 32 methods, in ", loc))); return)
        m0s = Method[]
        for g in got
            g = g::Core.MethodMatch
            push!(m0s, g.method)
            !_within_module(g.method.module, root) && _in_fully_typed_mode(g.method) && continue
            push!(iw.pushes, (g.spec_types, g))
        end
        dt, df = _dispatch_tests(tt, m0s, world, loc, root)
        append!(iw.tests, dt)
        for (kk, what) in df
            push!(iw.faults, (kk, :dispatch, what))
        end
        return
    end
    if length(got) != 1
        own && push!(iw.faults, (k, :unfollowed, string(_callform(tt), " may take several methods the check cannot tell apart, in ", loc)))
        return
    end
    match = got[1]::Core.MethodMatch
    # uniform dispatch (traits §14.1): where a further method at the variables' bounds is the package's own, the call is a
    # type test by dispatch (the review of FT-S1: keyed on the methods' owner, so a closure, a callable struct and a
    # keyword call's sorter are asked too)
    dt, df = _dispatch_tests(tt, Method[match.method], world, loc, root)
    append!(iw.tests, dt)
    for (kk, what) in df
        push!(iw.faults, (kk, :dispatch, what))
    end
    callee = match.method
    # (a fully typed dependency's method is covered by its own check; its residuals carry up to the entry, V4)
    !_within_module(callee.module, root) && _in_fully_typed_mode(callee) && (push!(iw.settled, (tt, callee)); return)
    push!(iw.pushes, disp ? (tt, nothing) : (tt, callee))
    return
end

# A value computed from an open type that folds at the stand-in and not where nothing is known of the variable, passed
# to a call (the review of FT-S1, S4: `_f(Val(isbitstype(T)), x)`): a type test where one is read in it, else a fault
function _folded_values!(res::_WalkResult, src, spt, gsrc, reach, loc)
    sv = src.ssavaluetypes
    sv isa Vector || return
    gsv = gsrc === nothing ? nothing : gsrc.ssavaluetypes
    used = falses(length(src.code))
    for (i, st) in enumerate(src.code)
        reach[i] || continue
        Meta.isexpr(st, :(=)) && (st = st.args[2])
        Meta.isexpr(st, :call) || continue
        for a in st.args[2:end]
            a isa Core.SSAValue && a.id <= length(used) && (used[a.id] = true)
        end
    end
    for i in 1:length(src.code)
        (reach[i] && used[i]) || continue
        t = sv[i]
        t isa Core.Const || continue
        v = t.val
        (v isa Type && mentions_standin(v)) && continue
        mentions_standin(typeof(v)) && continue
        v isa Function && continue
        ks = _slice_standins(src, spt, Core.SSAValue(i), 0)
        isempty(ks) && continue
        if gsv isa Vector && i <= length(gsv)
            gt = gsv[i]
            (gt isa Core.Const && isequal(gt.val, v)) && continue
        elseif gsrc === nothing
            push!(res.faults, (minimum(ks), :folded, string("a value computed from an open type (statement ", i, " in ", loc,
                ") folds at the stand-in, and the check has no reading where nothing is known of the variable")))
            continue
        end
        tst = _test_of(src, spt, Core.SSAValue(i), 0)
        if tst !== nothing && tst[2] isa Type
            push!(res.tests, (tst[1], tst[2], string(tst[3], ", a value passed on at ", loc)))
        elseif tst !== nothing && tst[2] === :independent
            continue
        else
            push!(res.faults, (minimum(ks), :folded, string("a value computed from an open type (statement ", i, " in ", loc,
                ") folds at the stand-in and reaches a call: test the type (`isa`), or bound the variable by a trait")))
        end
    end
    return
end

# --- uniform dispatch and builtins at open values (traits §14.1) -------------------------------------------------------

# the stand-in a variable of a generalized signature stands for (`_gen` names it `V<k>`), or 0
function _var_standin(v::TypeVar)
    s = string(v.name)
    startswith(s, "V") || return 0
    return something(tryparse(Int, s[nextind(s, 1):end]), 0)
end

# whether `v` occurs in an invariant position of `T`: a parameter of a type that is no tuple
function _invariant_in(@nospecialize(T), v::TypeVar, inv::Bool = false, depth::Int = 0)
    depth > 12 && return false
    T === v && return inv
    if T isa DataType
        tup = T.name === Tuple.name
        for p in T.parameters
            _invariant_in(p, v, inv || !tup, depth + 1) && return true
        end
    elseif T isa Union
        return _invariant_in(T.a, v, inv, depth + 1) || _invariant_in(T.b, v, inv, depth + 1)
    elseif T isa UnionAll
        return _invariant_in(T.var.ub, v, true, depth + 1) || _invariant_in(T.body, v, inv, depth + 1)
    elseif T isa Core.TypeofVararg
        return isdefined(T, :T) && _invariant_in(T.T, v, inv, depth + 1)
    end
    return false
end

# The type tests by dispatch at a call `tt` that holds stand-ins, where the method `m0` takes it: each method that may
# take the call where nothing is known of the variables (at `_generalize(tt)`) and is not `m0` narrows each variable it
# binds to the type its signature asks (`(variable, type, the test)`). A method that binds a variable to an abstract type
# exactly (`Vector{Any}`) takes the call only at an instance at a type that is no declared type (rule 6), the program's
# (the composing argument's third lemma), and narrows nothing. A method that narrows no variable otherwise (two
# variables equal, `f(x::T, y::T)`) is a fault: the check cannot narrow at it. Returns (tests, faults).
# An exact narrowing: the variable is the type itself (an invariant binding, `Vector{Union{Int, Missing}}`), not a
# stand-in under it
struct _Exact
    T::Any
end

function _dispatch_tests(@nospecialize(tt), m0s::Vector{Method}, world::UInt, loc, root::Module)
    tests = Tuple{Int,Any,String}[]
    faults = Tuple{Int,String}[]
    G = _generalize(tt)
    G === nothing && return tests, faults
    # (with the methods ambiguous at an instance: the review of FT-S1, S5)
    ms = try Base._methods_by_ftype(G, nothing, -1, world, true, Ref{UInt}(typemin(UInt)), Ref{UInt}(typemax(UInt)), Ptr{Int32}(C_NULL)) catch; nothing end
    ms isa Vector || return tests, faults
    m0m = m0s[1]
    vars = TypeVar[]
    g = G
    while g isa UnionAll
        push!(vars, g.var); g = g.body
    end
    covers = length(m0s) == 1 && (try G <: m0m.sig catch; false end)
    fk = _reach_lookup_key((Base.unwrap_unionall(tt)::DataType).parameters[1])
    fowned = fk isa Core.TypeName ? _within_module(fk.module, root) : fk isa DataType ? _within_module(fk.name.module, root) : false
    for mm in ms
        mm = mm::Core.MethodMatch
        m = mm.method
        any(x -> x === m, m0s) && continue
        # the package's own methods (the review of FT-S1: keyed on the methods' owner), and any method of the package's own
        # function (a pirate's, after the end: §12.2); a method elsewhere is rule 14's residual (Base's undeclared
        # functions) or another package's, which the boundary pass judges
        ((_within_module(m.module, root) && m.module !== StandIns) || fowned) || continue
        # less specific than a method that takes the call at every type the variables may take: never selected
        covers && ccall(:jl_type_morespecific, Cint, (Any, Any), m0m.sig, m.sig) != 0 && continue
        found = Tuple{Int,Any,Bool}[]     # (variable, type, exact)
        bad = String[]
        for pass in (:alone, :joint)
            for v in vars
                k = _var_standin(v)
                k == 0 && continue
                Gc = pass === :alone ? _generalize_one(tt, k) : G
                Gc isa UnionAll || continue
                r = _dispatch_binding(m.sig, Gc, pass === :alone ? Gc.var : v)
                r === nothing && continue
                S, exact = r
                if exact && !(isconcretetype(S) || _istrait_type(S) || is_declared_type(S))
                    # an instance at a type no declaration admits (rule 6): the check cannot narrow to it
                    push!(bad, string(S))
                    continue
                end
                push!(found, (k, S, exact))
            end
            isempty(found) && isempty(bad) || break
        end
        for (k, S, exact) in found
            push!(tests, (k, exact ? _Exact(S) : S, string("dispatch: ", _callform(m.sig), " takes ", _callform(tt), " where the open type is ",
                                       (exact || isconcretetype(S)) ? "" : "a subtype of ", S, ", in ", loc)))
        end
        ks = standins_in(tt)
        k0 = isempty(ks) ? 0 : minimum(ks)
        for S in bad
            push!(faults, (k0, string("dispatch: ", _callform(m.sig), " takes ", _callform(tt), " where the open type is ", S,
                " exactly, a type no declaration admits (rule 6): the check cannot narrow to it; in ", loc)))
        end
        if isempty(found) && isempty(bad)
            push!(faults, (k0, string("dispatch: ", _callform(m.sig), " may take ", _callform(tt),
                " where nothing is known of the variables, and narrows no variable alone; in ", loc)))
        end
    end
    return tests, faults
end

# The type a method's signature asks of the variable `v` of a generalized call `Gc`: `(type, exact)`, where `exact` says
# the variable is bound to it in an invariant position; `nothing` where the method does not meet the call or asks nothing
# of the variable. A binding that is a variable is read at its bound (through a chain of variables); the method's own
# variables left free in it are wrapped.
function _dispatch_binding(@nospecialize(msig), @nospecialize(Gc), v::TypeVar)
    env = try ccall(:jl_type_intersection_with_env, Any, (Any, Any), msig, Gc)::Core.SimpleVector catch; return nothing end
    env[1] === Union{} && return nothing
    gv = TypeVar[]
    g = Gc
    while g isa UnionAll
        push!(gv, g.var); g = g.body
    end
    i = findfirst(x -> x === v, gv)
    (i === nothing || i > length(env[2])) && return nothing
    b = env[2][i]
    b === v && return nothing
    S = _upper(b)
    S isa Type || return nothing
    S = _close_free(S)
    # an exact binding is the type itself, its bound too (`Vector{Any}` binds `Any`): the review of FT-S1, S6
    exact = !(b isa TypeVar) && _invariant_in(g, v)
    exact && return (S, true)
    S == v.ub && return nothing
    return (S, false)
end
# a type with each free variable it holds wrapped (`Vector{T}` with `T` free is `Vector{T} where T`)
function _close_free(@nospecialize(S))
    Base.has_free_typevars(S) || return S
    fv = TypeVar[]
    _free_vars_of!(fv, S, TypeVar[], 0)
    for v in fv
        S = UnionAll(v, S)
    end
    return S
end
function _free_vars_of!(acc::Vector{TypeVar}, @nospecialize(T), bound::Vector{TypeVar}, depth::Int)
    depth > 12 && return acc
    if T isa TypeVar
        any(x -> x === T, bound) || any(x -> x === T, acc) || push!(acc, T)
    elseif T isa UnionAll
        _free_vars_of!(acc, T.var.ub, bound, depth + 1)
        _free_vars_of!(acc, T.body, TypeVar[bound..., T.var], depth + 1)
    elseif T isa Union
        _free_vars_of!(acc, T.a, bound, depth + 1); _free_vars_of!(acc, T.b, bound, depth + 1)
    elseif T isa DataType
        for p in T.parameters
            _free_vars_of!(acc, p, bound, depth + 1)
        end
    elseif T isa Core.TypeofVararg
        isdefined(T, :T) && _free_vars_of!(acc, T.T, bound, depth + 1)
    end
    return acc
end
# a call's types with only the stand-in `k` replaced by a variable under its bound
function _generalize_one(@nospecialize(X), k::Int)
    vs = TypeVar[]
    body = _gen_one(X, k, vs, 0)
    body === nothing && return nothing
    isempty(vs) && return nothing
    return UnionAll(vs[1], body)
end
function _gen_one(@nospecialize(T), k::Int, vs::Vector{TypeVar}, depth::Int)
    depth > 8 && return T
    if T isa DataType
        if standin_id(T) == k
            isempty(vs) || return vs[1]
            u = get(_UNDER_OF, T, nothing)
            v = TypeVar(Symbol("V", k), u === nothing ? Any : u[1]); push!(vs, v)
            return v
        end
        isempty(T.parameters) && return T
        ps = Any[p isa Type ? _gen_one(p, k, vs, depth + 1) : p for p in T.parameters]
        any(x -> x === nothing, ps) && return nothing
        return try T.name.wrapper{ps...} catch; nothing end
    elseif T isa Union
        a = _gen_one(T.a, k, vs, depth + 1); b = _gen_one(T.b, k, vs, depth + 1)
        (a === nothing || b === nothing) && return nothing
        return Union{a, b}
    end
    return T
end

# a builtin's call as written, for a message
_builtin_form(@nospecialize(f), ats) = string(f, "(", join((a isa Core.Const ? repr(a.val) : string("::", _tstr(CC.widenconst(a))) for a in ats), ", "), ")")

# Whether a builtin's call at types that hold stand-ins may return where nothing is known of the variables: its
# transfer function at the arguments generalized (each stand-in its bound)
function _builtin_may_return_at_bound(@nospecialize(f), ats::Vector{Any}, world::UInt; interp = CC.NativeInterpreter(world))
    gats = Any[]
    for a in ats
        T = CC.widenconst(a)
        if !mentions_standin(T)
            push!(gats, a)
        elseif standin_id(T) != 0
            u = get(_UNDER_OF, T, nothing)
            push!(gats, u === nothing ? Any : u[1])
        else
            G = _generalize(T)
            push!(gats, G === nothing ? Any : G)
        end
    end
    rt = try CC.builtin_tfunction(interp, f, gats, nothing) catch; return true end
    return rt !== Union{}
end


# The statements of an inferred, unoptimized body that run: from the first, along the branches a condition does not
# fold away, to a return or a statement that never returns
function _reachable(src::Core.CodeInfo, spt)
    n = length(src.code)
    reach = falses(n)
    work = Int[1]
    sv = src.ssavaluetypes
    while !isempty(work)
        i = pop!(work)
        while 1 <= i <= n && !reach[i]
            reach[i] = true
            st = src.code[i]
            if st isa Core.GotoNode
                i = st.label; continue
            elseif st isa Core.GotoIfNot
                c = try CC.argextype(st.cond, src, spt) catch; Any end
                if c isa Core.Const && c.val === true
                    i += 1
                elseif c isa Core.Const && c.val === false
                    i = st.dest
                else
                    push!(work, st.dest); i += 1
                end
                continue
            elseif st isa Core.ReturnNode
                break
            elseif st isa Core.EnterNode
                st.catch_dest == 0 || push!(work, st.catch_dest)
            end
            (sv isa Vector && sv[i] === Union{} && (Meta.isexpr(st, :call) || Meta.isexpr(st, :invoke) ||
                (Meta.isexpr(st, :(=)) && (Meta.isexpr(st.args[2], :call) || Meta.isexpr(st.args[2], :invoke))))) && break
            i += 1
        end
    end
    return reach
end

# a builtin type test on a stand-in, folded: (variable, narrowed type or nothing, the test's text), or nothing
function _builtin_test(@nospecialize(f), ats)
    length(ats) == 2 || return nothing
    if f === isa && ats[2] isa Core.Const && ats[2].val isa Type
        X, S = CC.widenconst(ats[1]), ats[2].val
        k = standin_id(X)
        _depends(X, S) || return (0, :independent, "")
        k != 0 && return (k, S, string("isa(", _tstr(X), ", ", S, ")"))
        return (minimum(standins_in(Tuple{X, S})), nothing, string("isa(", _tstr(X), ", ", S, ")"))
    elseif f === (<:) && ats[1] isa Core.Const && ats[2] isa Core.Const && ats[1].val isa Type
        A, B = ats[1].val, ats[2].val
        k = standin_id(A)
        _depends(A, B) || return (0, :independent, "")
        k != 0 && return (k, B, string(_tstr(A), " <: ", B))
        return (minimum(standins_in(Tuple{A, B})), nothing, string(_tstr(A), " <: ", B))
    elseif f === (===)
        for (a, b) in ((ats[1], ats[2]), (ats[2], ats[1]))
            if a isa Core.Const && a.val isa Type && standin_id(a.val) != 0 && b isa Core.Const && b.val isa Type
                return (standin_id(a.val), b.val, string("typeof(x) === ", b.val))
            end
            k = standin_id(CC.widenconst(a))
            if k != 0 && !(a isa Core.Const)
                bt = b isa Core.Const ? typeof(b.val) : CC.widenconst(b)
                standin_id(bt) != 0 && continue
                return (k, Base.isdispatchelem(bt) ? bt : nothing,
                        string("x === ", b isa Core.Const ? repr(b.val) : string("a value of ", bt)))
            end
        end
    end
    return nothing
end

# A branch in the module's own code: where its condition folds at the stand-ins and not at the generalized signature
# (or, where that is not read, where it is a builtin test on a stand-in that depends on it), it is decided by an open
# variable's type. A type test narrows; any other is a fault.
# A branch needs a `Bool` (traits §14.1, §14.3): `if`, `while`, `&&`, `||` and `?:` take a `Bool` only. In the module's own
# code a condition typed by a set with a member that is no `Bool` (`BoolLike`, the declared result of `==` at an
# unbounded variable) is a fault, as `ifelse`'s first argument is by rule 13: at such a member the branch can only raise.
function _bool_condition!(res::_WalkResult, src, spt, @nospecialize(cond), k::Int, loc)
    ct = try CC.widenconst(CC.argextype(cond, src, spt)) catch; return end
    (ct === Union{} || ct <: Bool) && return
    ccall(:jl_has_open_set, Cint, (Any,), ct) != 0 || return
    push!(res.faults, (k, :branch, string("a branch needs a `Bool`: its condition is ", _tstr(ct), ", in ", loc,
        ". Bound the variable by `Base.Equatable` (`==` is then a `Bool`), or compare with `isequal`")))
    return
end

function _branch_test!(res::_WalkResult, src, spt, gsrc, i::Int, @nospecialize(cond), loc, world)
    ct = try CC.argextype(cond, src, spt) catch; return end
    (ct isa Core.Const && ct.val isa Bool) || return
    if gsrc !== nothing
        gt = try CC.argextype(cond, gsrc, CC.EMPTY_SPTYPES) catch; nothing end
        # with the variable unknown the condition folds the same way: not decided by its type
        gt isa Core.Const && gt.val === ct.val && return
    end
    t = _test_of(src, spt, cond, 0)
    # a test that holds, or fails, at every type the variables may take is decided by no variable's type
    t !== nothing && t[2] === :independent && return
    if t === nothing
        # not a type test, or not on a stand-in: a fault only where the condition depends on one
        ks = _slice_standins(src, spt, cond, 0)
        isempty(ks) && return
        if gsrc === nothing
            # no reading where nothing is known of the variable: the branch is a fault (the review of FT-S1, S3)
            push!(res.faults, (minimum(ks), :test, string("the branch at ", loc, " (statement ", i,
                ") folds at the stand-in, and the check has no reading where nothing is known of the variable: bound the variable by a trait, or test its type")))
            return
        end
        push!(res.faults, (minimum(ks), :test, string("the branch at ", loc, " (statement ", i,
            ") is decided by the type of an open variable, by no type test: bound the variable by a trait, or test its type")))
        return
    end
    k, S, what = t
    if S === nothing
        push!(res.faults, (k, :test, string(what, " at ", loc, " is decided by the type of an open variable, and narrows no variable")))
    else
        push!(res.tests, (k, S, string(what, " at ", loc)))
    end
end

# the type test that decides a condition: a builtin test on a stand-in, or a call whose result is one (`isnothing(x)`)
function _test_of(src, spt, @nospecialize(cond), depth::Int)
    depth > 3 && return nothing
    cond isa Core.SSAValue || return nothing
    st = src.code[cond.id]
    Meta.isexpr(st, :(=)) && (st = st.args[2])
    Meta.isexpr(st, :call) || return nothing
    fT = try CC.argextype(st.args[1], src, spt) catch; return nothing end
    f = fT isa Core.Const ? fT.val : (fT isa DataType && isdefined(fT, :instance)) ? fT.instance : nothing
    f === nothing && return nothing
    ats = Any[try CC.argextype(a, src, spt) catch; Any end for a in st.args[2:end]]
    if f isa Core.Builtin
        f === (!) && return _test_of(src, spt, st.args[2], depth + 1)
        return _builtin_test(f, ats)
    end
    f === (!) && length(st.args) == 2 && return _test_of(src, spt, st.args[2], depth + 1)
    # a function whose result is the test (`isnothing(x) = x === nothing`): the test in its body
    wts = Any[CC.widenconst(a) for a in ats]
    tt = try Tuple{typeof(f), wts...} catch; return nothing end
    world = Base.get_world_counter()
    csrc = _unopt(tt, world)
    csrc === nothing && return nothing
    ms = Base._methods_by_ftype(tt, 1, world)
    (ms isa Vector && length(ms) == 1) || return nothing
    cmi = try CC.specialize_method(ms[1]::Core.MethodMatch) catch; return nothing end
    cspt = CC.sptypes_from_meth_instance(cmi)
    for st2 in csrc.code
        st2 isa Core.ReturnNode && isdefined(st2, :val) || continue
        t = _test_of(csrc, cspt, st2.val, depth + 1)
        t === nothing || return (t[1], t[2], string(f isa Function ? nameof(f) : f, ": ", t[3]))
    end
    return nothing
end

# the stand-ins a value depends on: in its type, or in the arguments of the statements that compute it
function _slice_standins(src, spt, @nospecialize(x), depth::Int, acc::Set{Int} = Set{Int}())
    depth > 6 && return acc
    t = try CC.argextype(x, src, spt) catch; return acc end
    t isa Core.Const || standins_in(t, acc)
    x isa Core.SSAValue || return acc
    st = src.code[x.id]
    Meta.isexpr(st, :(=)) && (st = st.args[2])
    st isa Expr || return acc
    for a in (st.head === :call ? st.args[2:end] : st.args)
        (a isa Core.SSAValue || a isa Core.Argument || a isa Core.SlotNumber) || continue
        ta = try CC.argextype(a, src, spt) catch; continue end
        standins_in(ta, acc)
        a isa Core.SSAValue && _slice_standins(src, spt, a, depth + 1, acc)
    end
    return acc
end
