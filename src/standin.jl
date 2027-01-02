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
`:trait` (a function's `Callable`, read at its box; an intersection, at itself or its box), `:member` (bounded by a trait; at a fresh
`mutable struct <: X`, which the compiler reads as a member of `X`), `:open` (at `Opaque{k}`), `:under` (bounded by an abstract type that is
no trait; at a fresh `mutable struct <: S`), `:contract` (a type with a contract, `IO`; read at the type),
`:concrete`, `:place`.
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
    unhandled::Vector{String}
    members::Bool       # a variable or a value at a trait at a stand-in under it (not at a place)
    at::Vector{Int}     # the part each variable bounded by a union is read at, in the order the variables are met
    parts::Vector{Int}  # the number of each one's parts
    open::Vector{Symbol}        # the named variables read as a union of types (`check_fully_typed(M; unions = true)`)
    part::Int                   # added to a stand-in's number: which of such a union's two it is (`FIRST_OF_TWO`, `SECOND_OF_TWO`)
end
# **The two stand-ins of a variable read as a union** know each other by their numbers: the first's is `FIRST_OF_TWO + k`, the second's `SECOND_OF_TWO + k`
# (a signature has fewer than `SECOND_OF_TWO - FIRST_OF_TWO` stand-ins); two made later by narrowing both are entered in `TWINS`.
const FIRST_OF_TWO = 40_000
const SECOND_OF_TWO = 60_000
const TWINS = Dict{Int,Int}()
twin_of(n::Int) = FIRST_OF_TWO < n < SECOND_OF_TWO ? n + (SECOND_OF_TWO - FIRST_OF_TWO) :
                  SECOND_OF_TWO < n < 2SECOND_OF_TWO - FIRST_OF_TWO ? n - (SECOND_OF_TWO - FIRST_OF_TWO) : get(TWINS, n, 0)
_SigBuild(; members::Bool = true, at::Vector{Int} = Int[], open::Vector{Symbol} = Symbol[]) = _SigBuild(StandInVar[], 0, String[], members, at, Int[], open, 0)

# **A variable bounded by a union is read at each of its parts** (traits §14.1): what it stands for is one of them, or lies under one, and never
# the union, as a variable with no bound stands for one type. Which part: `check_signatures` makes a signature for each.
function _part!(b::_SigBuild, @nospecialize(ub))
    ub isa Union || return ub
    us = Base.uniontypes(ub)
    push!(b.parts, length(us))
    return us[get(b.at, length(b.parts), 1)]
end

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

# The stand-in of a variable bounded by the trait instance `Xc` (traits §14.1): one opaque stand-in declared under it, which the compiler reads
# as a member (compiler §7.1), so that two values of the variable are of one type, as at every member (`a + b` at `T <: Arithmetic`, `[x, y]`), and what
# holds them names it (`Wr{T}`, `Vector{T}`); and of an argument with no variable, `x::X`, each its own. (The box: a variable's under a
# `Callable`: a function is kept in its box or its wrapper, which the code may ask, `F <: Dynamic`; and under an intersection, where no stand-in stands,
# traits T-200.)
function _bounded_standin!(b::_SigBuild, vv::StandInVar, @nospecialize(Xc))
    if b.members && !_is_all(Xc) && !_is_callable(Xc)
        S = opaque_under(Xc, vv.k)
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
    k = b.next + b.part
    s = kind === :open ? Opaque{k} : kind === :under ? opaque_under(bound, k) : bound
    v = StandInVar(k, string(name), kind, bound, s)
    push!(b.vars, v)
    return v
end

# the box of a trait, its open parameters at stand-ins (or boxes, where a parameter is bounded by a trait)
function _close_trait!(b::_SigBuild, @nospecialize(X), label)
    while X isa UnionAll
        v = X.var
        ub = _part!(b, v.ub)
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
            tuple_standin(_newvar!(b, "$(v.name) of $label", :open, Any).k)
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

# An argument's type at the check: a stand-in of its own at a trait and at an implicit variable, a type under an abstract type. **A value known by
# its trait is no box** (finding 1311): `x::X` is some member, whose type is its own, so it fits no method for boxes, and `x::X, y::X` are of two
# types. Only what names a box is read at one (`box`: `x::Dynamic{<:X}`), and a function, which is kept in its box or its wrapper (`f::Callable{A, R}`).
function _check_arg!(b::_SigBuild, @nospecialize(p), label, depth::Int = 0; box::Bool = false)
    depth > 6 && return p
    p isa TypeVar && return _upper(p)
    p isa DataType && p <: Core.Dynamic && return p
    X = _box_trait(p)
    if X !== nothing
        vv = _newvar!(b, label, :trait, X)
        Xc = _close_trait!(b, X, label)
        Xc === nothing && return nothing
        # (under an intersection no stand-in stands, traits T-200: at the trait itself, of which two values are never known to be of one type)
        box || _is_callable(Xc) || return _is_all(Xc) ? (vv.standin = Xc) : _bounded_standin!(b, vv, Xc)
        return vv.standin = try Core.Dynamic{Xc} catch; push!(b.unhandled, "box of $X"); nothing end
    end
    p === Any && return _newvar!(b, label, :open, Any).standin
    if p isa Union
        arms = Any[_check_arg!(b, t, label, depth + 1) for t in Base.uniontypes(p)]
        return any(x -> x === nothing, arms) ? nothing : Union{arms...}      # (an arm that cannot be formed: `b.unhandled` says why)
    end
    if p isa UnionAll && _counts(p)
        # (the number of a tuple's elements stays open)
        q = _check_arg!(b, p.body, label, depth + 1)
        return q isa Type && Base.has_typevar(q, p.var) ? UnionAll(p.var, q) : q
    end
    if p isa UnionAll
        # a family written bare (`Vector`, `AbstractVector`): its variables at stand-ins
        v = p.var
        ub = _part!(b, v.ub)
        # (a value known by its trait, written `Dynamic{<:X}`, as a joint method's receiver is: at the box, as `x::X`)
        p.body isa DataType && p.body.name === _KEPT_NAMES[1] && p.body.parameters[1] === v && _istrait_type(ub) && return _check_arg!(b, ub, label, depth + 1; box = true)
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
            x = va ? _check_elements!(b, q, label, depth + 1) : _check_arg!(b, q, label, depth + 1)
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
    check_signatures(m::Method) -> Vector{CheckSignature}

`m`'s signatures for the check, one for each part of the unions its variables are bounded by (`f(v::Vector{T}) where {T <: Union{Int, Float64}}`
at `Vector{Int}` and at `Vector{Float64}`); [`check_signature`](@ref) is the first. Each variable on its own: two with two parts have four.
`open`: the variables of these names stand for a union, `Union{T, T_2}` of two stand-ins under the bound, or of every part of it (`union_variables`).
"""
function check_signatures(m::Method; sig = m.sig, open::Vector{Symbol} = Symbol[])
    out = CheckSignature[]
    at = Int[]
    while true
        b = _SigBuild(; at, open)
        push!(out, _check_signature(b, m, sig))
        n = b.parts
        (out[end].sig === nothing || isempty(n)) && return out
        prod(Float64, n) > MOST_PARTS && return [CheckSignature(m, nothing, out[1].vars, String["more than $MOST_PARTS parts of the unions its variables are bounded by"])]
        # (the next: the last variable that has a part left, and those after it from their first)
        at = Int[get(at, i, 1) for i in eachindex(n)]
        i = findlast(i -> at[i] < n[i], eachindex(n))
        i === nothing && return out
        at = push!(at[1:i-1], at[i] + 1)
    end
end
const MOST_PARTS = 256

# The named variables of a signature that a call may bind to a union of types, each with its bound: one that stands inside another type (`v::Vector{T}`,
# `::Type{T}`, `xs::Indexable{T}`) or in another variable's bound. One that stands at arguments alone (`x::T, y::T`) is the type of a value, which is
# no union. Not among them: a variable that counts (`Array{T, N}`), one whose bound has one type (`T <: Int`), and one under a function's trait or an
# intersection, which the check reads at a box (traits T-200).
function union_variables(@nospecialize(sig))
    vars = TypeVar[]
    while sig isa UnionAll; push!(vars, sig.var); sig = sig.body; end
    ps = (sig::DataType).parameters
    counted = Set{TypeVar}()
    foreach(p -> _countvars!(counted, p), ps)
    foreach(v -> (_countvars!(counted, v.lb); _countvars!(counted, v.ub)), vars)
    one_type(@nospecialize(t)) = Base.isdispatchelem(t) || _istrait_type(t) && (_is_callable(t) || _is_all(t))
    return Pair{Symbol,Any}[v.name => v.ub for v in vars if !(v in counted) && !one_type(v.ub) &&
                            (any(p -> _inside(v, p), ps) || any(w -> w.ub !== v && _inside(v, w.ub) || w.lb !== v && _inside(v, w.lb), vars))]
end
# whether the variable stands in `p` at another place than as a value's type
function _inside(v::TypeVar, @nospecialize(p))
    p === v && return false
    p isa Core.TypeofVararg && return isdefined(p, :T) && _inside(v, p.T)
    p isa Union && return _inside(v, p.a) || _inside(v, p.b)
    p isa UnionAll && return _inside(v, p.body) || Base.has_typevar(p.var.ub, v)
    p isa DataType && p.name === Tuple.name && return any(q -> _inside(v, q), p.parameters)
    return p isa Type && Base.has_typevar(p, v)
end

"""
    check_signature(m::Method) -> CheckSignature

`m`'s signature for the check (rule 7): a fresh `mutable struct <: X` at an argument or a variable at a trait `X`, its open parameters at
stand-ins (a function's `Callable` at its box); an opaque stand-in `Opaque{k}` at each open variable (a `where` variable with no bound, an untyped argument, a family's
parameter written bare, a trait's parameter left open); a fresh `mutable struct <: S` for a variable or an argument
bounded by an abstract type `S` that is no trait; a type with a contract (`IO`) as written, read at its contract;
concrete types as written; a variable bounded by a union at the first of its parts ([`check_signatures`](@ref): at each); a vararg at any number
of values, as each number of elements. A variable that only bounds others from above (`X` of `x::S where {X,
S<:X}`) is read out of the signature: `S` is at `X`'s own bound. One that another argument fixes, with a variable below it
(`v::Vector{X}, x::S`), is at the union of its own stand-in and that one's: `S` is one of the types under `X`, not `X`; so
is a variable with a lower bound (`v::Vector{S}` with `S>:T`).
"""
check_signature(m::Method; sig = m.sig) = _check_signature(_SigBuild(), m, sig)
function _check_signature(b::_SigBuild, m::Method, @nospecialize(sig))
    vars = TypeVar[]
    while sig isa UnionAll
        v, sig = sig.var, sig.body
        # (a bound with a part that is another variable, `T <: Union{Nothing, U}`: at that part, `T <: U`)
        if v.ub isa Union && any(t -> t isa TypeVar, Base.uniontypes(v.ub)) && !(v.name in b.open)
            w = TypeVar(v.name, v.lb, _part!(b, v.ub))
            v, sig = w, _substv(sig, v, w)
        end
        push!(vars, v)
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
    # what stands for a variable under the bound `ub`
    function at_bound(v::TypeVar, @nospecialize(ub), name::String)
        return if v in countvars
            v
        elseif _istrait_type(ub)
            vv = _newvar!(b, name, :trait, ub)
            Xc = _close_trait!(b, ub, name)
            # the parameter of a kept form (`c::Dynamic{<:Column{T}}`) is the trait itself
            Xc === nothing ? nothing : _in_kept_form(v, ps) ? (vv.standin = Xc) : _bounded_standin!(b, vv, Xc)
        elseif ub === Any
            _newvar!(b, name, :open, Any).standin
        elseif is_standin(ub)
            # (within another variable, which the signature does not say as `T <: U`: a struct's parameter, `N{T, S <: Union{Nothing, T}}`)
            push!(b.unhandled, "variable $(v.name) under another one"); nothing
        elseif ub isa Type && Base.isdispatchelem(ub)
            _newvar!(b, name, :concrete, ub).standin
        elseif ub isa Type && _has_contract(ub)
            _newvar!(b, name, :contract, ub).standin
        elseif ub isa Type && isabstracttype(ub) && !(ub isa UnionAll) && !_has_free(ub)
            _newvar!(b, name, :under, ub).standin
        elseif ub isa Type && !_has_free(ub)
            # a family as a bound (`T <: AbstractVector`, `T <: Tuple`): an argument built from it
            vv = _newvar!(b, name, :under, ub)
            vv.standin = _check_arg!(b, ub, name)
        else
            push!(b.unhandled, "variable $(v.name) <: $ub"); nothing
        end
    end
    function value!(v::TypeVar)
        haskey(vals, v) && return
        vals[v] = nothing
        # read out: it only bounds others from above
        !any(p -> p === v, ps) && any(w -> w.ub === v, vars) && !_limits_below(v, ps) && return
        ub = implied(v)
        failed && return
        ub isa Type && foreach(w -> Base.has_typevar(ub, w) && (ub = UnionAll(w, ub)), countvars)
        # (read open, `check_signatures(m; open)`: at every part at once, or at two types of its own, which nothing says are one)
        opened = !(v in countvars) && v.name in b.open
        v in countvars || opened || (ub = _part!(b, ub))
        val = if opened
            us = Any[]
            for t in Base.uniontypes(ub)
                n = b.next
                b.part = FIRST_OF_TWO
                push!(us, at_bound(v, t, string(v.name)))
                Base.isdispatchelem(t) || (m_ = b.next; b.next = n; b.part = SECOND_OF_TWO; push!(us, at_bound(v, t, string(v.name, "_2"))); @assert b.next == m_)
                b.part = 0
            end
            any(isnothing, us) ? nothing : Union{us...}
        else
            at_bound(v, ub, string(v.name))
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
        q = va ? _check_elements!(b, p, label) : _check_arg!(b, p, label)
        q === nothing && return CheckSignature(m, nothing, b.vars, b.unhandled)
        # (a variable that counts is open in each argument apart)
        q isa Type && foreach(v -> Base.has_typevar(q, v) && (q = UnionAll(v, q)), countvars)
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

# the package a module is in: its outermost module below `Main`
function _package_root(mod::Module)
    while true
        p = parentmodule(mod)
        (p === mod || p === Main) && return mod
        mod = p
    end
end

_walk_interp(world::UInt) = CC.DefinitionCheckInterpreter(world, _no_hook, nothing)
_no_hook(interp, @nospecialize(f), argtypes, sv) = nothing
