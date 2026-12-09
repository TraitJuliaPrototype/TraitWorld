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
        T = try
            Core.eval(StandIns, :(mutable struct $name <: $S end))
            Base.invokelatest(getglobal, StandIns, name)
        catch
            nothing
        end
        T === nothing || (_UNDER_OF[T] = (S, k); _set_standin(T))
        T
    end
end

"The number of the variable a stand-in stands for, or 0."
function standin_id(@nospecialize(T))
    T isa DataType || return 0
    (T.name === _OPAQUE_NAME || T.name === _BITS_NAME) && return T.parameters[1]::Int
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
    return all(p -> is_declared_type(p; depth = depth + 1), T.parameters)
end

# --- the check signature ---------------------------------------------------------------------------------------------

"""
    StandInVar

A variable of a method at its check signature: a `where` variable, an untyped argument, a trait's parameter the
signature leaves open, or the open parameter of a trait at a place (an existential, `kind` `:place`). `kind`:
`:trait` (bounded by a trait; read at its box), `:open` (at `Opaque{k}`), `:under` (bounded by an abstract type that is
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
end
_SigBuild(overrides = Dict{Int,Any}()) = _SigBuild(StandInVar[], 0, overrides, String[])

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
            Xc === nothing ? nothing : (vv.standin = Core.Dynamic{Xc})
        elseif ub === Any
            _newvar!(b, "$(v.name) of $label", :open, Any).standin
        elseif ub isa Type && isabstracttype(ub) && !_has_free(ub)
            _newvar!(b, "$(v.name) of $label", :under, ub).standin
        elseif ub isa Type && Base.isdispatchelem(ub)
            ub
        else
            push!(b.unhandled, "parameter $(v.name) of $label bounded by $ub"); nothing
        end
        val === nothing && return nothing
        X = try X{val} catch; push!(b.unhandled, "parameter $(v.name) of $label"); return nothing end
    end
    return X
end

# an argument's type at the check: the box at a trait, a stand-in at an implicit variable, a type under an abstract type
function _check_arg!(b::_SigBuild, @nospecialize(p), label, depth::Int = 0)
    depth > 6 && return p
    p isa TypeVar && return p.ub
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
    p isa Union && return Union{Any[_check_arg!(b, t, label, depth + 1) for t in Base.uniontypes(p)]...}
    if p isa UnionAll
        # a family written bare (`Vector`, `AbstractVector`): its variables at stand-ins
        v = p.var
        ub = v.ub
        val = _istrait_type(ub) ? (Xc = _close_trait!(b, ub, label); Xc === nothing ? nothing : Core.Dynamic{Xc}) :
              ub === Any ? _newvar!(b, "$(v.name) of $label", :open, Any).standin :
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
            q isa Core.TypeofVararg && (q = isdefined(q, :T) ? q.T : Any)
            push!(ps, _check_arg!(b, q, label, depth + 1))
        end
        any(x -> x === nothing, ps) && return nothing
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
concrete types as written; a vararg as one value. `overrides` replaces the stand-in of the variable numbered `k` (a
narrowed variable).
"""
function check_signature(m::Method; overrides = Dict{Int,Any}())
    b = _SigBuild(overrides)
    sig = m.sig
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
    vals = Any[]
    for v in vars
        ub = v.ub
        for i in 1:length(vals)
            ub = ub isa Type || ub isa TypeVar ? _substv(ub, vars[i], vals[i]) : ub
        end
        val = if v in countvars
            _newvar!(b, v.name, :count, 1).standin
        elseif _istrait_type(ub)
            vv = _newvar!(b, v.name, :trait, ub)
            Xc = _close_trait!(b, ub, string(v.name))
            # the parameter of a kept form (`c::Dynamic{<:Column{T}}`) is the trait itself; elsewhere the box
            Xc === nothing ? nothing : (vv.standin = _in_kept_form(v, ps) ? Xc : Core.Dynamic{Xc})
        elseif ub === Any
            _newvar!(b, v.name, :open, Any).standin
        elseif ub isa Type && Base.isdispatchelem(ub)
            _newvar!(b, v.name, :concrete, ub).standin
        elseif ub isa Type && _has_contract(ub)
            _newvar!(b, v.name, :contract, ub).standin
        elseif ub isa Type && isabstracttype(ub) && !_has_free(ub)
            _newvar!(b, v.name, :under, ub).standin
        elseif ub isa Union && all(Base.isdispatchelem, Base.uniontypes(ub))
            _newvar!(b, v.name, :concrete, ub).standin
        elseif ub isa Type && !_has_free(ub)
            # a family as a bound (`T <: AbstractVector{S}`, `T <: Tuple`): an argument built from it
            vv = _newvar!(b, v.name, :under, ub)
            vv.standin = _check_arg!(b, ub, string(v.name))
        else
            push!(b.unhandled, "variable $(v.name) <: $ub"); nothing
        end
        val === nothing && return CheckSignature(m, nothing, b.vars, b.unhandled)
        push!(vals, val)
    end
    out = Any[]
    for (i, p) in enumerate(ps)
        for k in 1:length(vals)
            p = _substv(p, vars[k], vals[k])
        end
        if i == 1
            push!(out, p); continue
        end
        label = "arg $(i - 1)"
        if p isa Core.TypeofVararg
            p = isdefined(p, :T) ? p.T : Any
            label *= " (vararg)"
        end
        q = _check_arg!(b, p, label)
        q === nothing && return CheckSignature(m, nothing, b.vars, b.unhandled)
        push!(out, q)
    end
    S = try Tuple{out...} catch; push!(b.unhandled, "the tuple"); nothing end
    (S === nothing || Base.has_free_typevars(S)) && return CheckSignature(m, nothing, b.vars, b.unhandled)
    return CheckSignature(m, S, b.vars, b.unhandled)
end
function _in_kept_form(v::TypeVar, ps)
    for p in ps
        p isa DataType && p.name in _KEPT_NAMES && !isempty(p.parameters) && p.parameters[1] === v && return true
    end
    return false
end
function _countvars!(acc, @nospecialize(p), depth = 0)
    depth > 6 && return
    if p isa Core.TypeofVararg
        isdefined(p, :N) && p.N isa TypeVar && push!(acc, p.N)
        isdefined(p, :T) && _countvars!(acc, p.T, depth + 1)
    elseif p isa DataType
        for q in p.parameters; _countvars!(acc, q, depth + 1); end
    elseif p isa Union
        _countvars!(acc, p.a, depth + 1); _countvars!(acc, p.b, depth + 1)
    end
end

# --- a trait's open parameter at a place: an existential, opened at fresh stand-ins ---------------------------------

# The traits whose parameter a place leaves open (`Table.cols::Vector{Column}`), in the fields of the types of the
# check signature, at any depth, each type once
function _open_places(@nospecialize(sig))
    out = Any[]
    seen = Set{Any}()
    queue = Any[p for p in (sig::DataType).parameters[2:end]]
    while !isempty(queue) && length(seen) < 200
        T = popfirst!(queue)
        T isa Core.TypeofVararg && (T = isdefined(T, :T) ? T.T : Any)
        T isa Type || continue
        T in seen && continue
        push!(seen, T)
        if T isa UnionAll
            _istrait_type(T) && !any(x -> x === T, out) && push!(out, T)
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
        b = _SigBuild()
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

const _SINKS = IdDict{Any,Any}()
_sink(@nospecialize(P)) = get!(() -> Vector{P}(), _SINKS, P)
const _ENTRY_N = Ref(0)

# The entry the check reads where values are read from a place: it keeps each seed at its place, so that the check
# counts it as a member, then calls the method at its check signature
function _make_entry(@nospecialize(sig), seeds)
    isempty(seeds) && return sig
    _ENTRY_N[] += 1
    name = Symbol("entry_", _ENTRY_N[])
    ps = (sig::DataType).parameters
    F = ps[1]
    fx = F isa DataType && isdefined(F, :instance) ? F.instance :
         (F isa DataType && F <: Type && length(F.parameters) == 1) ? F.parameters[1] : nothing
    fx === nothing && return sig
    args = [Symbol("a", i) for i in 2:length(ps)]
    sargs = [Symbol("s", i) for i in 1:length(seeds)]
    body = Expr(:block)
    for (i, (P, M)) in enumerate(seeds)
        push!(body.args, :(push!($(_sink(P)), $(sargs[i]))))
    end
    push!(body.args, :(@noinline $(fx)($(args...))))
    sigex = vcat([:($(sargs[i])::$(seeds[i][2])) for i in 1:length(seeds)], [:($(args[i - 1])::$(ps[i])) for i in 2:length(ps)])
    try
        Core.eval(StandIns, :(@noinline function $name($(sigex...)); $body; end))
    catch
        return sig
    end
    f = Base.invokelatest(getglobal, StandIns, name)
    return Tuple{typeof(f), Any[s[2] for s in seeds]..., ps[2:end]...}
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
                      branch::String = "", nopen::Int = 2)
    cs = check_signature(m; overrides)
    vars = cs.vars
    verdicts = Dict{Int,Symbol}()
    for v in vars
        verdicts[v.k] = v.kind === :trait ? :bounded : v.kind in (:concrete, :count, :contract) ? :none : :parametric
    end
    faults = StandInFault[]; narrowed = String[]; rests = String[]; notes = String[]
    cs.sig === nothing && return MethodCheck(m, nothing, vars, verdicts, faults, narrowed, rests, notes, nothing, join(cs.unhandled, "; "))
    sig = cs.sig
    seeds, pvars = _place_seeds(sig, nopen)
    append!(vars, pvars)
    for v in pvars; verdicts[v.k] = :parametric; end
    esig = _make_entry(sig, seeds)
    result = Any
    try
        r = fully_typed_by_type(esig; package = true)
        result = r.result
        for s in r.sites
            txt = string(s.call, isempty(s.cause) ? "" : string(" (", s.cause[end], ")"))
            push!(faults, StandInFault(_named_standin(txt), :refusal, txt, branch))
        end
        for s in r.nomethods
            push!(faults, StandInFault(_named_standin(s.call), :nomethod, string(s.call, " has no method"), branch))
        end
        for (k, what) in _own_raises(esig, root, Set{Int}(v.k for v in pvars))
            push!(faults, StandInFault(k, :throws, what, branch))
        end
    catch err
        push!(notes, string("the check failed: ", first(sprint(showerror, err), 200)))
    finally
        _forget_check!(esig)
    end
    # the walk: type tests in the module's own code, and what code followed elsewhere rests on
    w = _walk_tests(sig, root)
    append!(rests, w.rests)
    for f in w.faults
        push!(faults, StandInFault(f[1], f[2], f[3], branch))
    end
    append!(notes, w.notes)
    # rule 7: each type test narrows the stand-in; its branch is checked at a fresh stand-in under the tested type
    known = Set{String}(f.what for f in faults)
    if depth < 2
        done = Set{Tuple{Int,Any}}()
        for (k, S, what) in w.tests
            (k, S) in done && continue
            push!(done, (k, S))
            v = findfirst(x -> x.k == k || standin_id(x.standin) == k, vars)
            v === nothing && (push!(narrowed, string(what, ": not followed (a variable of a place)")); continue)
            k = vars[v].k
            for val in _narrowed_standins(S, vars[v])
                if val === nothing
                    push!(narrowed, string(what, ": the branch is dead at the variable's bound"))
                    continue
                end
                if val isa String
                    push!(narrowed, string(what, ": not followed (", val, ")"))
                    continue
                end
                ov = copy(overrides); ov[k] = val
                c2 = check_method(m; root, depth = depth + 1, overrides = ov, branch = string(what, " → ", _tstr(val)), nopen)
                n = 0
                for f in c2.faults
                    # the faults the branch adds; one that names no variable, or the narrowed stand-in, is the variable's
                    f.what in known && continue
                    kk = (f.k == 0 || f.k == standin_id(val)) ? k : f.k
                    push!(faults, StandInFault(kk, f.kind, f.what, f.branch)); n += 1
                end
                for x in c2.rests_on; x in rests || push!(rests, x); end
                push!(narrowed, string(what, " → ", _tstr(val), ": ", n, " fault", n == 1 ? "" : "s"))
                append!(narrowed, c2.narrowed)
            end
        end
    end
    # a layout test met in code followed elsewhere: the variable is read at the immutable stand-in too
    if depth == 0
        for k in w.layout
            v = findfirst(x -> x.k == k, vars)
            (v === nothing || vars[v].kind !== :open) && continue
            ov = copy(overrides); ov[k] = OpaqueBits{k}
            c2 = check_method(m; root, depth = 2, overrides = ov, branch = string("at the immutable stand-in OpaqueBits{", k, "}"), nopen)
            n = 0
            for f in c2.faults
                (f.k == k && !(f.what in known)) || continue
                push!(faults, f); n += 1
            end
            push!(narrowed, string("a test of layout of ", vars[v].name, " → OpaqueBits{", k, "}: ", n, " fault", n == 1 ? "" : "s"))
        end
    end
    unique!(f -> (f.k, f.kind, f.what, f.branch), faults)
    for f in faults
        haskey(verdicts, f.k) && verdicts[f.k] === :parametric && (verdicts[f.k] = :fault)
    end
    return MethodCheck(m, sig, vars, verdicts, faults, unique!(narrowed), unique!(rests), unique!(notes), result, join(cs.unhandled, "; "))
end

# In the code the package's check compiled, the module's own calls at an open value that only raise: the generic code
# they reach raises for every type the variable may take (a cell of one column stored into another, `push!(::Vector{A},
# ::B)`, raises in `convert`). It needs a method the stand-ins have not: a "no method" in disguise. A raise written on
# purpose is none, nor a "no method" the verifier names.
function _own_raises(@nospecialize(esig), root::Module, places::Set{Int})
    out = Tuple{Int,String}[]
    world = Base.get_world_counter()
    base = _build_base()
    keep = get(_CHECKS_KEPT, (esig, base, true), nothing)
    keep === nothing && return out
    ms = Base._methods_by_ftype(esig, 1, world)
    (ms isa Vector && length(ms) == 1) || return out
    mi = CC.specialize_method(ms[1]::Core.MethodMatch)
    _, parents = _with_build_settings(() -> CC.closed_check(Any[mi], world, base; keep))
    cis = IdSet{Any}()
    for (k, v) in parents
        push!(cis, k); push!(cis, v[1])
    end
    if isdefined(mi, :cache)
        ci = mi.cache
        while true
            ci.owner === keep && push!(cis, ci)
            isdefined(ci, :next) || break
            ci = ci.next
        end
    end
    for ci in cis
        ci isa Core.CodeInstance || continue
        cmi = CC.get_ci_mi(ci)
        m = cmi.def
        m isa Method || continue
        own = _within_module(m.module, root) && m.module !== StandIns
        inf = ci.inferred
        src = inf isa Core.CodeInfo ? inf : inf isa String ? (try Base._uncompressed_ir(ci, inf) catch; nothing end) : nothing
        src isa Core.CodeInfo || continue
        sv = src.ssavaluetypes
        sv isa Vector || continue
        spt = CC.sptypes_from_meth_instance(cmi)
        for (i, st) in enumerate(src.code)
            sv[i] === Union{} || continue
            Meta.isexpr(st, :(=)) && (st = st.args[2])
            (Meta.isexpr(st, :call) || Meta.isexpr(st, :invoke)) || continue
            args = st.head === :invoke ? st.args[2:end] : st.args
            fT = try CC.argextype(args[1], src, spt) catch; continue end
            f = fT isa Core.Const ? fT.val : (fT isa DataType && isdefined(fT, :instance)) ? fT.instance : nothing
            if f === Core.throw_methoderror && length(args) >= 2
                # the rest of a split over a union of stand-ins: two values of an existential that meet (rule 7, a
                # trait's open parameter at a place), wherever the statement is (rule 15's stand-in clause)
                ts = Any[_ci_argtype(a, src, spt, cmi) for a in args[2:end]]
                bad = _mismatched_standins(ts, world, places)
                bad === nothing || push!(out, (minimum(standins_in(bad)), string(_callform(bad),
                    " has no method: two values of an open parameter meet, in ", m.name, " (", basename(string(m.file)), ":", m.line, ")")))
                continue
            end
            own || continue
            (f === nothing || f isa Core.Builtin || f in _RAISES) && continue
            f isa Function && startswith(string(nameof(f)), "throw") && continue
            ts = Any[_ci_argtype(a, src, spt, cmi) for a in args[2:end]]
            ks = Set{Int}()
            for t in ts; standins_in(t, ks); end
            isempty(ks) && continue
            tt = try Tuple{typeof(f), ts...} catch; continue end
            # reported where it raises: a callee of the module's own that only raises is reported in its own code
            cm = try Base._methods_by_ftype(tt, 1, world) catch; nothing end
            (cm isa Vector && length(cm) == 1 && _within_module((cm[1]::Core.MethodMatch).method.module, root)) && continue
            push!(out, (minimum(ks), string(_callform(tt), " only raises at the open value, in ", m.name, " (",
                                             basename(string(m.file)), ":", m.line, ")")))
        end
    end
    return unique!(out)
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
    ub = v.kind === :under ? v.bound : Any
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
    return string(I)
end

# --- the walk: type tests at the stand-ins ----------------------------------------------------------------------------

struct _WalkResult
    tests::Vector{Tuple{Int,Any,String}}     # (variable, the type its branch narrows it to, the test) in the module's code
    faults::Vector{Tuple{Int,Symbol,String}}
    rests::Vector{String}
    layout::Set{Int}                         # variables a test of layout reads in code followed elsewhere
    notes::Vector{String}
end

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
    G = _generalize(X)
    G === nothing && return true
    (G <: S) && return false
    typeintersect(G, S) === Union{} && return false
    return true
end

function _unopt(@nospecialize(T), world::UInt)
    ct = try Base.code_typed_by_type(T; optimize = false, world) catch; return nothing end
    (length(ct) == 1 && ct[1].first isa Core.CodeInfo) || return nothing
    return ct[1].first::Core.CodeInfo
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
function _walk_tests(@nospecialize(sig), root::Module; bound::Int = 200)
    world = Base.get_world_counter()
    res = _WalkResult(Tuple{Int,Any,String}[], Tuple{Int,Symbol,String}[], String[], Set{Int}(), String[])
    queue = Any[sig]
    seen = Set{Any}()
    first_m = true
    while !isempty(queue) && length(seen) < bound
        T = popfirst!(queue)
        T in seen && continue
        push!(seen, T)
        ms = Base._methods_by_ftype(T, 1, world)
        (ms isa Vector && length(ms) == 1) || continue
        m = (ms[1]::Core.MethodMatch).method
        own = _within_module(m.module, root) && m.module !== StandIns
        loc = string(m.name, " (", basename(string(m.file)), ":", m.line, ")")
        if isdefined(m, :generator) && mentions_standin(T)
            what = string("a generated function at an open value: ", m.module, ".", m.name, " at ", _tstr(T))
            own ? push!(res.faults, (minimum(standins_in(T)), :generated, what)) : push!(res.rests, what)
            continue
        end
        src = _unopt(T, world)
        src === nothing && continue
        mi = try CC.specialize_method(ms[1]::Core.MethodMatch) catch; continue end
        spt = CC.sptypes_from_meth_instance(mi)
        gsrc = nothing
        if own
            G = _generalize(T)
            gsrc = G === nothing ? nothing : _unopt(G, world)
            (gsrc !== nothing && length(gsrc.code) != length(src.code)) && (gsrc = nothing)
        end
        reach = _reachable(src, spt)
        for (i, st) in enumerate(src.code)
            reach[i] || continue
            if st isa Core.GotoIfNot && own
                _branch_test!(res, src, spt, gsrc, i, st.cond, loc, world)
                continue
            end
            Meta.isexpr(st, :(=)) && (st = st.args[2])
            Meta.isexpr(st, :call) || continue
            fT = try CC.argextype(st.args[1], src, spt) catch; continue end
            f = fT isa Core.Const ? fT.val : (fT isa DataType && isdefined(fT, :instance)) ? fT.instance : nothing
            f === nothing && continue
            ats = Any[try CC.argextype(a, src, spt) catch; Any end for a in st.args[2:end]]
            ks = Set{Int}()
            for a in ats; standins_in(a, ks); end
            isempty(ks) && !own && continue
            rt = src.ssavaluetypes isa Vector ? src.ssavaluetypes[i] : Any
            if f === typeassert && length(ats) == 2 && ats[2] isa Core.Const && ats[2].val isa Type && rt === Union{}
                k = standin_id(CC.widenconst(ats[1]))
                if k != 0
                    what = string("x::", ats[2].val, " in ", loc)
                    own ? push!(res.tests, (k, ats[2].val, what)) : push!(res.rests, "the assertion " * what)
                    own && first_m && push!(res.notes, string("the assertion ", what, " leaves the rest of the method to `",
                        ats[2].val, "`: its signature is wider than its body"))
                end
                continue
            end
            own && _outside_operation!(res, f, ats, loc)
            isempty(ks) && continue
            if f in _BY_METHODS
                what = string("a test by methods, ", f, ", at ", _tstr(CC.widenconst(ats[end])), " in ", loc)
                own ? push!(res.faults, (minimum(ks), :bymethods, what)) : push!(res.rests, what)
                continue
            end
            if !own
                if f in _LAYOUT_PREDICATES
                    push!(res.rests, string("a test of layout, ", f, " at ", _tstr(CC.widenconst(ats[1])), " in ", m.module, ".", loc))
                    union!(res.layout, ks)
                    continue
                end
                if f isa Core.Builtin && rt isa Core.Const && rt.val isa Bool && _builtin_test(f, ats) !== nothing
                    push!(res.rests, string("a type test, ", _builtin_test(f, ats)[3], ", in ", m.module, ".", loc))
                    continue
                end
            end
            f isa Core.Builtin && continue
            wts = Any[CC.widenconst(a) for a in ats]
            tt = try Tuple{typeof(f), wts...} catch; continue end
            Base.isdispatchtuple(tt) || continue
            got = try Base._methods_by_ftype(tt, 1, world) catch; nothing end
            # in the module's own code, a call at an open value that a method takes and that only raises: the generic
            # code it reaches raises for every type the variable may take (Base's `+(::T, ::T) where {T <: Number}`
            # raises `no_op_err` on purpose). It needs a method the stand-in has not: a "no method" in disguise
            if own && rt === Union{} && got isa Vector && !isempty(got) && !(f in _RAISES) &&
               !(length(got) == 1 && _within_module((got[1]::Core.MethodMatch).method.module, root))
                push!(res.faults, (minimum(ks), :throws, string(_callform(tt), " only raises at the open value, in ", loc)))
                continue
            end
            (got isa Vector && length(got) == 1) || continue
            callee = (got[1]::Core.MethodMatch).method
            # a fully typed dependency's code is covered by its own check
            !_within_module(callee.module, root) && _in_fully_typed_mode(callee) && continue
            push!(queue, tt)
        end
        first_m = false
    end
    length(seen) >= bound && push!(res.notes, "the walk stopped at its bound ($bound instances)")
    return res
end

# In the module's own code, an operation's call at a value known by a trait with an open parameter (a value read from a
# place typed `Vector{Column}`), at types that lie in none of the operation's declared signatures: `put3!(c::Col3{T},
# x::T)` called at `(::Col3, ::Any)`, the cell of one column passed to another. Each value read from the place is opened
# at a type of its own (rule 7's existential); the call relates two openings the code cannot know equal. A method at
# `Col3{T}` opens one value, and its check reads the call at one `T`.
function _outside_operation!(res::_WalkResult, @nospecialize(f), ats, loc)
    F = typeof(f)
    _is_operation_fn(F) || return
    wts = Any[CC.widenconst(a) for a in ats]
    sets = Any[w for w in wts if !isconcretetype(w) && ccall(:jl_has_open_set, Cint, (Any,), w) != 0]
    isempty(sets) && return
    any(w -> w isa UnionAll, sets) || return            # a trait's parameter left open: an existential
    tt = try Tuple{F, wts...} catch; return end
    es = Any[]
    for p in sets
        CC.operation_entries!(es, F, p, 0)
    end
    isempty(es) && return
    for e in es
        S = (e::Core.SimpleVector)[2]
        S isa Type || continue
        if Base.has_free_typevars(S)
            for p in sets
                S2 = try Base.rewrap_unionall(S, bare(p)) catch; S end
                Base.has_free_typevars(S2) || (S = S2; break)
            end
        end
        (try tt <: S catch; false end) && return
    end
    push!(res.faults, (0, :existential, string(_callform(tt), " lies in no declared signature of the operation `",
        nameof(f), "`: its values may come from two values of a trait with an open parameter, each of a type of its own; ",
        "a method at the trait with its parameter (`f(c::X{T}) where {T}`) opens one value, in ", loc)))
end

# a raise written on purpose
const _RAISES = Set{Any}([throw, error, rethrow, Base.throw_boundserror, Base.throw_checksize_error, Core.throw_methoderror])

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
        _depends(X, S) || return nothing
        k != 0 && return (k, S, string("isa(", _tstr(X), ", ", S, ")"))
        return (minimum(standins_in(X)), nothing, string("isa(", _tstr(X), ", ", S, ")"))
    elseif f === (<:) && ats[1] isa Core.Const && ats[2] isa Core.Const && ats[1].val isa Type
        A, B = ats[1].val, ats[2].val
        k = standin_id(A)
        _depends(A, B) || return nothing
        k != 0 && return (k, B, string(_tstr(A), " <: ", B))
        return (minimum(standins_in(A)), nothing, string(_tstr(A), " <: ", B))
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
function _branch_test!(res::_WalkResult, src, spt, gsrc, i::Int, @nospecialize(cond), loc, world)
    ct = try CC.argextype(cond, src, spt) catch; return end
    (ct isa Core.Const && ct.val isa Bool) || return
    if gsrc !== nothing
        gt = try CC.argextype(cond, gsrc, CC.EMPTY_SPTYPES) catch; nothing end
        # with the variable unknown the condition folds the same way: not decided by its type
        gt isa Core.Const && gt.val === ct.val && return
    end
    t = _test_of(src, spt, cond, 0)
    if t === nothing
        # not a type test, or not on a stand-in: a fault only where the condition depends on one
        ks = _slice_standins(src, spt, cond, 0)
        isempty(ks) && return
        gsrc === nothing && return              # not decided by comparing the readings: no claim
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
