# Callable{A, S} (traits §9; lowering §9; compiler §7.4): Julia's `Core.Callable`, a contract at the box. Every
# function is a member of every instance (Base declares `Function`'s entry); a callable type that is no `Function`
# joins by `@implement Callable T`. The library declares the kept forms' memberships, checks the signature where a
# function enters a method or is boxed, and defines `Dynamic{Callable{A, S}}`'s call, which asserts the arguments
# to `A` and the result to `S`.

"""
    Callable{A, S}

The trait of functions called with arguments of the tuple type `A` and returning an `S`. Every function is a
member of every `Callable{A, S}`; the signature is checked where the function is boxed or enters (a method at
`A`, else the `MethodError` a call at `A` would raise), the result asserted to `S` on every call of the box.
Neither `A` nor `S` selects a method. A callable type that is no `Function` joins by
`@implement Callable T`.
"""
const Callable = Core.Callable

# Dynamic{Z} for Z <: Callable{A, S} is a member of Callable{A, S}, forwarding to its object
let A = TypeVar(:A, Tuple), S = TypeVar(:S), Z = TypeVar(:Z, Core.Callable{A, S})
    pattern = UnionAll(A, UnionAll(S, UnionAll(Z, Dynamic{Z})))
    _declare!(pattern, Core.Callable{A, S}, @__MODULE__, :object, :field)
end
# and the wrapper's (W-151): Compiled{Z} where {A, S, Z <: Callable{A, S}}
let A = TypeVar(:A, Tuple), S = TypeVar(:S), Z = TypeVar(:Z, Core.Callable{A, S})
    pattern = UnionAll(A, UnionAll(S, UnionAll(Z, Compiled{Z})))
    _declare!(pattern, Core.Callable{A, S}, @__MODULE__, :object, :field)
end

# Dynamic{Callable{A, S}}'s call: the arguments at A, the result checked against S. At the box of one signature
# `A` and `S` are the box's own parameters, known where the call is compiled, and the result is checked in the
# method's body: in code compiled by facts a call of a helper with the result, whose type is not known, is a
# run-time site (E-442: Julia's dynamic call, against 166 ns a call).
#
# **A function given at `Callable{A, Nothing}` is called for its effect:** the signature says that its caller reads no
# result, so what the function returns is dropped, and the call's value is `nothing`: in a box's call, at a wrapper
# (`_for_effect`, below), and in the check of a package. At any other result type the result is held to it.
function (d::Dynamic{Core.Callable{A, S}})(args...) where {A, S}
    args isa A || throw(MethodError(getfield(d, :object), args))
    r = getfield(d, :object)(args...)
    S === Nothing && return nothing
    r isa S || throw(TypeError(:Callable, "", S, r))
    return r::S
end
# Boxed at several signatures (`Dynamic{All{Callable{A, S}, Callable{B, S}}}`, traits §7.7), the call takes the one
# its arguments match. The result is checked in the body, as at one signature: a helper called with the result, whose
# type is not known, is a run-time site in code compiled by facts.
function (d::Dynamic{Z})(args...) where {A, S, Z <: Core.Callable{A, S}}
    sigs = _signatures(Z)
    sigs === () || return _call_at_signatures(d, args, sigs)
    args isa A || throw(MethodError(getfield(d, :object), args))     # a trait below `Callable{A, S}`: its bound's
    r = getfield(d, :object)(args...)
    S === Nothing && return nothing
    r isa S || throw(TypeError(:Callable, "", S, r))
    return r::S
end
# the signatures taken one by one, each `A2` and `S2` a constant where the call is compiled: a loop over the tuple
# would give them as a union, and a closed build could resolve neither the test nor the result (compiler §7.6)
@inline _call_at_signatures(d::Dynamic, args::Tuple, ::Tuple{}) = throw(MethodError(getfield(d, :object), args))
@inline function _call_at_signatures(d::Dynamic, args::Tuple, sigs::Tuple)
    A2, S2 = sigs[1]
    args isa A2 || return _call_at_signatures(d, args, Base.tail(sigs))
    r = _call_object(getfield(d, :object), args)
    S2 === Nothing && _no_result(args, Base.tail(sigs)) && return nothing
    r isa S2 || throw(TypeError(:Callable, "", S2, r))
    return r::S2
end
# (dropped where every signature that takes the arguments states `Nothing`: a caller at another reads the result)
@inline _no_result(args::Tuple, ::Tuple{}) = true
@inline _no_result(args::Tuple, sigs::Tuple) = (sigs[1][2] === Nothing || !(args isa sigs[1][1])) && _no_result(args, Base.tail(sigs))
# The object of such a box called at its arguments one by one: Julia types a call of a value known by an intersection
# with another type in it (`All{Function, Callable{A, S}}`) by the signature where the arguments are written, and not
# where they are splatted (finding 662).
@inline function _call_object(@nospecialize(f), args::Tuple)
    n = length(args)
    n == 0 && return f()
    n == 1 && return f(args[1])
    n == 2 && return f(args[1], args[2])
    n == 3 && return f(args[1], args[2], args[3])
    n == 4 && return f(args[1], args[2], args[3], args[4])
    n == 5 && return f(args[1], args[2], args[3], args[4], args[5])
    n == 6 && return f(args[1], args[2], args[3], args[4], args[5], args[6])
    n == 7 && return f(args[1], args[2], args[3], args[4], args[5], args[6], args[7])
    n == 8 && return f(args[1], args[2], args[3], args[4], args[5], args[6], args[7], args[8])
    return f(args...)
end
# the signatures of an intersection of `Callable`s, as (A, S) pairs: a constant of the type, so a call of a
# `Dynamic{All{Callable…}}` at its second signature builds nothing (E-307)
# `_signatures_of` stands before the generated function that calls it: a generator runs in the world of its
# definition, so loaded from source it does not see a function defined after it.
function _signatures_of(@nospecialize(u))
    u isa DataType || return ()
    if u.name === Base.unwrap_unionall(Core.All).name
        return Tuple(Iterators.flatten(_signatures_of(c) for c in (u.parameters[1]::DataType).parameters))
    end
    u.name === Base.unwrap_unionall(Core.Callable).name && length(u.parameters) >= 2 && return ((u.parameters[1], u.parameters[2]),)
    return ()
end
# whether a trait is a `Callable`, or an intersection of nothing but these
_only_callables(@nospecialize(u)) = u isa DataType &&
    (u.name === Base.unwrap_unionall(Core.All).name ? all(_only_callables, (u.parameters[1]::DataType).parameters) : !isempty(_signatures_of(u)))
@generated _signatures(::Type{Z}) where {Z} = _signatures_of(Base.unwrap_unionall(Z))

# The signature check (traits §9): `f` has a method at each `Callable` signature of the trait `Z` (a `Callable`, or
# an intersection with such components). A fact where `f`'s type is known: `hasmethod` at a declared signature folds,
# with its edge to `f`'s dispatch there.
@inline _callable_met(::Type{Z}, @nospecialize(f)) where {Z} = _first_unmet(f, _signatures(Z)) === nothing
# the first signature `A` at which `f` has no method, or `nothing`: one by one, so that each test is at a constant `A`
@inline _first_unmet(@nospecialize(f), ::Tuple{}) = nothing
@inline _first_unmet(@nospecialize(f), sigs::Tuple) =
    hasmethod(f, sigs[1][1]) ? _first_unmet(f, Base.tail(sigs)) : sigs[1][1]
# where a library's entry takes a function as dynamic (`default_dynamic`): the MethodError of a call at `A`
@inline function _callable_box_check(::Type{Z}, @nospecialize(f)) where {Z}
    A = _first_unmet(f, _signatures(Z))
    A === nothing || throw(MethodError(f, A))
    return nothing
end
@inline _callable_box_check(::Type{Z}, w::Compiled) where {Z} = _callable_box_check(Z, getfield(w, :object))
# where a function enters a method at `Callable{A, S}` (entering.jl), alone or in a wrapper: it has a method at `A`, else
# the MethodError of the call that passes it, and (GT-24 (b), mine) a function whose result inferred at `A` is outside `S`
# is refused by the TypeError a call's result would raise. A box was checked where it was made.
@inline _callable_entry_check(::Type{Z}, d::Dynamic, @nospecialize(self), @nospecialize(args::Tuple)) where {Z} = nothing
@inline _callable_entry_check(::Type{Z}, w::Compiled, @nospecialize(self), @nospecialize(args::Tuple)) where {Z} =
    _callable_entry_check(Z, getfield(w, :object), self, args)
@inline function _callable_entry_check(::Type{Z}, @nospecialize(f), @nospecialize(self), @nospecialize(args::Tuple)) where {Z}
    _callable_met(Z, f) || throw(MethodError(self, args))
    return _results_met(f, _signatures(Z))
end
# (one signature after the other, not a loop: the compiler answers it where the function's type is known)
_results_met(@nospecialize(f), ::Tuple{}) = nothing
@inline function _results_met(@nospecialize(f), sigs::Tuple)
    A, S = sigs[1]
    S === Nothing || _result_met(f, A, S)
    return _results_met(f, Base.tail(sigs))
end
@inline function _result_met(@nospecialize(f), @nospecialize(A), @nospecialize(S))
    rt = Core.Compiler.return_type(Tuple{Core.Typeof(f), (A::DataType).parameters...})
    (rt === Union{} || typeintersect(rt, S) !== Union{}) || _result_outside(f, A, S, rt)
    return nothing
end
@noinline _result_outside(@nospecialize(f), @nospecialize(A), @nospecialize(S), @nospecialize(rt)) =
    throw(TypeError(:Callable, "the result of the function at $(A) infers as $(rt)", S, f))

# What a method at `Callable{A, Nothing}` is entered with: a call of a plain function or of a wrapper is the function's own,
# compiled for its type, so a function whose result at `A` is not known to be `nothing` enters in one that drops it. One
# whose result is `nothing` enters as it is, at its own type.
struct _ForEffect{F} <: Function
    object::F
end
@inline (e::_ForEffect)(args...) = (getfield(e, :object)(args...); nothing)
# (`A`: the arguments' tuple of one signature; an argument at several enters through each, entering.jl)
@inline _for_effect(::Type{A}, d::Dynamic) where {A <: Tuple} = d
@inline _for_effect(::Type{A}, w::Core.Compiled{F}) where {A <: Tuple, F} =
    Core.Compiler.return_type(Tuple{F, A.parameters...}) <: Nothing ? w : Core.Compiled(_ForEffect{F}(getfield(w, :object)))
@inline _for_effect(::Type{A}, f::F) where {A <: Tuple, F} =
    Core.Compiler.return_type(Tuple{F, A.parameters...}) <: Nothing ? f : _ForEffect{F}(f)

# `Dynamic{Callable{A, S}}(f)` written out: the signature checked, the MethodError of a call at `A` (traits §9)
function (::Type{D})(f::Function) where {Z <: Core.Callable, D <: Dynamic{Z}}
    D isa DataType || throw(ArgumentError("Dynamic{X} needs the trait's parameters"))
    _callable_box_check(Z, f)
    return _new_box(D, f)
end

# a box of an intersection of `Callable` with `ConvertsTo`, made from a function: refused as Base refuses every box of
# `ConvertsTo` where it is made (traits T-198), the joint method of the two constructors (rule 3)
function (::Type{D})(f::Function) where {Z <: All{Core.Callable, Base.ConvertsTo}, D <: Dynamic{Z}}
    throw(ArgumentError(LazyString("Dynamic{", Z, "}: `ConvertsTo{T}` has no kept forms, so no box holds a value ",
                                   "known by it (traits T-198); pass the value as it is")))
end

# A callable type that is no `Function` joins `Callable` (traits §9; lowering §9): one entry whose instance,
# `Callable` itself, leaves both inputs free, by the type's owner.
function _implement_callable!(mod::Module, @nospecialize(member))
    member isa Type && member <: Function &&
        throw(ArgumentError("$member is a Function: a member of every Callable already"))
    _check_membership_owner(mod, Core.Callable, member)
    _declare_checked!(member, Core.Callable, mod, nothing, :self)
    return nothing
end

# --- a `where` variable that only a `Callable`'s inputs name (traits §9) -------------------------------------------------

# Every function is a member of every `Callable{A, S}`, so a call binds no variable that only `A` or `S` names at an
# argument's top (its type, a union's arm, the bound of a variable there): `mymap(f::Callable{Tuple{T}, S}, v::Vector{T})`
# leaves `S` undefined, and the method raises `UndefVarError` where it uses `S` as a value (`Vector{S}(undef, n)`, a
# result `::Vector{S}`). Julia's `detect_unbound_args` does not report it: the argument's type names `S`. The method is
# reported where it is defined, and refused in `@enforce_fully_typed`. Another argument binds the variable
# (`::Type{S}`, a destination `Vector{S}`), or a box at a stated signature (`f::Dynamic{Callable{Tuple{T}, S}}`), whose
# parameter is invariant.

# whether a signature names `Callable` at any depth (a loop, no closure: it runs at every definition)
const _CALLABLE_NAME = (Base.unwrap_unionall(Core.Callable)::DataType).name
function _mentions_callable(@nospecialize(t), depth::Int = 0)
    depth > 12 && return false
    t isa UnionAll && return _mentions_callable(t.var.ub, depth + 1) || _mentions_callable(t.body, depth)   # (however many variables)
    t isa Union && return _mentions_callable(t.a, depth + 1) || _mentions_callable(t.b, depth + 1)
    t isa TypeVar && return _mentions_callable(_upper(t), depth + 1)
    t isa DataType || return false
    t.name === _CALLABLE_NAME && return true
    ps = t.parameters
    for i in 1:length(ps)
        _mentions_callable(ps[i], depth + 1) && return true
    end
    return false
end

# the method's variables that a call leaves unbound, each with its static parameter's number
function _callable_unbound(m::Method)
    vars = TypeVar[]
    s = m.sig
    while s isa UnionAll
        push!(vars, s.var)
        s = s.body
    end
    (isempty(vars) || !(s isa DataType)) && return Tuple{TypeVar,Int}[]
    bound = Base.IdSet{TypeVar}(); loose = Base.IdSet{TypeVar}()
    for p in s.parameters                # (the first too: a callable object's own type is an argument)
        _callable_occurs!(bound, loose, p, true, 0)
    end
    isempty(loose) && return Tuple{TypeVar,Int}[]
    return Tuple{TypeVar,Int}[(v, i) for (i, v) in enumerate(vars) if v in loose && !(v in bound)]
end
# `top`: at the argument's top, where a `Callable` instance is met by membership, not by its parameters
function _callable_occurs!(bound, loose, @nospecialize(t), top::Bool, depth::Int)
    depth > 12 && return
    if t isa TypeVar
        push!(bound, t)
        _callable_occurs!(bound, loose, t.ub, top, t.ub isa TypeVar ? depth : depth + 1)
    elseif t isa Union
        _callable_occurs!(bound, loose, t.a, top, depth + 1)
        _callable_occurs!(bound, loose, t.b, top, depth + 1)
    elseif t isa UnionAll
        _callable_occurs!(bound, loose, t.body, top, depth + 1)
    elseif t isa Core.TypeofVararg
        isdefined(t, :T) && _callable_occurs!(bound, loose, t.T, top, depth + 1)
    elseif t isa DataType
        if top && t.name === (Base.unwrap_unionall(Core.Callable)::DataType).name
            for p in t.parameters
                _callable_loose!(loose, p, depth + 1)
            end
        else
            cov = top && t <: Tuple
            for p in t.parameters
                _callable_occurs!(bound, loose, p, cov, depth + 1)
            end
        end
    end
    return
end
function _callable_loose!(loose, @nospecialize(t), depth::Int)
    depth > 12 && return
    if t isa TypeVar
        t in loose && return
        push!(loose, t)
        # what only its bounds name is left as unbound as it is (`Callable{A, Z}` with `Z<:R`)
        _callable_loose!(loose, t.lb, depth + 1); _callable_loose!(loose, t.ub, depth + 1)
    elseif t isa Union
        _callable_loose!(loose, t.a, depth + 1); _callable_loose!(loose, t.b, depth + 1)
    elseif t isa UnionAll
        _callable_loose!(loose, t.body, depth + 1)
    elseif t isa Core.TypeofVararg
        isdefined(t, :T) && _callable_loose!(loose, t.T, depth + 1)
    elseif t isa DataType
        for p in t.parameters
            _callable_loose!(loose, p, depth + 1)
        end
    end
    return
end
# whether the method's code uses its static parameter `i` as a value
function _uses_sparam(m::Method, i::Int)
    src = try Base.uncompressed_ast(m) catch; nothing end
    src isa Core.CodeInfo || return false
    for st in src.code
        _has_sparam(st, i, 0) && return true
    end
    return false
end
function _has_sparam(@nospecialize(x), i::Int, depth::Int)
    depth > 32 && return false
    x isa Expr || return false
    x.head === :static_parameter && return x.args[1] == i
    for a in x.args
        _has_sparam(a, i, depth + 1) && return true
    end
    return false
end

const _CALLABLE_UNBOUND_REPORTED = Base.IdSet{Method}()

# In the definition hook, before the method enters the table (traits §9): reported where the method's author sees it
# (a plain module: while its package precompiles, or at the prompt), warned in `@warn_not_fully_typed`, refused in
# `@enforce_fully_typed`
function _check_callable_unbound(m::Method)
    (isdefined(m, :generator) && m.generator !== nothing) && return nothing
    us = _callable_unbound(m)
    isempty(us) && return nothing
    used = [v for (v, i) in us if _uses_sparam(m, i)]
    isempty(used) && return nothing
    mode = _method_mode(m)
    mode == 0 && !_author_sees(m) && return nothing
    names = join(("`$(v.name)`" for v in used), ", ")
    msg = string(_written_method(m), " at ", m.file, ":", m.line, " (", m.module, ") uses ", names,
                 " as a value, and no argument binds ", length(used) == 1 ? "it" : "them",
                 ": every function is a member of every `Callable{A, S}`, so a call leaves ", names,
                 " undefined (`UndefVarError` where the method runs). Bind it by another argument (`::Type{",
                 used[1].name, "}`, a destination `Vector{", used[1].name, "}`), or take the box at a stated signature (`",
                 "Dynamic{Callable{…}}`), or compute the type from the values (traits §9)")
    mode == 2 && throw(TraitUseError(msg))
    m in _CALLABLE_UNBOUND_REPORTED && return nothing
    push!(_CALLABLE_UNBOUND_REPORTED, m)
    _runtime_site(() -> @warn msg maxlog = 1 _id = Symbol(msg))
    return nothing
end
