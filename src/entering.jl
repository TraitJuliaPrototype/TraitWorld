# A library's entry that takes a value as dynamic (`default_dynamic`), and the check of a function where it enters at
# `Callable{A, S}` (traits §7, §9; lowering §5, §9).
#
# A value is compiled for its own type unless someone writes that it is dynamic. A library says so at its entry, by one
# call: `m = default_dynamic(Model, m)`. A caller's `compiled_for(m)` has the last word, and a box stays the box it is.
# Nothing is made where a method is defined: the methods of a function are the ones that were written.

# A box made by `new`, with no constructor: its field test holds by the argument's type, decided where the code is
# compiled (compiler §4.8). In code compiled by facts a constructor's call at a value known by a trait is a run-time site.
@eval @inline _new_box(::Type{D}, @nospecialize(x)) where {D<:Dynamic} = $(Expr(:new, :D, :x))

# whether a method's code carries the mark `name`
function _has_meta(src::Core.CodeInfo, name::Symbol)
    for st in src.code
        Meta.isexpr(st, :meta) && length(st.args) == 1 && st.args[1] === name && return true
    end
    return false
end

"""
    default_dynamic(X, m)

`m` as a library's entry takes it where its inner code is compiled once for the trait `X`: a plain member becomes the box
`Dynamic{X}(m)`; a value its caller wrapped by `compiled_for` and a box come back as they are. So the caller decides, and
the library states what holds where the caller says nothing. The choice is by the argument's type, by dispatch: it costs
nothing where the type is known.

    solve(m::Model, x) = _solve(default_dynamic(Model, m), x)

- A trait with parameters: `f(c::Column{T}) where {T} = _f(default_dynamic(Column{T}, c))`.
- A value known by two traits: `default_dynamic(All{X, Y}, m)`.
- Several arguments, and keywords: one call for each.
- At `Callable{A, S}` a function without a method at `A` is refused, as `Dynamic{Callable{A, S}}(f)` refuses it.

`Dynamic{X}(m)` boxes every value, a wrapper too: it is for storage of one type (`Vector{Dynamic{X}}`).
"""
function default_dynamic end
@inline default_dynamic(::Type{X}, d::Dynamic{<:X}) where {X} = d
@inline function default_dynamic(::Type{X}, w::Compiled{<:X}) where {X}
    _callable_box_check(X, w)
    return w
end
@inline function default_dynamic(::Type{X}, m) where {X}
    X isa DataType || return Dynamic{X}(m)               # (raises: the box needs the trait's parameters)
    m isa Union{Dynamic, Compiled} && return Dynamic{X}(m)      # a kept form of another trait: the constructor decides
    _callable_box_check(X, m)
    return _new_box(Dynamic{X}, m)
end
@owner_only default_dynamic

# --- a function entering at `Callable{A, S}` (traits §9) ---------------------------------------------------------------------

# A function given at an argument `f::Callable{A, S}` is taken as it is, and checked where it enters: it has a method at
# `A`, and its result there meets `S` (`_callable_entry_check`, callable.jl). Julia's dispatch cannot ask that, as every
# function is a member of every `Callable{A, S}`. So the check is the first statement of the method's body, put there by
# the definition hook, before the method enters its table. Where the function's type is known the check folds.
#
# - The signature is known at the entry: `A` and `S` are given, or bound by the other arguments
#   (`f::Callable{Tuple{T}, T}, v::Vector{T}`). One that is not is not checked (`f::Callable{Tuple{T}, S}` with `S` free).
# - An argument marked `@nospecialize` is not checked: its method is compiled without the function's type.
# - At `Callable{A, Nothing}` the function is called for its effect: one whose result is not `nothing` enters in a function
#   that drops it (`_for_effect`), where the argument's type is written as the trait. At an intersection with another trait
#   (`All{Model, Callable{A, Nothing}}`) the value enters as it is, as the function that drops is no `Model`. A method that names the function's own
#   type (`f::F where {F<:Callable{A, Nothing}}`) gets the function itself.
function _check_at_entry!(m::Method)
    (isdefined(m, :source) && !(isdefined(m, :generator) && m.generator !== nothing)) || return nothing
    vars = TypeVar[]
    sig = m.sig
    while sig isa UnionAll
        push!(vars, sig.var)
        sig = sig.body
    end
    ps = (sig::DataType).parameters
    n = length(ps)
    at = Int[]
    for i in 2:n
        p = ps[i]
        p isa Core.TypeofVararg && continue
        i - 2 < 32 && (m.nospecialize >> (i - 2)) & 1 != 0 && continue
        _signature_at_entry(_upper(p)) && push!(at, i)
    end
    isempty(at) && return nothing
    others = Any[i in at ? Any : ps[i] for i in 1:n]           # (a function's type binds no variable of its signature)
    osig = Tuple{others...}
    filter!(at) do i
        all(v -> CC.constrains_param(v, osig, true), _free_vars(_upper(ps[i])))
    end
    isempty(at) && return nothing
    pre = Any[]
    ssa(@nospecialize(x)) = (push!(pre, x); Core.SSAValue(length(pre)))
    function named(@nospecialize(T))                          # a type of the signature, at the method's static parameters
        vs = _free_vars(T)
        isempty(vs) && return QuoteNode(T)
        U = T
        for v in reverse(vs)
            U = UnionAll(v, U)
        end
        return ssa(Expr(:call, GlobalRef(Core, :apply_type), QuoteNode(U),
                        Any[ssa(Expr(:static_parameter, findfirst(w -> w === v, vars)::Int)) for v in vs]...))
    end
    slots = Any[Core.SlotNumber(i) for i in 2:n]
    args = if m.isva
        given = ssa(Expr(:call, GlobalRef(Core, :tuple), slots[1:end-1]...))
        ssa(Expr(:call, GlobalRef(Core, :_apply_iterate), GlobalRef(Base, :iterate), GlobalRef(Core, :tuple), given, slots[end]))
    else
        ssa(Expr(:call, GlobalRef(Core, :tuple), slots...))
    end
    src = copy(Base.uncompressed_ast(m))
    for i in at
        X = _upper(ps[i])
        ssa(Expr(:call, GlobalRef(TraitWorld, :_callable_entry_check), named(X), Core.SlotNumber(i), Core.SlotNumber(1), args))
        sigs = _signatures_of(X)
        ps[i] === X && _only_callables(X) && all(s -> s[2] === Nothing && s[1] isa DataType, sigs) || continue
        for s in sigs
            v = ssa(Expr(:call, GlobalRef(TraitWorld, :_for_effect), named(s[1]), Core.SlotNumber(i)))
            push!(pre, Expr(:(=), Core.SlotNumber(i), v))
        end
        src.slotflags = copy(src.slotflags)
        src.slotflags[i] = (src.slotflags[i] | 0x02) & ~0x10           # assigned, and no longer once
    end
    _prepend_statements!(src, pre)
    if Symbol("#unused#") in src.slotnames                     # (an argument written without a name is read here)
        src.slotnames = Symbol[s === Symbol("#unused#") ? Symbol("") : s for s in src.slotnames]
        m.slot_syms = ccall(:jl_compress_argnames, Any, (Any,), src.slotnames)
    end
    m.source = ccall(:jl_compress_ir, Any, (Any, Any), m, src)
    m.debuginfo = src.debuginfo
    # compiled for the function's type, as a method that calls its argument is: the check then folds
    for i in at
        i <= 9 && (m.called |= oftype(m.called, 1) << (i - 2))
    end
    return nothing
end
# whether an argument's type states a function's signature: a `Callable{A, S}`, or an intersection with one
function _signature_at_entry(@nospecialize(X))
    X isa DataType && istrait(X) || return false
    any(_is_callable, _components(X)) || return false
    return !isempty(_signatures_of(X))
end
# statements put before a method's own, whose values, labels and lines move on by their number
function _prepend_statements!(src::Core.CodeInfo, pre::Vector{Any})
    k, n = length(pre), length(src.code)
    code = Any[c isa Expr ? copy(c) : c for c in src.code]
    move = zeros(Int, n)
    move[1] = k
    CC.renumber_ir_elements!(code, move, copy(move))
    src.code = Any[pre..., code...]
    src.ssavaluetypes isa Int ? (src.ssavaluetypes = k + n) : error("a method's lowered code has typed values")
    src.ssaflags = UInt32[zeros(UInt32, k)..., src.ssaflags...]
    di = src.debuginfo
    locs = ccall(:jl_uncompress_codelocs, Any, (Any, Int), di.codelocs, n)::Vector{Int32}      # three for a statement
    first = findfirst(i -> locs[3i - 2] > 0, 1:n)
    at = first === nothing ? Int32[0, 0, 0] : locs[3first-2:3first]
    locs = Int32[repeat(at, k)..., locs...]
    line = CC.getdebugidx(di, 0)[1]
    src.debuginfo = Core.DebugInfo(di.def, di.linetable, di.edges,
                                   ccall(:jl_compress_codelocs, Any, (Int32, Any, Int), line, locs, k + n)::String)
    return nothing
end

# --- the variables of a signature ------------------------------------------------------------------------------------------

_is_callable(@nospecialize(C)) = (u = Base.unwrap_unionall(C); u isa DataType && u.name === Base.unwrap_unionall(Core.Callable).name)
# Whether the arguments fix the variable `v`, so that what lies under it is under one type: it occurs in an invariant
# position, in a tuple or a vararg, or types two arguments (Julia's rule of the diagonal). Where it types one argument, or
# none, `S<:v` asks of `S` what `v`'s own bound does.
function _limits_below(v::TypeVar, atypes)
    n = 0
    vs = TypeVar[]
    for t in atypes
        if t === v
            n += 1
        elseif t isa TypeVar
            _collect_bounds!(vs, t)
        else
            _collect_vars_deep!(vs, t)
        end
    end
    n > 1 && return true
    for w in vs
        w === v && return true
    end
    return false
end
function _types_one(v::TypeVar, atypes)       # whether `v` is the type of one argument (by index: W-167)
    n = 0
    for j in 1:length(atypes)
        atypes[j] === v && (n += 1)
    end
    return n == 1
end
# the variables of `t`, with those their bounds name; a variable that is only another's upper bound (`X` of `S<:X`) is
# none of them, as `S` does not fix it, and the bounds of its own are read
function _collect_vars_deep!(vs, @nospecialize(t))
    for v in _free_vars(t)
        any(w -> w === v, vs) && continue
        push!(vs, v)
        _collect_bounds!(vs, v)
    end
    return vs
end
function _collect_bounds!(vs, v::TypeVar)
    while true
        _collect_vars_deep!(vs, v.lb)
        v.ub isa TypeVar || break
        v = v.ub
    end
    return _collect_vars_deep!(vs, v.ub)
end

# the free variables of `t`: those no `UnionAll` inside `t` binds
function _free_vars(@nospecialize(t))
    vs = TypeVar[]
    _collect_vars!(vs, t, TypeVar[])
    return vs
end
function _collect_vars!(vs, @nospecialize(t), bound::Vector{TypeVar})
    if t isa TypeVar
        any(v -> v === t, bound) || any(v -> v === t, vs) || push!(vs, t)
    elseif t isa UnionAll
        _collect_vars!(vs, t.var.lb, bound); _collect_vars!(vs, t.var.ub, bound)
        _collect_vars!(vs, t.body, push!(copy(bound), t.var))
    elseif t isa Union
        _collect_vars!(vs, t.a, bound); _collect_vars!(vs, t.b, bound)
    elseif t isa DataType
        for p in t.parameters
            _collect_vars!(vs, p, bound)
        end
    elseif t isa Core.TypeofVararg
        isdefined(t, :T) && _collect_vars!(vs, t.T, bound)
        isdefined(t, :N) && _collect_vars!(vs, t.N, bound)
    end
    return vs
end
