# Compiling ahead (traits §16; lowering §12). While a package that declares `@implement X S` is
# precompiled, the code `S` needs is compiled into that package's image: every method at `X` or a
# supertrait with one trait argument, fully bounded there, at `S`, where the other arguments are
# concrete (a `Dynamic` argument's instance is the one at the set); and the operations' methods at `S`,
# the targets of a call through the trait, with the pointer a split's table makes for `S` (compiler §7.3). Compiling ahead adds no method, so it invalidates nothing.
# `JULIA_TW_AHEAD=0` turns it off.

_ahead_on() = ccall(:jl_generating_output, Cint, ()) == 1 && get(ENV, "JULIA_TW_AHEAD", "1") != "0"

"The methods whose signatures name the set `X` (the runtime's set-to-methods index, compiler §5.1)."
function set_methods(@nospecialize(X))
    tn = (Base.unwrap_unionall(bare(X))::DataType).name
    ms = ccall(:jl_open_set_methods_of, Any, (Any,), tn)
    return ms isa Vector ? ms : Any[]
end

# whether a pair in `out` has the first element `T` (a loop: a closure capturing the type `T` would be compiled for each)
function _has_first(out, @nospecialize(T))
    for p in out
        p.first == T && return true
    end
    return false
end

"""
The compile requests for `S` as a member of the trait instance `inst` (traits §16): each a signature,
with the trait argument's bit where the request is for a method at the set (`0` for an operation's
method at `S`). `ahead_requests(inst, S)` lists them; while a package is precompiled `@implement`
compiles them.
"""
function ahead_requests(@nospecialize(inst), @nospecialize(S))
    out = Pair{Any,UInt32}[]
    (S isa DataType && isconcretetype(S)) || return out
    for (c, env) in _contracts_of(inst)
        Xs = bare(c.trait)
        for m in set_methods(Xs)
            m isa Method || continue
            r = _ahead_sig(m, Xs, S)
            r === nothing || any(p -> p.first == r.first, out) || push!(out, r)
        end
        # the targets of a call through the trait: the operations' methods at S (compiler §7.3)
        for op in c.operations
            tt = _call_types(c, op, env, S)
            tt === nothing && continue
            T = Tuple{Core.Typeof(op.f), (tt::Type{<:Tuple}).parameters...}
            Base.isdispatchtuple(T) && !_has_first(out, T) && push!(out, T => UInt32(0))
            # and the pointer a split's table makes for S at the operation's call (compiler §7.3)
            P = _split_target_sig(c, op, env, S, tt)
            P === nothing || _has_first(out, P) || push!(out, P => UInt32(0))
        end
    end
    return out
end

"""
The split target for `S` at an operation's call (compiler §7.3): the signature of `Base._split_pointer` that a split's
table asks at its first miss for `S`, where the call's first argument is the receiver and the others are concrete
(the table's signature: the function's type, the other arguments' types, the declared result where concrete, else
`Any`). Compiled into the image, the session's miss makes no code. `nothing` where no table applies.
"""
function _split_target_sig(c::Contract, op::OperationDecl, env, @nospecialize(S), @nospecialize(tt))
    (op.receiver == 1 && !op.vararg) || return nothing
    ps = (tt::Type{<:Tuple}).parameters
    length(ps) - 1 <= Base.Compiler.MAX_SPLIT_TABLE_ARGS || return nothing
    F = Core.Typeof(op.f)
    (isconcretetype(F) && !Base.Compiler.iskindtype(F)) || return nothing
    A = Any[ps[i] for i in 2:length(ps)]
    all(t -> t isa Type && isconcretetype(t) && !Base.Compiler.iskindtype(t), A) || return nothing
    d = try _eval_in(c, op.result, env, S) catch; nothing end
    R = d isa Type && isconcretetype(d) && !Base.Compiler.iskindtype(d) ? d : Any
    return Tuple{typeof(Base._split_pointer), Type{F}, Type{S}, Type{R}, Type{Tuple{A...}}}
end

# a method at the set Xs with one trait argument, fully bounded there, and concrete other arguments:
# its signature at S, or `nothing`
function _ahead_sig(m::Method, @nospecialize(Xs), @nospecialize(S))
    _is_trait_method(m) && return nothing                    # the contract's own method
    sig = Base.unwrap_unionall(m.sig)
    sig isa DataType || return nothing
    ps = sig.parameters
    tpos = Int[]
    for i in 2:length(ps)
        p = ps[i]
        Base.isvarargtype(p) && return nothing
        _trait_of(p) === nothing || push!(tpos, i)
    end
    length(tpos) == 1 || return nothing                     # several trait arguments: at the first call
    k = tpos[1]
    d = _upper(ps[k])
    bare(d) === Xs || return nothing
    S <: (Base.has_free_typevars(d) ? bare(d) : d) || return nothing
    for i in 1:length(ps)
        i == k && continue
        (ps[i] isa Type && isconcretetype(ps[i])) || return nothing
    end
    isempty(classify(m)) || return nothing                   # open: compiled at its first call
    return Tuple{ps[1:k-1]..., S, ps[k+1:end]...} => UInt32(1) << (k - 2)
end

"""
Compile ahead for a membership, while a package image is written (lowering §12): at a method at the
set, the instance a static call at `S` runs (compiler §6.2): compiled for `S`, or once at the set where
the argument is `@nospecialize` (a forwarder's).
"""
function _compile_ahead!(@nospecialize(inst), @nospecialize(S), mod::Module)
    _ahead_on() || return 0
    _module_mode(mod) == 0 && return _compile_ahead_now!(inst, S)
    push!(_AHEAD_AT, mod); push!(_AHEAD_PENDING, inst); push!(_AHEAD_PENDING, S)
    return 0
end
# a module in a fully typed mode: at its end, after its check, for the code it compiles to depends on the verdict
const _AHEAD_AT = Module[]                      # the modules, and for each a trait's instance and a member
const _AHEAD_PENDING = Any[]
function _ahead_at_end!(M::Module)
    for i in eachindex(_AHEAD_AT)
        _AHEAD_AT[i] === M && _compile_ahead_now!(_AHEAD_PENDING[2i-1], _AHEAD_PENDING[2i])
    end
    return nothing
end
function _compile_ahead_now!(@nospecialize(inst), @nospecialize(S))
    n = 0
    world = Base.get_world_counter()
    for (T, bit) in ahead_requests(inst, S)
        # the instance Julia's dispatch runs at `T`: compiled for `S`, or at the declared type where the
        # argument is `@nospecialize` (a forwarder's)
        n += precompile(T) ? 1 : 0
    end
    return n
end
