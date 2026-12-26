# The causes of a refusal (traits §14, §16). A closed build refuses each call it cannot resolve, and one value whose type is
# not known makes many: each call it reaches, and each call on a result of those. A report names the value: the first one in
# the program's own code that is not known although everything it is made from is. The calls refused because of it are
# counted under it, and stay in `report.sites`.
#
# Read from the code as written, typed as the check types it (its interpreter, the code not optimized): from the refused statement
# to the definition of its first unknown operand, through an argument to the call above (the build's callers), and through a
# call whose operands are all known into its callee's result.

"""
One cause of refused calls (traits §14): the value in the code whose type is not known, where it is written, why, and
the code that repairs it. `calls` indexes the calls refused because of it in the report's `sites`.
"""
struct RefusalCause
    kind::Symbol            # :undefined, :global, :result, :field, :element, :variable, :argument, :assertion, :caught, :members, :other
    file::Symbol
    line::Int
    what::String            # the value, as the code writes it
    why::String
    repair::Vector{String}
    calls::Vector{Int}
end

# where a value's type is lost: the frame and the statement (or the argument's number), and the frames above it
struct _Root
    kind::Symbol
    stack::Vector{Tuple{Core.MethodInstance,Int}}   # innermost first
    x::Any
    T::Any
end

mutable struct _Tracer
    const world::UInt
    const own::Module                       # the program's own code
    const interp::Any
    const frames::IdDict{Any,Any}           # instance => its typed code as written
    const codes::Any                        # () -> the check's code that the entry reaches
    results::Union{Nothing,IdDict{Any,Vector{Any}}}  # a function's type => the instances the check compiled of it, read from `codes` when first asked
    steps::Int
    strict::Bool                            # a union of a few types counts as not known too: it makes a type that is not concrete
end
_Tracer(world::UInt, own::Module, codes, interp) = _Tracer(world, own, interp, IdDict{Any,Any}(), codes, nothing, 0, false)
function _results(tr::_Tracer, @nospecialize(F))
    results = tr.results
    results === nothing || return get(results, F, ())
    results = IdDict{Any,Vector{Any}}()
    for ci in tr.codes()::Vector{Any}
        mi = CC.get_ci_mi(ci::Core.CodeInstance)
        m = mi.def
        (m isa Method && _own_code(m.module, tr.own)) || continue
        ps = (Base.unwrap_unionall(mi.specTypes)::DataType).parameters
        isempty(ps) || push!(get!(() -> Any[], results, ps[1]), mi)
    end
    tr.results = results
    return get(results, F, ())
end
_own_code(m::Module, own::Module) = Base.moduleroot(m) === Base.moduleroot(own)
_own_frame(tr::_Tracer, mi) = mi isa Core.MethodInstance && mi.def isa Method && _own_code((mi.def::Method).module, tr.own)

function _frame(tr::_Tracer, mi)
    mi isa Core.MethodInstance || return nothing
    return get!(tr.frames, mi) do
        sv = try Base.invoke_in_typeinf_world(CC.typeinf_frame, tr.interp, mi, false) catch; nothing end
        sv === nothing || !(sv.src isa Core.CodeInfo) || !(sv.src.ssavaluetypes isa Vector{Any}) ? nothing : sv
    end
end

# whether a closed build cannot know the values of a type: abstract, and no set, whose members it knows
function _unknown(@nospecialize(T))
    T = CC.widenconst(T)
    T isa Core.TypeofVararg && return true
    ft_abstract(T) || return false
    T isa DataType && CC.closed_set_type(T) && return false
    T isa Union && return any(_unknown, Base.uniontypes(T))
    return true
end

_lost(tr::_Tracer, @nospecialize(T)) = _unknown(T) || (tr.strict && (S = CC.widenconst(T); !isconcretetype(S) && S !== Union{} && !CC.isType(S) && !_only_a_set(S)))
# whether a type is a set the build knows the members of, a trait's or a trait's with parameters (`Column`)
_only_a_set(@nospecialize(T)) = (T = CC.widenconst(T); T isa Union{DataType,UnionAll} && !isconcretetype(T) && T !== Any && !(T <: Tuple) && !CC.isType(T) && !_unknown(T))

_operand_type(sv, @nospecialize(x)) =
    x isa Core.SSAValue ? sv.src.ssavaluetypes[x.id] :
    x isa Core.SlotNumber ? (x.id <= length(sv.slottypes) ? sv.slottypes[x.id] : Any) :
    x isa Core.Argument ? (x.n <= length(sv.slottypes) ? sv.slottypes[x.n] : Any) :
    x isa GlobalRef ? (isdefinedglobal(x.mod, x.name) ? (isconst(x.mod, x.name) ? Core.Typeof(getglobal(x.mod, x.name)) :
                       (Ty = Core.get_binding_type(x.mod, x.name); Ty)) : Any) :
    x isa QuoteNode ? Core.Typeof(x.value) :
    x isa Expr ? Any : Core.Typeof(x)
_operand_value(sv, @nospecialize(x)) =
    x isa GlobalRef ? (isdefinedglobal(x.mod, x.name) && isconst(x.mod, x.name) ? getglobal(x.mod, x.name) : nothing) :
    x isa QuoteNode ? x.value :
    x isa Union{Core.SSAValue,Core.SlotNumber,Core.Argument} ?
        (T = _operand_type(sv, x); T isa CC.Const ? T.val : (S = CC.widenconst(T); S isa DataType && isdefined(S, :instance) ? S.instance : nothing)) :
    x isa Expr ? nothing : x

_statement(sv, i::Int) = (st = sv.src.code[i]; Meta.isexpr(st, :(=)) ? st.args[2] : st)

# From an operand at statement `at` of the frame `stack[1]` to the place its type is lost; nothing where it cannot be read
function _walk_back(tr::_Tracer, stack::Vector{Tuple{Core.MethodInstance,Int}}, @nospecialize(x), at::Int)
    (tr.steps += 1) > 400 && return nothing
    mi = stack[1][1]
    sv = _frame(tr, mi)
    sv === nothing && return nothing
    if x isa Core.SlotNumber
        defs, fromstart = CC.slot_reaching_defs(sv, x, at)
        nargs = Int((mi.def::Method).nargs)
        for d in defs
            _lost(tr, sv.src.ssavaluetypes[d]) || continue
            r = _statement(sv, d)
            return _walk_back(tr, stack, r isa Expr ? Core.SSAValue(d) : r, d)
        end
        fromstart && x.id <= nargs && return _walk_argument(tr, stack, x.id)
        isempty(defs) && return nothing
        # each assignment is known, and their join is not
        return _Root(:variable, [(mi, last(defs)); stack[2:end]], x, Union{(CC.widenconst(sv.src.ssavaluetypes[d]) for d in defs)...})
    elseif x isa Core.Argument
        return _walk_argument(tr, stack, x.n)
    elseif x isa GlobalRef
        return _Root(isdefinedglobal(x.mod, x.name) ? :global : :undefined, [(mi, at); stack[2:end]], x, _operand_type(sv, x))
    end
    x isa Core.SSAValue || return nothing
    id = x.id
    here = [(mi, id); stack[2:end]]
    T = sv.src.ssavaluetypes[id]
    st = _statement(sv, id)
    st isa Expr || return _walk_back(tr, stack, st, id)
    if st.head === :the_exception
        return _Root(:caught, here, x, T)
    elseif st.head === :call
        return _walk_call(tr, here, sv, st, id, T)
    elseif st.head === :new || st.head === :splatnew
        for a in st.args[2:end]
            _lost(tr, _operand_type(sv, a)) && return _walk_back(tr, stack, a, id)
        end
    end
    return _Root(:result, here, x, T)
end

function _walk_call(tr::_Tracer, here, sv, st::Expr, id::Int, @nospecialize(T))
    f = _operand_value(sv, st.args[1])
    f === nothing && _lost(tr, _operand_type(sv, st.args[1])) && return _walk_back(tr, here, st.args[1], id)
    # a module's name, written through the module (`Main.x`)
    if f === Base.getproperty && length(st.args) >= 3
        m, n = _operand_value(sv, st.args[2]), _operand_value(sv, st.args[3])
        m isa Module && n isa Symbol && return _walk_back(tr, here, GlobalRef(m, n), id)
    end
    # a value is not known because of what it is made from: the first operand that is not
    for a in st.args[2:end]
        _lost(tr, _operand_type(sv, a)) || continue
        return _walk_back(tr, here, a, id)
    end
    x = Core.SSAValue(id)
    if f === Core.tuple || (f isa Type && f <: NamedTuple)
        # a tuple of values each known as a union: its type is no concrete type
        for a in st.args[2:end]
            isconcretetype(CC.widenconst(_operand_type(sv, a))) && continue
            tr.strict = true
            return _walk_back(tr, here, a, id)
        end
    end
    if (f === getfield || f === Base.getproperty) && length(st.args) >= 3
        _operand_value(sv, st.args[3]) isa Symbol && return _Root(:field, here, x, T)
    elseif f === Core.typeassert
        return _Root(:assertion, here, x, T)
    end
    if length(st.args) >= 2 && _takes_a_part(f)
        # an element of a container that may hold any: where the container is made
        a = st.args[2]
        C = CC.widenconst(_operand_type(sv, a))
        if C <: Union{AbstractArray,AbstractDict,Ref} && isconcretetype(C) && ft_abstract(eltype(C))
            return _Root(:element, here, x, eltype(C))
        end
    end
    # every operand is known: the callee's result. Where the place its type is lost is the program's own code, that is it
    inner = _walk_result(tr, here, sv, st)
    inner !== nothing && _own_frame(tr, inner.stack[1][1]) && return inner
    # an operand known only by a set: the call's result is each member's
    for a in st.args[2:end]
        _only_a_set(_operand_type(sv, a)) || continue
        r = _walk_set(tr, here, a, id)
        r === nothing || return r
    end
    return _Root(:result, here, x, T)
end
# from an operand known only by a set to the statement that makes it
function _walk_set(tr::_Tracer, stack, @nospecialize(x), at::Int)
    mi = stack[1][1]
    sv = _frame(tr, mi)
    for _ in 1:20
        if x isa Core.SlotNumber
            defs, fromstart = CC.slot_reaching_defs(sv, x, at)
            if isempty(defs) || fromstart
                (length(stack) > 1 && x.id <= Int((mi.def::Method).nargs)) || return nothing
                (up, pc) = stack[2]
                usv = _frame(tr, up)
                (usv === nothing || !(1 <= pc <= length(usv.src.code))) && return nothing
                st = _statement(usv, pc)
                (Meta.isexpr(st, :call) && x.id <= length(st.args) && !(mi.def::Method).isva &&
                 _only_a_set(_operand_type(usv, st.args[x.id]))) || return nothing
                return _walk_set(tr, stack[2:end], st.args[x.id], pc)
            end
            at = defs[1]; r = _statement(sv, at)
            x = r isa Expr ? Core.SSAValue(at) : r
        elseif x isa Core.SSAValue && !(_statement(sv, x.id) isa Expr)
            at = x.id; x = _statement(sv, at)
        else
            break
        end
    end
    x isa Core.SSAValue || return nothing
    T = CC.widenconst(_operand_type(sv, x))
    (T <: IO || T <: Function) && return nothing
    # (a box's value, taken out by the method the library makes for the box: no text of the user's)
    st = _statement(sv, x.id)
    Meta.isexpr(st, :call) && any(a -> CC.widenconst(_operand_type(sv, a)) <: Dynamic, st.args[2:end]) && return nothing
    return _Root(:set, [(mi, x.id); stack[2:end]], x, T)
end

# the operand an argument of the frame `stack[1]` is given by the call above it
function _walk_argument(tr::_Tracer, stack, n::Int)
    mi = stack[1][1]
    atarg = _Root(:argument, stack, Core.Argument(n), _argument_type(mi, n))
    length(stack) == 1 && return atarg
    (up, pc) = stack[2]
    sv = _frame(tr, up)
    (sv === nothing || !(1 <= pc <= length(sv.src.code))) && return nothing
    st = _statement(sv, pc)
    Meta.isexpr(st, :call) || return nothing
    above = stack[2:end]
    m = mi.def::Method
    f = _operand_value(sv, st.args[1])
    if f === Core._apply_iterate || (m.isva && n == Int(m.nargs))
        for a in st.args[(f === Core._apply_iterate ? 4 : min(n, length(st.args))):end]
            _lost(tr, _operand_type(sv, a)) && return _walk_back(tr, above, a, pc)
        end
        return nothing
    end
    # (the call above is of this function: not one that calls its argument)
    ft = CC.widenconst(_operand_type(sv, st.args[1]))
    (n <= length(st.args) && ft === _argument_type(mi, 1)) || return nothing
    a = st.args[n]
    _lost(tr, _operand_type(sv, a)) || return atarg         # known at the call: the callee is compiled for a wider type
    return _walk_back(tr, above, a, pc)
end

# into the callee of a call whose operands are all known: a function of the program's own it is given (`map(f, xs)`), else
# the callee's own result
function _walk_result(tr::_Tracer, here, sv, st::Expr)
    ts = Any[CC.widenconst(_operand_type(sv, a)) for a in st.args]
    for t in ts[2:end], F in _held_functions(t)
        for mi in _results(tr, F)
            r = _walk_returns(tr, mi, here)
            r === nothing || return r
        end
    end
    ms = Base._methods_by_ftype(Tuple{ts...}, 1, tr.world)
    (ms isa Vector && length(ms) == 1) || return nothing
    return _walk_returns(tr, CC.specialize_method(ms[1]::Core.MethodMatch), here)
end
function _held_functions(@nospecialize(t), out::Vector{Any} = Any[], depth::Int = 0)
    t = Base.unwrap_unionall(t)
    (t isa DataType && depth < 4) || return out
    t <: Function && (push!(out, t); return out)
    foreach(p -> _held_functions(p, out, depth + 1), t.parameters)
    return out
end
function _walk_returns(tr::_Tracer, mi, here)
    any(s -> s[1] === mi, here) && return nothing            # a recursion
    length(here) > 24 && return nothing
    sv = _frame(tr, mi)
    sv === nothing && return nothing
    for (pc, st) in enumerate(sv.src.code)
        (st isa Core.ReturnNode && isdefined(st, :val)) || continue
        _lost(tr, _operand_type(sv, st.val)) || continue
        r = _walk_back(tr, [(mi, pc); here], st.val, pc)
        r === nothing || return r
    end
    return nothing
end

# the place a refused call's cause is: `places` are the statement and the calls above it, innermost first
function _find_root(tr::_Tracer, places)
    r = _first_root(tr, places)
    (r === nothing || _own_frame(tr, r.stack[1][1])) && return r
    # in a library's code: where the program's own call that reaches it gives a value that is not known, that value
    k = findfirst(s -> _own_frame(tr, s[1]), r.stack)
    k === nothing && return r
    (mi, pc) = r.stack[k]
    sv = _frame(tr, mi)
    (sv === nothing || !(1 <= pc <= length(sv.src.code)) || !Meta.isexpr(_statement(sv, pc), :call)) && return r
    tr.steps = 0; tr.strict = false
    if _unknown(sv.src.ssavaluetypes[pc]) && _is_used(sv, pc)
        o = _walk_back(tr, r.stack[k:end], Core.SSAValue(pc), pc)
        o !== nothing && _own_frame(tr, o.stack[1][1]) && return o
    end
    return r
end
# whether a statement's value goes anywhere: the result of `println(x)` alone on its line does not
_is_used(sv, pc::Int) = Meta.isexpr(sv.src.code[pc], :(=)) || any(sv.src.code) do st
    st isa Core.ReturnNode && return isdefined(st, :val) && st.val === Core.SSAValue(pc)
    st = Meta.isexpr(st, :(=)) ? st.args[2] : st
    return st isa Expr ? Core.SSAValue(pc) in st.args : st === Core.SSAValue(pc)
end
function _first_root(tr::_Tracer, places)
    tr.steps = 0; tr.strict = false
    stack = Tuple{Core.MethodInstance,Int}[p for p in places if p[1] isa Core.MethodInstance]
    for i in eachindex(stack)
        (mi, pc) = stack[i]
        sv = _frame(tr, mi)
        (sv === nothing || !(1 <= pc <= length(sv.src.code))) && continue
        st = _statement(sv, pc)
        Meta.isexpr(st, :call) || continue
        for a in st.args
            _unknown(_operand_type(sv, a)) || continue
            r = _walk_back(tr, stack[i:end], a, pc)
            r === nothing || return r
            break
        end
        # the call is refused though its operands are known: a value of a set whose members the build does not branch over
        if i == 1
            k = findfirst(a -> (T = CC.widenconst(_operand_type(sv, a)); T isa DataType && !isconcretetype(T) && CC.closed_set_type(T)), st.args)
            k === nothing || return _Root(:members, stack, st.args[k], CC.widenconst(_operand_type(sv, st.args[k])))
        end
    end
    # no operand is unknown, and one is known by its trait alone: what makes it
    if !isempty(stack) && (sv = _frame(tr, stack[1][1])) !== nothing && 1 <= stack[1][2] <= length(sv.src.code)
        st = _statement(sv, stack[1][2])
        for a in (Meta.isexpr(st, (:call, :new)) ? st.args[2:end] : ())
            _only_a_set(_operand_type(sv, a)) || continue
            r = _walk_set(tr, stack, a, stack[1][2])
            r === nothing || return r
        end
    end
    return nothing
end

# ---- the text ----

# the types a value had in this session, read from the instances compiled for the calls it is given to. The program's own
# functions are compiled for its values only, so such a call answers alone. A library's function has instances of other origin:
# the types that every such call of the value was compiled for, wherever the function writes the value
function _seen_types(tr::_Tracer, r::_Root)
    out = Any[]
    r.x isa Core.SSAValue || return out
    (mi, id) = r.stack[1]
    sv = _frame(tr, mi)
    sv === nothing && return out
    T = CC.widenconst(r.T)
    code = sv.src.code
    what = _value_text(sv, r.x, id)
    names = Any[Core.SSAValue(id)]
    occursin("…", what) || for i in eachindex(code)
        st = _statement(sv, i)
        i != id && Meta.isexpr(st, :call) && CC.widenconst(sv.src.ssavaluetypes[i]) === T && _value_text(sv, Core.SSAValue(i), i) == what && push!(names, Core.SSAValue(i))
    end
    # (the variable it is assigned to, where that is assigned once, and the reads of it)
    for (i, st) in enumerate(code)
        if Meta.isexpr(st, :(=)) && (Core.SSAValue(i) in names || st.args[2] in names)
            count(x -> Meta.isexpr(x, :(=)) && x.args[1] === st.args[1], code) == 1 && push!(names, st.args[1])
        elseif st isa Union{Core.SlotNumber,Core.SSAValue} && st in names
            push!(names, Core.SSAValue(i))
        end
    end
    weak = nothing
    for i in eachindex(code)
        st = _statement(sv, i)
        Meta.isexpr(st, :call) || continue
        k = findfirst(a -> any(n -> n == a, names), st.args)
        (k === nothing || k == 1) && continue
        ts = Any[CC.widenconst(_operand_type(sv, a)) for a in st.args]
        ts[k] = T
        for q in eachindex(ts)                  # (a variable's own type is not kept in the frame)
            ts[q] === Union{} && st.args[q] isa Core.SlotNumber && (ts[q] = Any)
        end
        any(t -> t === Union{}, ts) && continue
        own, found = _compiled_for(tr, Tuple{ts...}, k, T)
        isempty(found) && continue
        own && return found
        weak = weak === nothing ? found : filter(t -> any(q -> q === t, found), weak)
    end
    return weak === nothing || length(weak) > 3 ? out : weak
end
# (what a check inferred, its own or kept, ran for no value)
function _session_code(mi::Core.MethodInstance)
    ci = isdefined(mi, :cache) ? mi.cache : nothing
    while ci !== nothing
        ci.owner === nothing && return true
        ci = isdefined(ci, :next) ? ci.next : nothing
    end
    return false
end
# the types of operand `k` that the methods of a call were compiled for; whether every one of them is the program's own
function _compiled_for(tr::_Tracer, @nospecialize(sig), k::Int, @nospecialize(T))
    ms = Base._methods_by_ftype(sig, 8, tr.world)
    ms isa Vector || return false, Any[]
    here, before = Any[], Any[]             # compiled in this session, and in an image
    own = !isempty(ms)
    scanned = 0
    for m in ms
        method = (m::Core.MethodMatch).method
        own &= _own_code(method.module, tr.own)
        for s in Base.specializations(method)
            (scanned += 1) > 4000 && break
            ps = (Base.unwrap_unionall(s.specTypes)::DataType).parameters
            k <= length(ps) || continue
            p = ps[k]
            (p isa Type && isconcretetype(p) && p <: T && _session_code(s) && typeintersect(s.specTypes, sig) !== Union{}) || continue
            to = ccall(:jl_object_in_image, Cint, (Any,), s) == 0 ? here : before
            any(q -> q === p, to) || push!(to, p)
        end
    end
    return own, isempty(here) ? before : here
end

const _INFIX = (:+, :-, :*, :/, :^, :(==), :(!=), :<, :<=, :>, :>=, :(===), :&, :|, :÷, :%)
# a value as the code writes it, from the code as written; "…" for a part too deep or without a name
function _value_text(sv, @nospecialize(x), at::Int, depth::Int = 0)
    if x isa Core.SlotNumber || x isa Core.Argument
        n = x isa Core.Argument ? x.n : x.id
        name = String(sv.src.slotnames[n])
        isempty(name) || startswith(name, '#') || startswith(name, '@') || return name
        x isa Core.SlotNumber && depth < 6 || return "…"
        defs, fromstart = CC.slot_reaching_defs(sv, x, at)
        (length(defs) == 1 && !fromstart) || return "…"
        d = defs[1]
        r = _statement(sv, d)
        return _value_text(sv, r isa Expr ? Core.SSAValue(d) : r, d, depth + 1)
    elseif x isa GlobalRef
        return String(x.name)
    elseif x isa Core.SSAValue
        depth > 6 && return "…"
        st = _statement(sv, x.id)
        st isa Expr || return _value_text(sv, st, x.id, depth + 1)
        st.head === :the_exception && return "the caught error"
        if st.head === :new
            T = CC.widenconst(_operand_type(sv, st.args[1]))
            return "…"
        end
        st.head === :call || return "…"
        return _call_text(sv, st, x.id, depth)
    elseif x isa QuoteNode
        return x.value isa Symbol ? string(":", x.value) : _literal_text(x.value)
    elseif x isa Expr
        return "…"
    end
    return _literal_text(x)
end
# (written out: a test in a tuple of functions is compiled in the session)
_takes_a_part(@nospecialize(f)) = f === iterate || f === getindex || f === getfield || f === Base.indexed_iterate || f === first || f === last || f === only
_literal_text(@nospecialize(v)) = v isa Union{Number,AbstractString,Char,Nothing,Missing} ? (s = repr(v); length(s) > 40 ? "…" : s) :
    v isa Union{Type,Function,Module} ? sprint(show, v; context = :module => Main) : "…"
function _call_text(sv, st::Expr, at::Int, depth::Int)
    arg(a) = _value_text(sv, a, at, depth + 1)
    f = _operand_value(sv, st.args[1])
    as = st.args[2:end]
    kws = ""
    fx = st.args[1]
    if f === Core.kwcall && length(as) >= 2
        T = CC.widenconst(_operand_type(sv, as[1]))
        T = Base.unwrap_unionall(T)
        ns = T isa DataType && T <: NamedTuple && !isempty(T.parameters) && T.parameters[1] isa Tuple ? T.parameters[1] : ()
        kws = isempty(ns) ? "; …" : string("; ", join((string(n, " = …") for n in ns), ", "))
        fx = as[2]; f = _operand_value(sv, fx); as = as[3:end]
    end
    if f === getindex && length(as) >= 1
        return string(arg(as[1]), "[", join(map(arg, as[2:end]), ", "), "]")
    elseif (f === Base.getproperty || f === getfield) && length(as) >= 2 && _operand_value(sv, as[2]) isa Symbol
        # (a box's value is the box, as the user wrote it)
        _operand_value(sv, as[2]) === :object && CC.widenconst(_operand_type(sv, as[1])) <: Dynamic && return arg(as[1])
        return string(arg(as[1]), ".", _operand_value(sv, as[2]))
    elseif f === Base.setproperty! && length(as) == 3 && _operand_value(sv, as[2]) isa Symbol
        return string(arg(as[1]), ".", _operand_value(sv, as[2]), " = ", arg(as[3]))
    elseif f === Core.typeassert && length(as) == 2
        return string(arg(as[1]), "::", arg(as[2]))
    elseif f === Base.materialize && length(as) == 1 && as[1] isa Core.SSAValue
        return arg(as[1])
    elseif f === Base.broadcasted && length(as) >= 1
        g = arg(as[1])
        if Symbol(g) in _INFIX && length(as) == 3
            return string(arg(as[2]), " .", g, " ", arg(as[3]))
        end
        return string(g, ".(", join(map(arg, as[2:end]), ", "), ")")
    elseif f === Core.apply_type && length(as) >= 2
        return string(arg(as[1]), "{", join(map(arg, as[2:end]), ", "), "}")
    elseif f === Core.tuple
        return string("(", join(map(arg, as), ", "), length(as) == 1 ? ",)" : ")")
    elseif f === Base.vect
        return string("[", join(map(arg, as), ", "), "]")
    elseif f isa Function && nameof(f) in _INFIX && length(as) == 2
        return string(arg(as[1]), " ", nameof(f), " ", arg(as[2]))
    elseif f === Core._apply_iterate && length(as) >= 2
        return string(arg(as[2]), "(", join((string(arg(a), "...") for a in as[3:end]), ", "), ")")
    elseif f === collect && length(as) == 1 && CC.widenconst(_operand_type(sv, as[1])) <: Base.Generator
        return "[… for …]"
    end
    return string(arg(fx), "(", join(map(arg, as), ", "), kws, ")")
end

_type_text(@nospecialize(T)) = (s = _tstr(T); length(s) > 160 ? string(first(s, 157), "…") : s)
_kind_text(@nospecialize(T)) = (T = CC.widenconst(T); T === Any ? "`Any`" : (t = _type_text(T); string(T isa Union ? "one of " : first(t) in "AEIOU" ? "an " : "a ", "`", t, "`")))

# the places of a method's code as written, as the reports name them
function _place_of(mi::Core.MethodInstance, sv, pc::Int)
    m = mi.def::Method
    ns = try Base.IRShow.buildLineInfoNode(sv.src.debuginfo, nothing, pc) catch; Any[] end
    isempty(ns) && return (m.file, Int(m.line))
    return (Symbol(ns[end].file), Int(ns[end].line))
end

# the name nearest to one that is not defined
function _nearest_name(m::Module, n::Symbol)
    s = String(n)
    best, bestd = nothing, max(2, length(s) ÷ 3) + 1
    for c in names(m; all = true, imported = true)
        t = String(c)
        (startswith(t, '#') || c === n || abs(length(t) - length(s)) >= bestd || !isdefinedglobal(m, c)) && continue
        d = _edit_distance(s, t)
        d < bestd && ((best, bestd) = (c, d))
    end
    return best
end
function _edit_distance(a::String, b::String)
    A, B = collect(a), collect(b)
    row = collect(0:length(B))
    for i in eachindex(A)
        diag, row[1] = row[1], i
        for j in eachindex(B)
            v = min(row[j+1] + 1, row[j] + 1, diag + (A[i] == B[j] ? 0 : 1))
            diag, row[j+1] = row[j+1], v
        end
    end
    return row[end]
end

# a root as a cause: named at the program's own line, with why, and the repair a rule knows
function _cause(tr::_Tracer, r::_Root, calls::Vector{Int})
    k = findfirst(s -> _own_frame(tr, s[1]), r.stack)
    inside = k === nothing || k == 1        # the value is written in the program's own code
    k === nothing && (k = 1)
    (mi, pc) = r.stack[k]
    sv = _frame(tr, mi)
    file, line = sv === nothing ? _method_place(mi) : _place_of(mi, sv, pc)
    T = CC.widenconst(r.T)
    seen = r.kind in (:result, :field, :element, :caught, :set) ? _seen_types(tr, r) : Any[]
    if r.kind === :undefined
        g = r.x::GlobalRef
        near = _nearest_name(g.mod, g.name)
        return RefusalCause(:undefined, file, line, String(g.name), string("is not defined", g.mod === Main ? "" : " in `$(g.mod)`"),
                            near === nothing ? String[] : ["did you mean `$near`?"], calls)
    elseif r.kind === :global
        g = r.x::GlobalRef
        v = getglobal(g.mod, g.name)
        c = isconst(g.mod, g.name)
        return RefusalCause(:global, file, line, String(g.name), "is a global that is not constant: another type may be assigned to it",
                            c ? String[] : String["pass it as an argument, or write `const $(g.name) = …`, or `$(g.name)::$(_type_text(typeof(v))) = …` where it is assigned"], calls)
    end
    what = sv === nothing ? "" : inside ? _value_text(sv, r.x isa Core.Argument ? r.x : r.x, pc) : _value_text(sv, Core.SSAValue(pc), pc)
    if !inside
        # the value is a library's: the program's call that reaches it
        (lmi, lpc) = r.stack[1]
        lsv = _frame(tr, lmi)
        lf, ll = lsv === nothing ? _method_place(lmi) : _place_of(lmi, lsv, lpc)
        lw = lsv === nothing ? "a value" : string("`", _value_text(lsv, r.x, lpc), "`")
        why = string("reaches code whose types are not known: ", lw, " is ", _kind_text(T), " in `", (lmi.def::Method).name, "` (", _library_path((lmi.def::Method).module, lf), ":", ll, ")", _from_text(tr, r.stack))
        return RefusalCause(r.kind, file, line, what, why, _library_repair(tr, r, k), calls)
    end
    if r.kind === :argument
        n = (r.x::Core.Argument).n
        top = length(r.stack) == 1
        why = top ? string("is an argument the program is asked for at ", _kind_text(T)) :
                    string("is an argument compiled for ", _kind_text(T), ", though the call knows more")
        fix = top ? String["ask for a concrete type, or declare the argument's type"] : String["declare the argument's type: `$what::T`"]
        return RefusalCause(:argument, file, line, what, why, fix, calls)
    elseif r.kind === :variable
        return RefusalCause(:variable, file, line, what, string("is given values of different types: ", _kind_text(T)),
                            String["convert each to one type where it is assigned"], calls)
    elseif r.kind === :members
        n = (S = T; S isa DataType ? length(try members(S) catch; Any[] end) : 0)
        unlisted = CC.closed_saturated_reason(T)
        return RefusalCause(:members, file, line, what, string("is known by ", _kind_text(T), n > 0 ? ", which has $n members" : "",
                            unlisted === nothing ? ": the build branches over at most $(CC.MAX_CLOSED_SPLITS) members" : string(", whose members the build cannot list: ", unlisted...)),
                            String["hold it as a `Dynamic{$(_type_text(T))}`, or give it a concrete type"], calls)
    end
    field = _field_of(sv, r)
    why = r.kind === :set ? string("is ", _kind_text(T), ", known only by its trait") :
          r.kind === :field ? string("is ", _kind_text(T), ": ", field === nothing ? "the field" : string("field `", field[2], "` of `", field[1].name.name, "`"), " is declared so") :
          r.kind === :element ? string("is ", _kind_text(T), ": its container may hold any") :
          r.kind === :assertion ? string("is ", _kind_text(T), ": no concrete type") :
          r.kind === :caught ? string("is ", _kind_text(T)) :
          string("is ", _kind_text(T), T === Any ? ": its type is not known when compiled" : ", not a concrete type")
    fix = String[]
    # (a value whose text is not whole: the variable it is assigned to)
    if occursin("…", what)
        name = _assigned_name(sv, r.x)
        name === nothing || (what = string(name, " = ", what))
    end
    may = _missing_operand(sv, r)
    if may !== nothing
        why = string(why, "; `$may` may hold `missing`")
        push!(fix, "pass values that hold none: `collect(skipmissing($may))`, or `Float64.($may)` where the missing ones are left out already")
    end
    text = r.kind === :caught || startswith(what, "[… ") || what == "…" ? nothing : what
    if field !== nothing && _own_code(parentmodule(field[1]), tr.own)
        N = field[1].name.name
        push!(fix, T === Any || !(T isa DataType || T isa UnionAll) ? "declare the field with the type it holds, or with a parameter: `struct $N{T}; $(field[2])::T; end`" :
                   "declare the field with a concrete type, or with a parameter: `struct $N{T <: $(_type_text(T))}; $(field[2])::T; end`")
    end
    if _is_map(sv, r)
        push!(fix, "write a comprehension, whose element type is what the function returns: `[f(x) for x in xs]`")
    elseif may !== nothing
        # (no type to assert: the values are to change)
    elseif length(seen) == 1
        push!(fix, text === nothing ? "assert its type, in this session `$(_type_text(seen[1]))`" :
                                      "write `$text::$(_type_text(seen[1]))`, the type it had in this session")
    elseif !isempty(seen)
        push!(fix, string("assert its type", text === nothing ? "" : ", `$text::T`", "; in this session its calls were compiled for ", join(("`$(_type_text(s))`" for s in first(seen, 3)), ", ", " or ")))
    else
        push!(fix, text === nothing ? "assert the type it must have, `x::T`" : "write `$text::T`, with `T` the type it must have")
    end
    return RefusalCause(r.kind, file, line, what, why, fix, calls)
end
# the struct and the field a value is read from
function _field_of(sv, r::_Root)
    (r.kind === :field && r.x isa Core.SSAValue) || return nothing
    st = _statement(sv, r.x.id)
    Meta.isexpr(st, :call) && length(st.args) >= 3 || return nothing
    S, n = CC.widenconst(_operand_type(sv, st.args[2])), _operand_value(sv, st.args[3])
    return S isa DataType && n isa Symbol && !(S <: Tuple) ? (S, n) : nothing
end
function _assigned_name(sv, @nospecialize(x))
    x isa Core.SSAValue || return nothing
    for (i, st) in enumerate(sv.src.code)
        Meta.isexpr(st, :(=)) && (i == x.id || st.args[2] === x) && st.args[1] isa Core.SlotNumber || continue
        n = String(sv.src.slotnames[(st.args[1]::Core.SlotNumber).id])
        isempty(n) || startswith(n, '#') || startswith(n, '@') || return n
    end
    return nothing
end
# a library's file by its package: `TraitTables/src/TableCore.jl`
function _library_path(m::Module, f::Symbol)
    d = try pkgdir(m) catch; nothing end
    s = String(f)
    return d === nothing || !startswith(s, string(d, "/")) ? _short_path(f) : string(nameof(Base.moduleroot(m)), s[ncodeunits(d)+1:end])
end
_method_place(mi::Core.MethodInstance) = mi.def isa Method ? ((mi.def::Method).file, Int((mi.def::Method).line)) : (Symbol("?"), 0)

# the operand of a call that may hold `missing`, where the call's result is not known
function _missing_operand(sv, r::_Root)
    (r.kind in (:result, :variable) && r.x isa Core.SSAValue) || return nothing
    return _missing_in(sv, r.x, r.x.id, 0)
end
function _missing_in(sv, @nospecialize(x), at::Int, depth::Int)
    T = CC.widenconst(_operand_type(sv, x))
    T <: AbstractArray && isconcretetype(T) && Missing <: eltype(T) && eltype(T) !== Any && return _value_text(sv, x, at, 2)
    (x isa Core.SSAValue && depth < 4) || return nothing
    st = _statement(sv, x.id)
    st isa Expr || return _missing_in(sv, st, x.id, depth + 1)
    st.head === :call || return nothing
    for a in st.args[2:end]
        r = _missing_in(sv, a, x.id, depth + 1)
        r === nothing || return r
    end
    return nothing
end
function _is_map(sv, r::_Root)
    (r.kind === :result && r.x isa Core.SSAValue) || return false
    st = _statement(sv, r.x.id)
    return Meta.isexpr(st, :call) && _operand_value(sv, st.args[1]) === map
end
# a cause in a library's code: the program's operand that brings it there, where it holds values of any type
_library_repair(tr::_Tracer, r::_Root, k::Int) = String["the value is made inside the library, so no type written here reaches it: do this step from values whose types are known, or tell the library's owner"]

"""
The causes of a report's refused calls: `places[i]` are the places of the call `sites[i]`, the innermost first. Each call
is under one cause; a call whose cause cannot be read is a cause of its own.
"""
function _causes(sites::Vector{RuntimeSite}, places::Vector{Any}, world::UInt, own::Module, codes, interp)
    out = RefusalCause[]
    isempty(sites) && return out
    let tr = _Tracer(world, own, codes, interp)
        roots = Pair{Any,Tuple{Any,Vector{Int}}}[]
        for (i, s) in enumerate(sites)
            r = s.kind === :instance ? nothing : try _find_root(tr, places[i]) catch; nothing end
            key = r === nothing ? (s.kind === :instance ? (s.file, s.line, first(s.cause)) : something(_reached_key(tr, places[i]), (s.file, s.line, s.call))) :
                  _root_key(tr, r)
            j = findfirst(p -> p.first == key, roots)
            j === nothing ? push!(roots, key => (r, Int[i])) : push!(roots[j].second[2], i)
        end
        for (_, (r, calls)) in roots
            c = try r === nothing ? _reached_cause(tr, sites, places, calls) : _cause(tr, r, calls) catch; nothing end
            push!(out, c === nothing ? _plain_cause(sites, calls) : c)
        end
    end
    return sort!(out; by = c -> -length(c.calls))
end
# (a value written once is one cause, whatever its frame's instance: a generic function's line, at each type it runs at; and
# what one call of the program reaches in a library is one for each statement of the library's function it calls)
function _root_key(tr::_Tracer, r::_Root)
    r.kind in (:undefined, :global) && return r.x
    k = findfirst(s -> _own_frame(tr, s[1]), r.stack)
    k === 1 && return ((r.stack[1][1].def, r.stack[1][2]), r.x isa Core.SSAValue ? nothing : r.x)
    return something(_reached_key(tr, r.stack), (r.stack[1][1].def, r.stack[1][2]))
end
function _reached_key(tr::_Tracer, stack)
    k = findfirst(s -> _own_frame(tr, s[1]), stack)
    (k === nothing || k == 1) && return nothing
    j = k - 1
    while j > 1 && (Base.unwrap_unionall((stack[j][1].def::Method).sig)::DataType).parameters[1] === typeof(Core.kwcall)
        j -= 1
    end
    return ((stack[k][1].def, stack[k][2]), (stack[j][1].def, stack[j][2]))
end
# where a package's code, neither Julia's nor this library's, comes nearest to the place: ", from `report` (Lab/src/Lab.jl:120)"
function _from_text(tr::_Tracer, stack)
    for (n, (mi, pc)) in enumerate(stack)
        mi isa Core.MethodInstance && mi.def isa Method || continue
        _own_frame(tr, mi) && return ""
        m = Base.moduleroot((mi.def::Method).module)
        (m === Base || m === Core || m === Base.moduleroot(@__MODULE__) || Base.is_stdlib(Base.PkgId(m))) && continue
        n == 1 && return ""
        sv = _frame(tr, mi)
        f, l = sv === nothing ? _method_place(mi) : _place_of(mi, sv, pc)
        return string(", from `", (mi.def::Method).name, "` (", _library_path((mi.def::Method).module, f), ":", l, ")")
    end
    return ""
end
# a call refused for another reason than a value of unknown type, in a library's code: the program's call that reaches it
function _reached_cause(tr::_Tracer, sites, places, calls::Vector{Int})
    s = sites[calls[1]]
    s.kind === :instance && return nothing
    stack = Tuple{Core.MethodInstance,Int}[p for p in places[calls[1]] if p[1] isa Core.MethodInstance]
    k = findfirst(x -> _own_frame(tr, x[1]), stack)
    (k === nothing || k == 1) && return nothing
    (mi, pc) = stack[k]
    sv = _frame(tr, mi)
    sv === nothing && return nothing
    file, line = _place_of(mi, sv, pc)
    why = string("reaches a call that cannot be resolved, `", _short_call(s.call), "`", _from_text(tr, stack), isempty(s.cause) ? "" : string(": ", first(s.cause)))
    return RefusalCause(:other, file, line, _value_text(sv, Core.SSAValue(pc), pc), why, String[_KIND_HINT[s.kind]], calls)
end
function _plain_cause(sites, calls::Vector{Int})
    s = sites[calls[1]]
    call = replace(s.call, r"\s+" => " ")
    return RefusalCause(:other, s.file, s.line, length(call) > 160 ? string(first(call, 157), "…") : call,
                        string("cannot be resolved: ", isempty(s.cause) ? "its argument types are not known" : join(first(s.cause, 3), " ← ")),
                        String[_KIND_HINT[s.kind]], calls)
end
