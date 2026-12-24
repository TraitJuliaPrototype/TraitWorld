# A call that can only raise (traits §14): a call in the program's own code that raises at the types and constants it is given, and
# that can return at others its method takes. `t.dose` on a table whose schema has no `dose` is one: every run that reaches it
# ends there. A raise on purpose is none: `error("…")`, `throw(e)`, `exit()`, and a helper that raises at every type its method takes.
#
# That a call does not return is read from the check's record (compiler §3.4). That it raises, and what, is read from the code it
# reaches, typed at the call's constants: down the one call that does not return, to the `throw`. Where that code has a loop, a `try`
# or a call of the runtime that does not return, nothing is said: it may wait, or run for ever, which a right program may want.

"""
A call of the program that can only raise: its place, the call as written, what it raises, and the calls below it down to the `throw`.
"""
struct RaisingCall
    code::Any               # the MethodInstance whose code holds it
    file::Symbol
    line::Int
    call::String
    raises::String          # the exception, as it prints
    cause::Vector{String}   # the calls below, the last one raises
end

# an exception that is known when compiled: the value, else its type
struct _Raised
    value::Any
    type::Any
    path::Vector{Tuple{Any,Int}}    # the frames below the call and their statements, the outermost first
end

function _raising_calls(codes::Vector{Any}, own::Module, interp, world::UInt)
    out, found = RaisingCall[], Tuple{Any,Int}[]
    raised = _Raised[]
    for ci in codes
        mi = CC.get_ci_mi(ci::Core.CodeInstance)
        m = mi.def
        (m isa Method && _programs_own(m.module, own)) || continue
        r = CC.call_record(ci)
        r === nothing && continue
        for row in r.rows
            (row.flags & CC.CRF_RAISES != 0 && row.flags & CC.CRF_NESTED == 0 && row.argtypes isa Vector{Any}) || continue
            (mi, Int(row.pc)) in found && continue
            sv = Base.invoke_in_typeinf_world(CC.typeinf_frame, interp, mi, false)
            # (what the function itself catches, it means to raise)
            (sv === nothing || sv.handler_info !== nothing && CC.gethandler(sv.handler_info, Int(row.pc)) !== nothing) && continue
            x = _raises(interp, _operands(sv, Int(row.pc), row.argtypes), world, own, true, 0)
            x === nothing && continue
            push!(found, (mi, Int(row.pc))); push!(raised, x)
        end
    end
    # (each path at the call the user wrote nearest to the raise)
    for ((mi, pc), x) in zip(found, raised)
        any(p -> p in found, x.path) && continue
        sv = Base.invoke_in_typeinf_world(CC.typeinf_frame, interp, mi, false)
        sv === nothing && continue
        file, line = _place_of(mi, sv, pc)
        line == 0 && ((file, line) = (mi.def.file, Int(mi.def.line)))
        st = _statement(sv, pc)
        # (a check that the library put in the function is the function's, as the user wrote it)
        call = Meta.isexpr(st, :call) && !_inserted_check(x) ? _call_text(sv, st, pc, 0) : _callform(mi.specTypes)
        s = RaisingCall(mi, file, line, call, string(_raised_text(x), x.value === nothing ? _raised_at(interp, x) : ""), String[string("in ", _callform(p.specTypes)) for (p, _) in x.path])
        any(y -> y.file === s.file && y.line == s.line && y.call == s.call && y.raises == s.raises, out) || push!(out, s)
    end
    return sort!(out; by = s -> (String(s.file), s.line))
end

_inserted_check(x::_Raised) = !isempty(x.path) && (m = x.path[1][1].def::Method; m.module === @__MODULE__() && startswith(String(m.name), "_"))

# whether a module is the program's: its own, or one inside it (a package that `Main` loaded is none, nor is Base, whose parent is `Main`)
function _programs_own(m::Module, own::Module)
    while m !== own
        (m === Base || m === Core || Base.is_root_module(m)) && return false
        p = parentmodule(m)
        p === m && return false
        m = p
    end
    return true
end

# What a call raises that does not return, at the lattice types of its function and arguments; `nothing` where it is not shown to
# raise. `purpose`: the call is the program's, and one that raises at every type its method takes is a raise on purpose.
function _raises(interp, argtypes::Vector{Any}, world::UInt, own::Module, purpose::Bool, depth::Int)
    depth > 12 && return nothing
    f = CC.singleton_type(argtypes[1])
    if f isa Core.Builtin
        purpose && f === throw && return nothing
        return _builtin_raises(f, argtypes)
    end
    types = Any[CC.widenconst(a) for a in argtypes]
    any(T -> T === Union{}, types) && return nothing
    ms = Base._methods_by_ftype(Tuple{types...}, 2, world)
    (ms isa Vector && length(ms) == 1) || return nothing
    match = ms[1]::Core.MethodMatch
    match.fully_covers || return nothing
    m = match.method
    purpose && _never_returns(interp, m) && return nothing
    mi = CC.specialize_method(match)
    # (the program's own code is read, so that its calls below this one are known)
    read = _programs_own(m.module, own)
    x = read ? _raised_below(interp, mi, argtypes, world, own, depth) : nothing
    x === nothing || x.value === nothing || return x
    # code that the compiler may run is run: it raises what the call raises
    if all(a -> a isa CC.Const, argtypes)
        vs = Any[(a::CC.Const).val for a in argtypes]
        if CC.is_foldable(Base.infer_effects(vs[1], Tuple{types[2:end]...}))
            e = try Base.invokelatest(vs...); nothing catch e; e end
            return e === nothing ? nothing : _Raised(e, typeof(e), x === nothing ? Tuple{Any,Int}[] : x.path)
        end
    end
    return read ? x : _raised_below(interp, mi, argtypes, world, own, depth)
end
function _raised_below(interp, mi::Core.MethodInstance, argtypes::Vector{Any}, world::UInt, own::Module, depth::Int)
    sv = _frame_at(interp, mi, argtypes)
    sv === nothing && return nothing
    x = _frame_raises(interp, sv, world, own, depth)
    x === nothing && return nothing
    (y, pc) = x
    return _Raised(y.value, y.type, pushfirst!(copy(y.path), (mi, pc)))
end

# whether a method returns at no type it takes
function _never_returns(interp, m::Method)
    env = ccall(:jl_type_intersection_with_env, Any, (Any, Any), m.sig, m.sig)::Core.SimpleVector
    mi = CC.specialize_method(m, env[1], env[2]::Core.SimpleVector)
    sv = Base.invoke_in_typeinf_world(CC.typeinf_frame, interp, mi, false)
    return sv === nothing || CC.widenconst(CC.ignorelimited(sv.result.result)) === Union{}
end

# the frame of an instance at a call's constants, its code as written and typed (the compiler's functions in its own world)
function _frame_at(interp, mi::Core.MethodInstance, argtypes::Vector{Any})
    cc(f, xs...) = Base.invoke_in_typeinf_world(f, xs...)
    L = cc(CC.typeinf_lattice, interp)
    given = cc(CC.matching_cache_argtypes, L, mi)
    at = cc(CC.matching_cache_argtypes, L, mi, CC.SimpleArgtypes(argtypes), given)
    known = falses(length(at))
    for i in eachindex(at)
        known[i] = at[i] !== cc(CC.argtype_by_index, given, i)
    end
    sv = cc(CC.InferenceState, any(known) ? CC.InferenceResult(mi, at, known) : cc(CC.InferenceResult, mi, L), :no, interp)
    sv === nothing && return nothing
    cc(CC.typeinf, interp, sv)
    return sv.src isa Core.CodeInfo && sv.src.ssavaluetypes isa Vector{Any} ? sv : nothing
end

# what a frame raises on every path, and the statement: no path returns, goes back, or may be caught in it
function _frame_raises(interp, sv, world::UInt, own::Module, depth::Int)
    code, types = sv.src.code, sv.src.ssavaluetypes
    any(x -> x isa Core.EnterNode, code) && return nothing
    rec = CC.call_record(sv.result)
    rec === nothing && return nothing
    first_ = nothing
    seen, work = Set{Int}(), Int[1]
    while !isempty(work)
        pc = pop!(work)
        while true
            pc in seen && break
            push!(seen, pc)
            pc > length(code) && return nothing
            x = code[pc]
            if x isa Core.ReturnNode
                isdefined(x, :val) ? (return nothing) : break
            elseif x isa Core.GotoNode
                x.label <= pc && return nothing
                pc = x.label; continue
            elseif x isa Core.GotoIfNot
                x.dest <= pc && return nothing
                c = _operand_type(sv, x.cond)
                CC.widenconst(c) === Union{} && return nothing
                c isa CC.Const && c.val === true && (pc += 1; continue)
                c isa CC.Const && c.val === false && (pc = x.dest; continue)
                push!(work, x.dest)
                pc += 1; continue
            end
            Meta.isexpr(x, :(=)) && (x = x.args[2])
            if x isa Expr && types[pc] === Union{}
                k = findfirst(r -> r.pc == pc && r.flags & CC.CRF_NESTED == 0 && r.argtypes isa Vector{Any}, rec.rows)
                y = k === nothing ? nothing : _raises(interp, _operands(sv, pc, rec.rows[k].argtypes::Vector{Any}), world, own, false, depth + 1)
                y === nothing && return nothing
                first_ === nothing && (first_ = (y, pc))
                break
            end
            pc += 1
        end
    end
    return first_
end

# The lattice types of a call's function and arguments: the record's, or the frame's, where that knows a constant (the record holds a
# tuple of constants by its type)
function _operands(sv, pc::Int, recorded::Vector{Any})
    st = _statement(sv, pc)
    (Meta.isexpr(st, :call) && length(st.args) == length(recorded)) || return recorded
    return Any[_constant_part(a) ? a : recorded[i] for (i, a) in enumerate(Any[_operand_type(sv, x) for x in st.args])]
end
_constant_part(@nospecialize(T)) = T isa CC.Const || T isa CC.PartialStruct

# what a builtin raises where it does not return
function _builtin_raises(@nospecialize(f), argtypes::Vector{Any})
    none = Tuple{Any,Int}[]
    if f === throw && length(argtypes) == 2
        a = argtypes[2]
        T = CC.widenconst(a)
        T === Union{} && return nothing
        v = _known_value(a)
        return _Raised(v === nothing ? nothing : something(v), T, none)
    elseif (f === getfield || f === setfield!) && length(argtypes) >= 3 && argtypes[3] isa CC.Const
        T, n = CC.widenconst(argtypes[2]), (argtypes[3]::CC.Const).val
        n isa Symbol && T isa DataType && isconcretetype(T) && !hasfield(T, n) && return _Raised(FieldError(T, n), FieldError, none)
        n isa Int && T isa DataType && isconcretetype(T) && !(1 <= n <= fieldcount(T)) && return _Raised(nothing, BoundsError, none)
    elseif f in (fieldtype, Core.apply_type) && all(a -> a isa CC.Const, argtypes)
        e = try f(Any[(a::CC.Const).val for a in argtypes[2:end]]...); nothing catch e; e end
        return e === nothing ? nothing : _Raised(e, typeof(e), none)
    elseif f === typeassert && length(argtypes) == 3 && argtypes[3] isa CC.Const
        return _Raised(nothing, TypeError, none)
    end
    return nothing
end
# the value of a lattice element that is known whole: a constant, or a struct of such fields; in a `Some`, or `nothing`
function _known_value(@nospecialize(a))
    a isa CC.Const && return Some(a.val)
    a isa CC.PartialStruct || return nothing
    T = a.typ
    (T isa DataType && isconcretetype(T) && length(a.fields) == fieldcount(T)) || return nothing
    vs = Any[]
    for x in a.fields
        v = _known_value(x)
        v === nothing && return nothing
        push!(vs, something(v))
    end
    return Some(ccall(:jl_new_structv, Any, (Any, Ptr{Any}, UInt32), T, vs, length(vs) % UInt32))
end
# where a raise is written whose text only the run knows: the last frame below the call that is not Julia's own
function _raised_at(interp, x::_Raised)
    k = findlast(p -> (m = Base.moduleroot((p[1].def::Method).module); m !== Base && m !== Core && m !== @__MODULE__()), x.path)
    k === nothing && return ""
    (mi, pc) = x.path[k]
    sv = Base.invoke_in_typeinf_world(CC.typeinf_frame, interp, mi, false)
    sv === nothing && return ""
    file, line = _place_of(mi, sv, pc)
    return line == 0 ? "" : string(", at ", _short_path(file), ":", line)
end
function _raised_text(x::_Raised)
    x.value === nothing && return _type_text(x.type)
    text = try Base.invokelatest(sprint, showerror, x.value) catch; _type_text(x.type) end
    return String(first(split(text, '\n')))
end

function _show_raising(io::IO, r::FullyTypedReport)
    m = length(r.raising)
    m > 0 || return
    print(io, "\n  ", _raising_count(r), ":")
    for s in first(r.raising, _CAUSES_SHOWN)
        print(io, "\n\n  ", _short_path(s.file), ":", s.line, "  `", _short_call(s.call), "` raises ", s.raises)
    end
    m > _CAUSES_SHOWN && print(io, "\n\n  … ", m - _CAUSES_SHOWN, " more (`report.raising`)")
    print(io, "\n      → if it is meant to, write the raise: `error(…)`, `throw(…)`")
    return nothing
end
_raising_count(r::FullyTypedReport) = (m = length(r.raising); string(m, m == 1 ? " call" : " calls", " can only raise"))
