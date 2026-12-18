# The record of each inferred call in shadow (W-192 FT-A3, move 3 step (a); the design's §3, §9): the library's two
# readers the record will replace, beside it. Nothing decides by the record here. On with the compiler's switch
# (`JULIA_RECORD_SHADOW=<file>`), which the log appends to; off by default.
#
# Reader 5, the boundary pass (traits §14.3): the uses the hook recorded during a package's check, against the same pass
# replayed from the rows at an open value of every record the check made (each round's, each constant's frame).
# Reader 12, the session walk for root causes (`_walk`): its sites and the class of each site's first root cause,
# against the record's query of step (b): from the entry's record, the rows not settled on a path that returns, down the
# settled rows whose `below` says a fault lies below; a site's root cause the reaching definition of its argument.

_shadow_on() = isdefined(CC, :record_shadow_path) && CC.record_shadow_path() !== nothing
const _SV = isdefined(CC, :TrimVerifier) ? CC.TrimVerifier : nothing
_shadow_line(xs...) = CC.TrimVerifier.shadow_line(xs...)
_shadow_total!(k::String, v::Int...) = CC.TrimVerifier.shadow_total!(k, v...)

# the records a check made: each code instance's (every round's), and each row's constant's frames, recursively
function _shadow_check_records(keep)
    out = Any[]
    seen = IdSet{Any}()
    work = Any[]
    for ci in keep.codes
        r = CC.call_record(ci::Core.CodeInstance)
        r === nothing || push!(work, r)
    end
    while !isempty(work)
        r = pop!(work)
        r in seen && continue
        push!(seen, r); push!(out, r)
        for row in r.rows
            fr = row.frames
            fr === nothing && continue
            for x in fr
                x in seen || push!(work, x)
            end
        end
    end
    return out
end

# the line of a row: a generated function's kept with the row; else read from the method's code as written, as the
# boundary pass reads it from the frame (`_line`)
const _SHADOW_SRC = IdDict{Any,Any}()
function _shadow_row_line(m::Method, row)
    row.line != 0 && return Int(row.line)
    src = get!(_SHADOW_SRC, m) do
        try Base.uncompressed_ast(m) catch; nothing end
    end
    src === nothing && return Int(m.line)
    try
        nodes = Base.IRShow.buildLineInfoNode((src::Core.CodeInfo).debuginfo, nothing, Int(row.pc))
        isempty(nodes) || return Int(last(nodes).line)
    catch
    end
    return Int(m.line)
end

_shadow_ukey(u) = (u.rule, u.kind, replace(u.what, r"Opaque\{1\d{5}\}" => "Opaque{…}"))
# (without module prefixes: a message printed where the hook ran names a type as its module sees it)
_shadow_unprefixed(k) = (k[1], k[2], replace(k[3], r"\b(?:[A-Z]\w*\.)+(?=[A-Za-z_])" => ""))

"""
Reader 5 in shadow: the boundary pass's uses in one package check against the pass replayed from the check's records.
"""
function _shadow_reader5(keep, st::_BoundaryState, world::UInt)
    recs = _shadow_check_records(keep)
    st2 = _BoundaryState(st.root, st.strict_base, BoundaryUse[], Set{Any}())
    interp = CC.NativeInterpreter(world; mode = keep.mode)
    nrows = 0
    for r in recs
        m = r.mi.def
        m isa Method || continue
        for row in r.rows
            (row.flags & CC.CRF_OPEN) != 0 || continue
            f = row.callee
            args = row.argtypes
            (f === nothing || args === nothing) && continue
            (f isa Core.Builtin || f isa Core.IntrinsicFunction) && continue
            nrows += 1
            line = _shadow_row_line(m, row)
            if any(i -> (a = args[i]; p = CC.isvarargtype(a) ? CC.unwrapva(a) : CC.widenconst(a);
                         CC.declared_open_argument(interp, p)), 2:length(args))
                _boundary_at!(st2, r.mi, m, line, f, args)
            end
            # (the second hook is asked at the lookup, at the lookup's types where they are not the call's: `!==`'s)
            la = row.lookup === nothing ? args : row.lookup::Vector{Any}
            if (row.flags & CC.CRF_COVERING) != 0 &&
               any(i -> (a = la[i]; !CC.isvarargtype(a) && CC.closed_abstract_argument(interp, CC.widenconst(a))), 2:length(la))
                _boundary_abstract_at!(st2, r.mi, m, line, f, la)
            end
        end
    end
    a = Set(_shadow_ukey(u) for u in st.uses); b = Set(_shadow_ukey(u) for u in st2.uses)
    au = Set(_shadow_unprefixed(k) for k in a); bu = Set(_shadow_unprefixed(k) for k in b)
    root = string(st.root)
    for k in setdiff(au, bu)
        _shadow_line("reader5", root, "hook-only", k[1], k[2], k[3])
    end
    for k in setdiff(bu, au)
        _shadow_line("reader5", root, "record-only", k[1], k[2], k[3])
    end
    _shadow_line("reader5-check", root, "hook", length(a), "replayed", length(b), "both", length(intersect(a, b)),
                 "without module prefixes", length(au), length(bu), length(intersect(au, bu)), "records", length(recs),
                 "rows at an open value", nrows)
    _shadow_total!("reader 5", length(a), length(b), length(intersect(a, b)), length(au), length(bu), length(intersect(au, bu)))
    CC.TrimVerifier.shadow_flush()
    return nothing
end

# --- reader 12 ---------------------------------------------------------------------------------------------------

function _shadow_cause_class(c::AbstractString)
    startswith(c, "the argument") && return :argument
    startswith(c, "the global") && return :global
    startswith(c, "a variable whose type differs") && return :phi
    startswith(c, "field `") && return :field
    startswith(c, "an element of") && return :element
    occursin("an operation declared", c) && return :operation
    occursin("dispatched when it runs", c) && return :dispatched
    occursin(" returns ", c) && return :returns
    startswith(c, "a new ") && return :new
    return :value
end
function _shadow_site_class(x::RuntimeSite)
    if x.kind === :callee && length(x.cause) >= 2
        return _shadow_cause_class(x.cause[2])
    elseif x.kind === :dispatch && length(x.cause) >= 2 && startswith(x.cause[1], "argument")
        return _shadow_cause_class(x.cause[2])
    end
    return :none
end
function _shadow_origin_class(o)
    o isa Tuple || return :value
    h = o[1]
    h === :row && return o[3]::Symbol
    return h::Symbol
end
# the kind of site a row not settled is, as the walk names it (`_site_kind`)
function _shadow_row_site(row)
    f = row.callee
    f === nothing && return :callee
    f === Core._apply_iterate && return :splat
    (f === Core._call_latest || f === Core.invoke_in_world) && return :latest
    return :dispatch
end
function _shadow_row_class(row, kind::Symbol)
    o = row.origin
    o === nothing && return :none
    if kind === :callee
        return _shadow_origin_class(o[1])
    elseif kind === :dispatch && row.argtypes !== nothing
        args = row.argtypes::Vector{Any}
        for k in 2:min(length(args), length(o))
            ft_abstract(CC.widenconst(args[k])) || continue
            return _shadow_origin_class(o[k])
        end
    end
    return :none
end
_shadow_innermost(frames) = (r = (nothing, 0); for (d, pc) in frames; m = d isa Core.MethodInstance ? d : nothing;
                                                   m === nothing || (r = (m, pc)); end; r)

const _ONDEMAND = Dict{Symbol,Int}()
# a frame's record for the walk's question: the session's code's (of the policy the walk reads, facts), else one made
# on demand and checked against that code (B10)
function _shadow_record_of(@nospecialize(t), world::UInt)
    t isa CC.CallRecord && return t
    t isa Core.MethodMatch && (t = CC.specialize_method(t; preexisting = true))
    mi = t isa Core.CodeInstance ? CC.get_ci_mi(t) : t
    mi isa Core.MethodInstance || return nothing
    ci = CC.record_code_of(mi, nothing, true)
    if ci !== nothing
        r = CC.call_record(ci)
        r === nothing || ((r::CC.CallRecord).facts && return r)
    end
    rec, how = CC.call_record_on_demand(mi, world, true)
    _ONDEMAND[how] = get(_ONDEMAND, how, 0) + 1
    how === :differs && return nothing
    return rec
end

"""
Reader 12 in shadow: the walk's sites of `sig` and their root causes' classes, against the record's query.
"""
function _shadow_reader12(@nospecialize(sig), w, world::UInt)
    interp = CC.NativeInterpreter(world; facts = true)
    # the walk's sites, keyed by the frame and statement of the code as written where the call is, and the callee
    wk = Dict{Any,Symbol}(); wl = Dict{Any,Symbol}()
    for x in w.sites
        wl[(x.file, x.line, x.kind)] = _shadow_site_class(x)
    end
    for T in w.seen
        got = _ircode(T, interp, world)
        got === nothing && continue
        ir, _, mi = got
        _module_of(mi) === (@__MODULE__) && continue
        normal = _normal_blocks(ir)
        for i in 1:(length(ir.stmts)::Int)
            normal[CC.block_for_inst(ir.cfg, i)] || continue
            stmt = ir.stmts[i][:stmt]
            Meta.isexpr(stmt, :call) || continue
            info = ir.stmts[i][:info]
            ft = CC.widenconst(CC.argextype(stmt.args[1], ir))
            f = CC.singleton_type(CC.argextype(stmt.args[1], ir))
            kind = _site_kind(info, f, ft)
            (kind === :none || kind === :resolved) && continue
            _wrapper_targets!(Any[], Any[], ir, stmt, f) && continue
            fmi, fpc = _shadow_innermost(CC.TrimVerifier.shadow_written_frames(ir.debuginfo, i))
            s = _site(kind, ir, mi, i, stmt, interp, world)
            wk[(fmi, fpc, f, kind)] = _shadow_site_class(s)
        end
    end
    # the record's sites: the entry's record, down the settled rows whose `below` says a fault lies below
    rk = Dict{Any,Symbol}(); rl = Dict{Any,Symbol}()
    ms = Base._methods_by_ftype(sig, 1, world)
    nrec = 0
    if ms isa Vector && length(ms) == 1
        mi0 = CC.specialize_method(ms[1]::Core.MethodMatch)
        r0 = _shadow_record_of(mi0, world)
        work = r0 === nothing ? Any[] : Any[r0]
        seen = IdSet{Any}()
        while !isempty(work) && nrec < 2000
            r = popfirst!(work)
            r in seen && continue
            push!(seen, r); nrec += 1
            m = r.mi.def
            (m isa Method && Base.moduleroot(m.module) === TraitWorld) && continue
            for row in r.rows
                (row.flags & CC.CRF_NESTED) == 0 || continue
                ((row.flags & CC.CRF_RETURNS) != 0 && (row.flags & CC.CRF_RAISES) == 0) || continue
                if row.kind === CC.CR_RTSITE || row.kind === CC.CR_DYNAMIC
                    kind = _shadow_row_site(row)
                    cls = _shadow_row_class(row, kind)
                    rk[(r.mi, Int(row.pc), row.callee, kind)] = cls
                    if m isa Method
                        rl[(Symbol(m.file), _shadow_row_line(m, row), kind)] = cls
                    end
                elseif CC.cr_settled(row.kind) && row.below != 0
                    for t in row.targets
                        tr = _shadow_record_of(t, world)
                        tr === nothing || tr in seen || push!(work, tr)
                    end
                end
            end
        end
    end
    both = intersect(keys(wk), keys(rk))
    agree = count(k -> wk[k] === rk[k], both)
    lboth = intersect(keys(wl), keys(rl))
    entry = string(sig)
    for k in setdiff(keys(wk), keys(rk))
        _shadow_line("reader12", entry, "walk-only", k[1], k[2], _SV.shadow_callee_name(k[3]), k[4], wk[k])
    end
    for k in setdiff(keys(rk), keys(wk))
        _shadow_line("reader12", entry, "record-only", k[1], k[2], _SV.shadow_callee_name(k[3]), k[4], rk[k])
    end
    for k in both
        wk[k] === rk[k] || _shadow_line("reader12", entry, "cause differs", k[1], k[2], _SV.shadow_callee_name(k[3]), k[4],
                                        "walk ", wk[k], ", record ", rk[k])
    end
    _shadow_line("reader12-entry", entry, "walk", length(wk), "record", length(rk), "both", length(both), "causes alike", agree,
                 "by line", length(wl), length(rl), length(lboth), "records read", nrec, "signatures walked", length(w.seen),
                 "on demand", sprint(show, _ONDEMAND))
    _shadow_total!("reader 12", length(wk), length(rk), length(both), agree, length(wl), length(rl), length(lboth))
    CC.TrimVerifier.shadow_flush()
    return nothing
end
