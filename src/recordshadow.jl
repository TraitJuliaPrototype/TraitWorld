# The record of each inferred call in shadow (W-192 FT-A3, move 3 step (a); the design's §3, §9): the library's two
# readers the record will replace, beside it. Nothing decides by the record here. On with the compiler's switch
# (`JULIA_RECORD_SHADOW=<file>`), which the log appends to; off by default.
#
# Reader 5, the boundary pass (traits §14.3): the uses the hook recorded during a package's check, against the same pass
# replayed from the rows at an open value of every record the check made (each round's, each constant's frame).
# Reader 12, the session walk for root causes (`_walk`): its sites and their root causes, against the record's query
# the report switches to at step (b) (`_record_sites`: from the entry's record, the rows not settled on a path that
# returns, down the settled rows whose `below` says a fault lies below; a site's root cause the reaching definition of
# its argument, through a call's result into the callee's record).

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
"""
Reader 12 in shadow (W-192 FT-A3 step (b)): the walk's sites of `sig` and their root causes against the record's query
the report switches to (`_record_sites`), keyed by the call's place in the code as written (instance, statement): the
sites each names alone, and of the sites both name the kind and the root cause, each compared whole and by its first
class.
"""
function _shadow_reader12(@nospecialize(sig), w, world::UInt)
    interp = CC.NativeInterpreter(world; facts = true)
    wk = Dict{Any,Any}()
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
            fr = _written_frames(ir.debuginfo, i)
            fmi, fpc = isempty(fr) ? (nothing, 0) : fr[end]
            wk[(fmi, fpc)] = _site(kind, ir, mi, i, stmt, interp, world)
        end
    end
    q = _SessionRecords(world)
    rs = _record_sites(sig, world; bound = 2000, q)
    rk = Dict{Any,Any}()
    for (key, k) in rs.at
        rk[key] = rs.sites[k]
    end
    both = intersect(keys(wk), keys(rk))
    entry = string(sig)
    one(x::RuntimeSite) = string(x.kind, " ", x.file, ":", x.line, " ", x.call, " | ", join(x.cause, " <- "))
    for k in setdiff(keys(wk), keys(rk))
        x = wk[k]
        _shadow_line("reader12", entry, "walk-only", k[1], k[2], x.kind, _shadow_site_class(x), one(x))
    end
    for k in setdiff(keys(rk), keys(wk))
        x = rk[k]
        _shadow_line("reader12", entry, "record-only", k[1], k[2], x.kind, _shadow_site_class(x), one(x))
    end
    kinds = 0; causes = 0; classes = 0
    for k in both
        a, b = wk[k], rk[k]
        a.kind === b.kind && (kinds += 1)
        _shadow_site_class(a) === _shadow_site_class(b) && (classes += 1)
        if a.cause == b.cause && a.call == b.call
            causes += 1
        else
            _shadow_line("reader12", entry, "cause differs", k[1], k[2], "walk: ", one(a), " || record: ", one(b))
        end
    end
    _shadow_line("reader12-entry", entry, "walk", length(wk), "record", length(rk), "both", length(both), "causes alike",
                 causes, "classes alike", classes, "kinds alike", kinds, "records read", rs.read, "complete", rs.complete,
                 "signatures walked", length(w.seen), "on demand", sprint(show, q.ondemand),
                 "result cause", rs.result_cause == w.result_cause ? "alike" : "differs")
    rs.result_cause == w.result_cause ||
        _shadow_line("reader12", entry, "result cause differs", "walk: ", join(w.result_cause, " <- "), " || record: ",
                     join(rs.result_cause, " <- "))
    _shadow_total!("reader 12", length(wk), length(rk), length(both), causes, classes, kinds,
                   rs.result_cause == w.result_cause ? 1 : 0, 1)
    CC.TrimVerifier.shadow_flush()
    return nothing
end
