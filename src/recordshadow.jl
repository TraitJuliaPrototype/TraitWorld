# The record of each inferred call in shadow (W-192 FT-A3, move 3 step (a); the design's §3, §9): the library's reader
# the record will replace, beside it (`fully_typed`'s root causes read the record already: `_record_sites`). Nothing decides by the record here. On with the compiler's switch
# (`JULIA_RECORD_SHADOW=<file>`), which the log appends to; off by default.
#
# Reader 5, the boundary pass (traits §14.3): the uses the hook recorded during a package's check, against the same pass
# replayed from the rows at an open value of every record the check made (each round's, each constant's frame).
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
