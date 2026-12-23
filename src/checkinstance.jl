# A member's check as instances of its calls (traits §5.10; compiler §6.7, §10.2; the plan of W-190).
#
# - One check instance per checked call `op(member, args…)`: a CodeInstance under the owner `:member_check`, on the
#   serving method's MethodInstance, whose one edge is the serving instance of the method's own policy (`1, sig,
#   serving`: a call at `sig` with one match). Its result is the serving instance's result. Nothing runs it: dispatch
#   and inference ask Julia's own owner. Julia ends it as it ends any caller: a more specific method of the operation,
#   the serving method redefined or deleted, a method below the body, a later membership, a constant.
# - Where no single method serves the call (no method, or an ambiguity), its edge is the method table's at `sig`, on an
#   anchor's MethodInstance, and its result `Union{}`: the method that serves the call again ends it.
# - The runtime keeps each check instance that ends, with the kind and cause of what ended it, and calls
#   `_check_ended` after a definition and after a deletion; the library reads the list itself after a membership and
#   after a load. An image keeps the check instances made while it was built (`jl_member_check_made`).

const _CHECK_OWNER = :member_check
# the checked calls whose method's own instance is outside the declared result and whose plain frame is within: the
# plain frame's verdict holds (open issue 157; the tension GT-35). Their check instance's result is outside, so a later
# change to them is an old fault for R1; the records' judge of an operation's own method still applies.
const _PLAIN_FALLBACK = Dict{Any,Any}()
const _CC = Base.Compiler

# the anchor of a check instance where no single method serves the call: one MethodInstance per call signature
_check_anchor(::Type{T}) where {T} = nothing
function _anchor_mi(@nospecialize(sig))
    tt = Tuple{typeof(_check_anchor), Type{sig}}
    ms = Base._methods_by_ftype(tt, nothing, 1, Base.get_world_counter(), false, Ref{UInt}(typemin(UInt)), Ref{UInt}(typemax(UInt)), Ptr{Int32}(C_NULL))
    m = ((ms::Vector)[1]::Core.MethodMatch).method
    return ccall(:jl_specializations_get_linfo, Ref{Core.MethodInstance}, (Any, Any, Any), m, tt, Core.svec(sig))
end

# the call signature a check instance is for, from its edges; `nothing` for another CodeInstance
function _check_sig(ci::Core.CodeInstance)
    ci.owner === _CHECK_OWNER || return nothing
    e = ci.edges
    length(e) == 3 && e[1] === 1 && return e[2]             # `1, sig, serving`
    length(e) == 2 && e[1] isa Type && return e[1]          # `sig, methodtable`
    return nothing
end

# whether the check instance's call has one serving method, and its result is within `declared`
_check_within(ci::Core.CodeInstance, @nospecialize(declared)) =
    length(ci.edges) == 3 && ci.rettype <: declared

# a valid check instance of `sig` on `mi` whose edges are `edges`, or nothing
function _find_check_ci(mi::Core.MethodInstance, edges::Core.SimpleVector, world::UInt)
    isdefined(mi, :cache) || return nothing
    ci = mi.cache
    while true
        if ci.owner === _CHECK_OWNER && ci.min_world <= world && ci.max_world == typemax(UInt)
            e = ci.edges
            length(e) == length(edges) && all(i -> e[i] === edges[i], 1:length(e)) && return ci
        end
        isdefined(ci, :next) || return nothing
        ci = ci.next
    end
end

function _make_check_ci(mi::Core.MethodInstance, edges::Core.SimpleVector, @nospecialize(rt), @nospecialize(et), world::UInt)
    ci = Core.CodeInstance(mi, _CHECK_OWNER, rt, et, nothing, nothing, zero(Int32), world, typemax(UInt),
                           zero(UInt32), nothing, nothing, edges)
    Base.invoke_in_typeinf_world(_CC.store_backedges, ci, edges)
    ccall(:jl_mi_cache_insert, Cvoid, (Any, Any), mi, ci)
    ccall(:jl_member_check_made, Cvoid, (Any,), ci)
    return ci
end

"The check instance of the call `sig` in `world`: the valid one, or one made now."
function _check_instance(@nospecialize(sig), world::UInt = Base.get_world_counter())
    ms = Base._methods_by_ftype(sig, nothing, 1, world, false, Ref{UInt}(typemin(UInt)), Ref{UInt}(typemax(UInt)), Ptr{Int32}(C_NULL))
    if ms isa Vector && length(ms) == 1 && (ms[1]::Core.MethodMatch).fully_covers
        mm = ms[1]::Core.MethodMatch
        mi = ccall(:jl_specializations_get_linfo, Ref{Core.MethodInstance}, (Any, Any, Any), mm.method, mm.spec_types, mm.sparams)
        facts = Base.invoke_in_typeinf_world(_CC.mi_policy_facts, mi)::Bool
        interp = Base.invoke_in_typeinf_world(Core.kwcall, (; facts), _CC.NativeInterpreter, world)
        serving = Base.invoke_in_typeinf_world(_CC.typeinf_ext, interp, mi, _CC.SOURCE_MODE_NOT_REQUIRED)
        serving isa Core.CodeInstance || return nothing
        edges = Core.svec(1, sig, serving)
        ci = _find_check_ci(mi, edges, world)
        ci === nothing || return ci
        return _make_check_ci(mi, edges, serving.rettype, serving.exctype, world)
    end
    mi = _anchor_mi(sig)
    edges = Core.svec(sig, Core.methodtable)
    ci = _find_check_ci(mi, edges, world)
    ci === nothing || return ci
    return _make_check_ci(mi, edges, Union{}, Any, world)
end

# the check instances images brought, by call signature: each record of an activated membership finds its own, and is
# given one where none is valid (gate n72 counts those made again)
const _CHECK_MADE_AGAIN = Ref(0)
function _take_loaded_check_instances!()
    l = ccall(:jl_take_loaded_check_instances, Any, ())
    l isa Vector{Any} || return nothing
    for ci in l
        ci isa Core.CodeInstance && ci.max_world == typemax(UInt) || continue
        mi = ci.def::Core.MethodInstance
        # an instance of another package's method is not in its cache chain after a load: found under its owner there
        ccall(:jl_mi_cache_has_ci, Cint, (Any, Any), mi, ci) == 0 && ccall(:jl_mi_cache_insert, Cvoid, (Any, Any), mi, ci)
    end
    return nothing
end

# after each package load: the check instances its image brought, the records' instances, and what its validation
# ended (traits §5.10, §12.3)
function _check_at_load!(_pkg = nothing)
    _take_loaded_check_instances!()
    _sync_image_records!()
    _judge_check_endings!()
    return nothing
end

# every record of a membership has a valid check instance (the invariant after each read)
function _ensure_check_instances!(recs::Vector{Any}, world::UInt = Base.get_world_counter())
    for r in recs
        r isa _CheckedResult || continue
        _declared_result(r) === nothing && continue
        _valid_check_instance(r.sig, world) === nothing || continue
        _CHECK_MADE_AGAIN[] += 1
        _runtime_site(_check_instance, r.sig, world)
    end
    return nothing
end

# the valid check instance of `sig` in `world` without making one: on the serving method's instance, or the anchor's
function _valid_check_instance(@nospecialize(sig), world::UInt)
    ms = Base._methods_by_ftype(sig, nothing, 1, world, false, Ref{UInt}(typemin(UInt)), Ref{UInt}(typemax(UInt)), Ptr{Int32}(C_NULL))
    mi = if ms isa Vector && length(ms) == 1 && (ms[1]::Core.MethodMatch).fully_covers
        mm = ms[1]::Core.MethodMatch
        ccall(:jl_specializations_get_linfo, Ref{Core.MethodInstance}, (Any, Any, Any), mm.method, mm.spec_types, mm.sparams)
    else
        _runtime_site(_anchor_mi, sig)::Core.MethodInstance
    end
    isdefined(mi, :cache) || return nothing
    ci = mi.cache
    while true
        if ci.owner === _CHECK_OWNER && ci.min_world <= world && ci.max_world == typemax(UInt) && _check_sig(ci) == sig
            return ci
        end
        isdefined(ci, :next) || return nothing
        ci = ci.next
    end
end

# --- R1: an ended check instance is judged again (traits §5.10) --------------------------------------------------

const _CHECK_WARNED = IdSet{Any}()       # (sig) whose fault was reported: a later ending is an old fault

"The runtime's hook: after a definition or a deletion that ended a check instance."
_check_ended() = (_judge_check_endings!(); nothing)

function _judge_check_endings!(membership = nothing)
    l = ccall(:jl_take_check_endings, Any, ())
    l isa Vector{Any} || return nothing
    world = Base.get_world_counter()
    seen = Set{Any}()
    for k in 1:3:length(l)-2
        kind, cause, ci = l[k], l[k+1], l[k+2]
        ci isa Core.CodeInstance || continue
        sig = _check_sig(ci)
        sig === nothing && continue
        sig in seen && continue
        push!(seen, sig)
        _judge_ended!(kind, cause, ci, sig, world, membership)
    end
    return nothing
end

function _records_of(@nospecialize(sig))
    out = _CheckedResult[]
    b = Base.unwrap_unionall(sig)
    (b isa DataType && !isempty(b.parameters)) || return out
    fT = b.parameters[1]
    (fT isa DataType && isdefined(fT, :instance)) || return out
    recs = get(_CHECKED_RESULTS, fT.instance, nothing)
    recs === nothing && return out
    for r in recs
        r isa _CheckedResult && r.sig == sig && push!(out, r)
    end
    return out
end

function _judge_ended!(@nospecialize(kind), @nospecialize(cause), old::Core.CodeInstance, @nospecialize(sig), world::UInt, membership)
    for r in _records_of(sig)
        declared = _declared_result(r)
        declared isa Type || continue
        new = _runtime_site(_check_instance, sig, world)
        new isa Core.CodeInstance || continue
        within = _runtime_site(_check_within, new, declared)::Bool   # in the world of the membership just declared, which the caller's precedes
        within && (delete!(_CHECK_WARNED, sig); continue)
        _check_within(old, declared) || continue          # an old fault, reported when it began
        what = length(new.edges) == 3 ? "infers its result as $(new.rettype), outside the declared $declared" :
                                        "is served by no single method (none, or an ambiguity)"
        call = "the member $(r.member)'s call of $(bare(r.trait))'s $(_declared(r.op, r.contract))"
        if kind === :definition && cause isa Method
            m = cause::Method
            if ccall(:jl_generating_output, Cint, ()) == 0
                Base.delete_method(m)
                _runtime_site(_check_instance, sig, Base.get_world_counter())
            end
            throw(_method_refused(r.trait, r.member,
                "the method $m\n    was found after its definition to change $call:\n    it $what\n" *
                "    fix: return within $declared, or do not define the method at this member"))
        elseif kind === :membership && membership !== nothing
            member, inst, mod, X = membership
            ccall(:jl_delete_membership, Cvoid, (Any, Any, Any), member, inst, mod)
            _forget_membership!(X, member, inst)
            throw(ImplementError(X, member, ["the membership was found after its declaration to change $call: it $what"]))
        else
            push!(_CHECK_WARNED, sig)
            how = kind === :deletion ? "a deletion ($(cause))" : kind === :validation ? "a load" :
                  kind isa Symbol ? "a $(kind)" : "a change of a binding or a type"
            _runtime_site() do
                @warn "TraitWorld: $how changed $call: it $what. Each call through the trait asserts the declared result."
            end
        end
    end
    return nothing
end
