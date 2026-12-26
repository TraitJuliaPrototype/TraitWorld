# Where packages meet (the design of fully typed packages, rules 3 and 17; traits §14.4).
# Rule 17: an ambiguity between two packages' methods, met when they are loaded together, is reported to the one who
# loads them, who resolves it by defining the method (rule 3). A membership's is the runtime's report (compiler §5.4).

# --- rule 17: an ambiguity between two packages, reported when they are loaded together ----------------------------------

# an image's methods (the image hook), for the report after its load; the memberships activated before it
const _AMBIG_PENDING = Any[]
const _AMBIG_FROM = Ref(-1)
const _AMBIG_SEEN = Set{Any}()
# the functions with a method at a trait or in a module in a fully typed mode: where rule 17 asks a new method
const _AMBIG_SCOPED = Base.IdSet{Any}()
_in_ambiguity_scope(m::Method) = _names_set(m.sig) || _module_mode(m.module) != 0
function _scope_function!(m::Method)
    f = _function_of_method(m)
    f === nothing || push!(_AMBIG_SCOPED, f)
    return nothing
end

function _ambiguities_pending!(ms::Vector{Any})
    _AMBIG_FROM[] < 0 && (_AMBIG_FROM[] = Int(ccall(:jl_activated_memberships_count, Csize_t, ())))
    for m in ms
        m isa Method || continue
        push!(_AMBIG_PENDING, m)
        _in_ambiguity_scope(m) && _scope_function!(m)
    end
    return nothing
end

# the trait a position names at its top (its type, a union's arm, a variable's bound), or nothing
function _sets_at(@nospecialize(p), acc::Vector{Any} = Any[], depth::Int = 0)
    depth > 6 && return acc
    p isa TypeVar && return _sets_at(_upper(p), acc, depth + 1)
    p isa Union && (_sets_at(p.a, acc, depth + 1); _sets_at(p.b, acc, depth + 1); return acc)
    p isa UnionAll && return _sets_at(Base.unwrap_unionall(p), acc, depth + 1)
    p isa DataType && istrait(p) && push!(acc, bare(p))
    return acc
end

# whether any argument position of the signature names a trait
# (a loop, not a closure over `u`: a closure would capture `u` at its `Type{…}` and be compiled per signature at a load)
function _names_set(@nospecialize(sig))
    u = Base.unwrap_unionall(sig)
    u isa DataType || return false
    ps = u.parameters
    for i in 2:length(ps)
        isempty(_sets_at(ps[i])) || return true
    end
    return false
end

_morespecific(a::Method, b::Method) = ccall(:jl_type_morespecific, Cint, (Any, Any), a.sig, b.sig) != 0

# Whether `m` and `m2` are ambiguous at the call `s`: both apply, neither is more specific, and no method that applies
# at `s` is more specific than both
function _ambiguous_at(m::Method, m2::Method, @nospecialize(s), world::UInt)
    (try s <: m.sig && s <: m2.sig catch; false end) || return false
    (_morespecific(m, m2) || _morespecific(m2, m)) && return false
    ms = Base._methods_by_ftype(s, nothing, -1, world, true, Ref{UInt}(typemin(UInt)), Ref{UInt}(typemax(UInt)), Ptr{Int32}(C_NULL))
    ms isa Vector || return false
    for x in ms
        m3 = (x::Core.MethodMatch).method
        (m3 === m || m3 === m2) && continue
        (try s <: m3.sig catch; false end) && _morespecific(m3, m) && _morespecific(m3, m2) && return false
    end
    return true
end

# (a loop: a closure over a type, and a set of types, are compiled again for each type, here at a load)
_among(xs, @nospecialize(S), n::Int = length(xs)) = (for i in 1:n; xs[i] === S && return true; end; false)
"""
    method_ambiguities(m::Method; skip = ()) -> Vector{Tuple{Method, Method, Any}}

Rule 17: the ambiguities between `m` and the methods of other packages, each `(m, m2, at)`. Where either signature
names a trait, at each concrete member of it the session has (`skip`: members whose membership the runtime reports
itself); where neither does, Julia's `isambiguous`, asked for a method of a module in a fully typed mode only.
"""
function method_ambiguities(m::Method; skip = (), world::UInt = Base.get_world_counter())
    out = Tuple{Method,Method,Any}[]
    u = Base.unwrap_unionall(m.sig)
    (u isa DataType && length(u.parameters) >= 2) || return out
    mine = _package_root(m.module)
    cands = Base._methods_by_ftype(m.sig, nothing, -1, world, true, Ref{UInt}(typemin(UInt)), Ref{UInt}(typemax(UInt)), Ptr{Int32}(C_NULL))
    cands isa Vector || return out
    mset = _names_set(m.sig)
    for x in cands
        m2 = (x::Core.MethodMatch).method
        m2 === m && continue
        _package_root(m2.module) === mine && continue
        if mset || _names_set(m2.sig)
            I = try typeintersect(m.sig, m2.sig) catch; continue end
            I === Union{} && continue
            uI = Base.unwrap_unionall(I)
            uI isa DataType || continue
            # the members of each trait either names, at a position where it names it
            u2 = Base.unwrap_unionall(m2.sig)::DataType
            found = false
            for i in 2:min(length(u.parameters), length(u2.parameters), length(uI.parameters))
                found && break
                Xs = _sets_at(u.parameters[i]); _sets_at(u2.parameters[i], Xs)
                for (j, X) in enumerate(Xs), S in members_of(X)
                    _among(Xs, X, j - 1) && continue
                    (S isa DataType && isconcretetype(S)) || continue
                    _among(skip, S) && continue
                    ps = Any[uI.parameters...]
                    ps[i] = S
                    s = try Base.rewrap_unionall(Tuple{ps...}, I) catch; continue end
                    if _ambiguous_at(m, m2, s, world)
                        push!(out, (m, m2, s)); found = true; break
                    end
                end
            end
        elseif _module_mode(m.module) != 0 || _module_mode(m2.module) != 0
            Base.isambiguous(m, m2) && push!(out, (m, m2, typeintersect(m.sig, m2.sig)))
        end
    end
    return out
end

function _ambiguity_text(m::Method, m2::Method, @nospecialize(at))
    where_(x) = string(_owner_name(_package_root(x.module)), " (", basename(string(x.file)), ":", x.line, ")")
    return string("method ", _callform(m.sig), " of ", where_(m), " is ambiguous with ", _callform(m2.sig), " of ",
                  where_(m2), " at ", _callform(at), "; a method at ", _callform(at), " would resolve it")
end
# who may write the methods the report names: whoever loads both, where they take only calls that are ambiguous; else the
# owners (traits §12.2)
function _who_may_resolve(ats::Vector{Any}, world::UInt)
    for at in ats
        _owner_only_owner(at) === nothing && _only_ambiguous(at, nothing, world) ||
            return "\n  The owner of the function, or of a type in the signature, can define that method."
    end
    return "\n  Any module that loads both may define that method, a script or a package of your own: it takes only calls " *
           "that are ambiguous without it, so it is no pirate's (traits §12.2)."
end

# After a package's load (`Base.package_callbacks`): the ambiguities the image's methods meet with methods of the packages
# loaded before (rule 17), reported once each. A member whose membership this load activated is the runtime's report.
function _ambiguities_at_load!(_pkg = nothing)
    isempty(_AMBIG_PENDING) && return nothing
    ms = copy(_AMBIG_PENDING)
    empty!(_AMBIG_PENDING)
    from = _AMBIG_FROM[]
    _AMBIG_FROM[] = -1
    skip = Any[]
    n = Int(ccall(:jl_activated_memberships_count, Csize_t, ()))
    if from >= 0 && n > from
        list = ccall(:jl_activated_memberships, Any, ())::Core.SimpleVector
        for i in from+1:min(n, length(list))
            push!(skip, getfield(list[i], :member))
        end
    end
    world = Base.get_world_counter()
    rs = Tuple{Method,Method,Any}[]
    for m in ms
        m = m::Method
        # a method of a function that has a method at a trait, or in a module in a fully typed mode
        f = _function_of_method(m)
        (f !== nothing && f in _AMBIG_SCOPED) || continue
        for (a, b, at) in method_ambiguities(m; skip, world)
            key = (objectid(a) < objectid(b) ? (a, b) : (b, a), at)
            key in _AMBIG_SEEN && continue
            push!(_AMBIG_SEEN, key)
            push!(rs, (a, b, at))
        end
    end
    isempty(rs) && return nothing
    # while a package is built, at its end: the package that loads both may break the tie itself
    ccall(:jl_generating_output, Cint, ()) == 1 ? append!(_AMBIG_AT_END, rs) : _warn_ambiguities(rs, world)
    return nothing
end
const _AMBIG_AT_END = Tuple{Method,Method,Any}[]
function _ambiguities_at_end!()
    rs = copy(_AMBIG_AT_END)
    empty!(_AMBIG_AT_END)
    world = Base.get_world_counter()
    filter!(r -> _ambiguous_at(r[1], r[2], r[3], world), rs)
    isempty(rs) || _warn_ambiguities(rs, world)
    return nothing
end
_warn_ambiguities(rs::Vector{Tuple{Method,Method,Any}}, world::UInt) = _runtime_site() do
    @warn "an ambiguity between two packages loaded together (rule 17): " *
        join([_ambiguity_text(a, b, at) for (a, b, at) in rs], "\n  ") * _who_may_resolve(Any[r[3] for r in rs], world)
    return nothing
end

# At a method's definition in a session: a method at a trait that is ambiguous with another package's at a member the
# session has (rule 17; a membership's ambiguity is the runtime's report at its declaration)
function _ambiguities_at_definition!(m::Method)
    _scope_function!(m)
    _names_set(m.sig) || return nothing
    msgs = String[]
    ats = Any[]
    for (a, b, at) in method_ambiguities(m)
        key = (objectid(a) < objectid(b) ? (a, b) : (b, a), at)
        key in _AMBIG_SEEN && continue
        push!(_AMBIG_SEEN, key)
        push!(msgs, _ambiguity_text(a, b, at)); push!(ats, at)
    end
    isempty(msgs) || @warn("an ambiguity between two packages (rule 17): " * join(msgs, "\n  ") *
        _who_may_resolve(ats, Base.get_world_counter()))
    return nothing
end

# The load callbacks: the library's tools over any code, reached through a run-time site (W-167), so that the hooks'
# own code stays in the deep class
_ambiguities_load_hook!(pkg = nothing) = (_runtime_site(_ambiguities_at_load!, pkg); nothing)
