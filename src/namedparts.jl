# The named-part report (traits §6.3; finding 550). A union with a trait among its parts ranks as the trait does
# (compiler §5.2), so a closed type that `f(::Union{Int, Shape})` names can lose its calls to another method:
# `f(::Number)` takes `f(1)`. That is one order, and the order is right; what the author wrote at `Int` is silent. So it is
# said, once, where it comes about, with both methods, the part and the method that would decide it. Under strict mode it
# is an error, as an ambiguity at a membership is.
#
# The closed twin of a method `u`: its signature with the parts that are traits dropped from each union that has a closed
# part beside them, where a narrower type gives a narrower signature (an argument, a tuple's element, a variable's upper
# bound, a `Vararg`'s type). A method `m` hides a named part of `u` where
#   1. `m` meets the twin, by the memberships in force;
#   2. `u` does not come before `m`;
#   3. the twin comes before `m`: a method written at it would take those calls;
#   4. no third method that takes all of what the twin and `m` share comes before `m`.
# It asks the runtime's own order and keeps nothing of its own but the twins.

# whether a union's part is a trait: a set, or a variable bounded by one (`Union{Nothing, T} where T<:Shape`)
_trait_part(@nospecialize(t)) = istrait(t isa TypeVar ? getfield(t, :ub) : t)

# the twin of a type at a place where a narrower type gives a narrower signature; `nothing` where no part is left
function _closed_twin(@nospecialize(t))
    if t isa Union
        a = _trait_part(t.a) ? nothing : _closed_twin(t.a)
        b = _trait_part(t.b) ? nothing : _closed_twin(t.b)
        a === nothing && return b
        b === nothing && return a
        return a === t.a && b === t.b ? t : Union{a, b}
    elseif t isa UnionAll
        var = getfield(t, :var)::TypeVar
        ub0 = getfield(var, :ub)
        ub = _closed_twin(ub0)
        ub === nothing && return nothing
        body = _closed_twin(t.body)
        body === nothing && return nothing
        ub === ub0 && body === t.body && return t
        body = UnionAll(var, body)
        (ub === ub0 || !(body isa UnionAll)) && return body
        v = TypeVar(getfield(var, :name), getfield(var, :lb), ub)
        return UnionAll(v, body{v})
    elseif t isa Core.TypeofVararg
        isdefined(t, :T) || return t
        e = _closed_twin(t.T)
        (e === nothing || e === t.T) && return e === nothing ? nothing : t
        return isdefined(t, :N) ? Vararg{e, t.N} : Vararg{e}
    elseif t isa DataType && t.name === Tuple.name
        ps = Any[]
        same = true
        for p in t.parameters
            q = _closed_twin(p)
            q === nothing && return nothing
            same &= q === p
            push!(ps, q)
        end
        return same ? t : Tuple{ps...}
    end
    return t            # a closed type, a trait alone, a variable, another type's parameters: as written
end

# the twin of a method's signature, `nothing` where it has none (a bound no narrower type meets has none either)
function _method_twin(m::Method)
    c = try _closed_twin(m.sig) catch; nothing end
    return c === nothing || c === m.sig || c == m.sig ? nothing : c
end

# A function's methods with a twin: read from the runtime's list of the function's methods at sets, which
# only grows, so each method is looked at once. Keyed by the function's TypeName, as that list is (all constructors share one).
struct _Twin
    u::Method
    C::Any
end
const _TWINS = IdDict{Any,Tuple{Int,Vector{_Twin}}}()
const _NAMED_LOCK = ReentrantLock()
const _NO_TWINS = _Twin[]
_methods_at_sets(@nospecialize(ft)) = ccall(:jl_func_methods_at_sets, Any, (Any,), ft)::Core.SimpleVector
function _twins_of(@nospecialize(ft))
    ms = _methods_at_sets(ft)
    isempty(ms) && return _NO_TWINS
    key = (Base.unwrap_unionall(ft)::DataType).name
    lock(_NAMED_LOCK)
    try
        n, v = get(_TWINS, key, (0, _NO_TWINS))
        if n != length(ms)
            v = copy(v)
            for i in n+1:length(ms)
                u = ms[i]::Method
                c = _method_twin(u)
                c === nothing || push!(v, _Twin(u, c))
            end
            _TWINS[key] = (length(ms), v)
        end
        return isempty(v) || key !== _TYPE_NAME ? v : _constructors_twins(ft, v)
    finally
        unlock(_NAMED_LOCK)
    end
end
# of all constructors' twins, those a constructor of the type in `ft` can meet
const _TYPE_NAME = (Base.unwrap_unionall(Type)::DataType).name
function _constructed_name(@nospecialize(ft))
    ps = getfield(Base.unwrap_unionall(ft)::DataType, :parameters)
    length(ps) == 1 || return nothing
    x = Base.unwrap_unionall(ps[1])
    return x isa DataType && !istrait(x) ? getfield(x, :name) : nothing          # (`Type{T}` with `T` open: every type's)
end
function _constructors_twins(@nospecialize(ft), v::Vector{_Twin})
    a = _constructed_name(ft)
    a === nothing && return v
    out = _NO_TWINS
    for t in v
        b = _constructed_name(_function_type(t.u))
        (b === nothing || b === a) || continue
        out === _NO_TWINS && (out = _Twin[])
        push!(out, t)
    end
    return out
end

_sig_before(@nospecialize(a), @nospecialize(b)) = ccall(:jl_type_morespecific, Cint, (Any, Any), a, b) != 0
# (one method written again: equality alone reads the members, and `Union{Circle, Shape} == Shape` for a member `Circle`)
_same_signature(@nospecialize(a), @nospecialize(b)) = a === b || (a == b && !_sig_before(a, b) && !_sig_before(b, a))
# whether the table holds the method now (the runtime's own mark; a lookup at the signature loses a method that another covers)
_live(m::Method) = getfield(m, :dispatch_status, :monotonic) & 0x01 != 0
_function_type(m::Method) = (s = Base.unwrap_unionall(m.sig); s isa DataType && !isempty(s.parameters) ? s.parameters[1] : nothing)
_matches(@nospecialize(s), world::UInt) =
    Base._methods_by_ftype(s, nothing, -1, world, true, Ref{UInt}(typemin(UInt)), Ref{UInt}(typemax(UInt)), Ptr{Int32}(C_NULL))

# the calls that `m` hides of `u`, whose twin is `C`: a signature, or `nothing`
function _hides(m::Method, u::Method, @nospecialize(C), world::UInt)
    at = typeintersect(C, m.sig)
    at === Union{} && return nothing
    _sig_before(u.sig, m.sig) && return nothing
    _sig_before(C, m.sig) || return nothing
    ms = _matches(at, world)
    ms isa Vector || return nothing
    for x in ms
        t = (x::Core.MethodMatch).method
        (t === u || t === m) && continue
        at <: t.sig && _sig_before(t.sig, m.sig) && return nothing
    end
    return at
end

# `m` hides `at`, the part of `u` that its twin `C` names
struct _NamedPart
    m::Method
    u::Method
    C::Any
    at::Any
end

# a definition's findings: the new method `m` against the methods with a twin, and, where it has one, against each method
# its twin meets. `m` may be on its way in (strict mode asks before it is in the table)
function _named_parts_of(m::Method, world::UInt)
    out = _NamedPart[]
    ft = _function_type(m)
    (ft === nothing || ft === typeof(Core.kwcall)) && return out     # (a keyword method's positional one says it)
    for t in _twins_of(ft)
        u, C = t.u, t.C
        (u === m || _same_signature(u.sig, m.sig)) && continue
        at = _hides(m, u, C, world)
        at === nothing || !_live(u) || push!(out, _NamedPart(m, u, C, at))
    end
    C = _names_no_set(m.sig) ? nothing : _method_twin(m)
    C === nothing && return out
    ms = _matches(C, world)
    ms isa Vector || return out
    for x in ms
        x = (x::Core.MethodMatch).method
        (x === m || _same_signature(x.sig, m.sig)) && continue
        at = _hides(x, m, C, world)
        at === nothing || push!(out, _NamedPart(x, m, C, at))
    end
    return out
end

# the trait `X` and those it joins, by the entries in force
function _set_and_supersets(@nospecialize(X))
    out = Any[(Base.unwrap_unionall(X)::DataType).name]
    i = 1
    while i <= length(out)
        for en in getfield(out[i]::Core.TypeName, :memberships, :acquire)
            getfield(en, :max_world, :acquire) == typemax(UInt64) || continue
            Y = getfield(en, :set)
            _in_by_identity(Y, out) || push!(out, Y)
        end
        i += 1
    end
    return out
end

# A membership's findings: the methods at the trait and at those it joins, each against its function's methods with a twin,
# where the membership brought it about: in the world before `since`, `m` did not hide it, or did not take those calls.
# An ambiguity is the runtime's report at the membership and is left to it.
function _named_parts_since(@nospecialize(X), since::UInt, world::UInt)
    out = _NamedPart[]
    done = Any[]
    for Y in _set_and_supersets(X)
        for m in ccall(:jl_open_set_methods_of, Any, (Any,), Y)::Vector{Any}
            m = m::Method
            _in_by_identity(m, done) && continue
            push!(done, m)
            ft = _function_type(m)
            (ft === nothing || ft === typeof(Core.kwcall)) && continue
            for t in _twins_of(ft)
                u, C = t.u, t.C
                (u === m || !_sig_before(m.sig, u.sig)) && continue
                at = _hides(m, u, C, world)
                at === nothing && continue
                _before_world(since - 1) do
                    at <: m.sig && _hides(m, u, C, since - 1) !== nothing
                end && continue
                _live(u) && _live(m) && push!(out, _NamedPart(m, u, C, at))
            end
        end
    end
    return out
end
function _before_world(f, world::UInt)
    mq = ccall(:jl_set_membership_query_world, UInt, (UInt,), world)
    try
        return f()
    finally
        ccall(:jl_set_membership_query_world, UInt, (UInt,), mq)
    end
end

# --- what it says ------------------------------------------------------------------------------------------------------

# the parts of `u` that `at` takes: the types at the places where the twin differs from the signature
function _part_named(r::_NamedPart)
    us, cs, as = (Base.unwrap_unionall(x) for x in (r.u.sig, r.C, r.at))
    parts = String[]
    top(@nospecialize(p)) = (p isa Core.TypeofVararg && (p = Base.unwrapva(p)); p isa TypeVar ? getfield(p, :ub) : p)
    n = min(length(us.parameters), length(cs.parameters), length(as.parameters))
    for i in 2:n
        c, a = top(cs.parameters[i]), top(as.parameters[i])
        c === top(us.parameters[i]) && continue
        s = _short_type(_names_no_set(a) ? a : c)
        s in parts || push!(parts, s)
    end
    return join(parts, " and ")
end
_names_no_set(@nospecialize(t)) = ccall(:jl_has_open_set, Cint, (Any,), t) == 0

function _named_part_text(r::_NamedPart)
    at_line(m) = string(_callform(m.sig), " (", basename(string(m.file)), ":", m.line, ")")
    part = _part_named(r)
    fix = _callform(_names_no_set(r.at) ? r.at : r.C)
    _sig_before(r.m.sig, r.u.sig) &&
        return string(at_line(r.m), " takes ", isempty(part) ? _callform(r.at) : part, " before ", at_line(r.u),
                      ", which names it; a method at ", fix, " would decide it")
    return string(at_line(r.m), " is ambiguous with ", at_line(r.u), ", which names ", isempty(part) ? "the calls" : part,
                  ", at ", _callform(r.at), "; a method at ", fix, " would decide it")
end
_named_parts_text(rs::Vector{_NamedPart}) = join(map(_named_part_text, rs), "\n  ")

"""
    NamedPartError

Strict mode refused a method, a membership or a module: a closed type that a method's union names beside a trait would
lose its calls to another method (traits §6.3). A method at that type decides which body runs there.
"""
struct NamedPartError <: Exception
    msg::String
end
Base.showerror(io::IO, e::NamedPartError) = print(io, "NamedPartError: ", e.msg)

# --- where it is asked -------------------------------------------------------------------------------------------------

# the pairs said in this process, and those found while a module is being defined, by the outermost module still open: the
# method that decides may follow in the same module, so they are judged at its end
const _NAMED_SEEN = Set{Tuple{Method,Method}}()
const _NAMED_PENDING = IdDict{Module,Vector{_NamedPart}}()
function _outermost_open(M::Module)
    _module_open(M) || return nothing
    while true
        p = parentmodule(M)
        (p === M || !_module_open(p)) && return M
        M = p
    end
end

# say `rs`, found at the module `M`'s definition or membership: now, or at its end
function _say_named_parts!(rs::Vector{_NamedPart}, M::Module)
    isempty(rs) && return nothing
    O = _outermost_open(M)
    O === nothing && return _warn_named_parts(rs)
    lock(() -> append!(get!(() -> _NamedPart[], _NAMED_PENDING, O), rs), _NAMED_LOCK)
    return nothing
end
function _warn_named_parts(rs::Vector{_NamedPart})
    lock(_NAMED_LOCK) do
        filter!(r -> !((r.m, r.u) in _NAMED_SEEN), rs)
        foreach(r -> push!(_NAMED_SEEN, (r.m, r.u)), rs)
    end
    isempty(rs) && return nothing
    @warn "a type that a method names loses its calls to another method (traits §6.3):\n  " * _named_parts_text(rs)
    return nothing
end

# whether a definition asks: its function has a method with a twin, or it may have one itself (before it is in the table
# the runtime's list does not hold it)
function _named_parts_needed(m::Method)
    ft = _function_type(m)
    ft === nothing && return false
    return !_names_no_set(m.sig) || !isempty(_twins_of(ft))
end
_named_parts_asked_before(m::Method) = STRICT[] && !_module_open(m.module) && _named_parts_needed(m)

function _named_parts_before(m::Method)
    rs = _named_parts_of(m, Base.get_world_counter())
    isempty(rs) || throw(NamedPartError("the method is refused under strict mode: " * _named_parts_text(rs)))
    return nothing
end
function _named_parts_after(m::Method)
    rs = _named_parts_of(m, Base.get_world_counter())
    isempty(rs) && return nothing
    # an ambiguity with another package's method at a member is rule 17's report
    filter!(rs) do r
        _sig_before(r.m.sig, r.u.sig) || _package_root(r.m.module) === _package_root(r.u.module) ||
            !any(x -> x[2] === r.m || x[2] === r.u, method_ambiguities(m))
    end
    return _say_named_parts!(rs, m.module)
end

# after a membership the session declared, `en`: under strict mode it is taken back and refused, but in a module still
# open, whose end judges it
function _named_parts_at_membership!(@nospecialize(member), @nospecialize(X), mod::Module, @nospecialize(en), before::UInt)
    since = getfield(en, :min_world)
    since > before || return nothing                       # the entry was in force already
    rs = _named_parts_since(X, UInt(since), Base.get_world_counter())
    isempty(rs) && return nothing
    if STRICT[] && !_module_open(mod)
        ccall(:jl_delete_membership, Cvoid, (Any, Any, Any), member, X, mod)
        return "strict mode refuses the membership: " * _named_parts_text(rs)
    end
    _say_named_parts!(rs, mod)
    return nothing
end

# a module's end: what is still hidden of what its definitions and memberships hid
function _named_parts_at_end(M::Module)
    rs = lock(() -> pop!(_NAMED_PENDING, M, nothing), _NAMED_LOCK)
    rs === nothing && return nothing
    world = Base.get_world_counter()
    out = _NamedPart[]
    for r in rs
        any(x -> x.m === r.m && x.u === r.u, out) && continue
        (_live(r.m) && _live(r.u)) || continue
        at = _hides(r.m, r.u, r.C, world)
        at === nothing || push!(out, _NamedPart(r.m, r.u, r.C, at))
    end
    isempty(out) && return nothing
    STRICT[] && throw(NamedPartError("module $M is refused under strict mode: " * _named_parts_text(out)))
    return _warn_named_parts(out)
end

# --- after a package's load: what two packages that did not see each other bring about together ---------------------------

# the images' methods of other modules' functions since the last report (the image hook), and the cursor over the
# memberships images activated
const _NAMED_IMAGE_METHODS = Method[]
const _NAMED_CURSOR = Ref(0)
# The image hook's walk over an image's methods, each function's together, so a function is asked about once: those the
# report asks about after the load are kept. Returns the methods that replace another package's, each with it (traits §12.2).
function _image_methods_seen!(ms::Vector{Any})
    last = nothing
    asks = scoped = false
    twice = Tuple{Method,Method}[]
    world = Base.get_world_counter()
    for m in ms
        m isa Method || continue
        s = getfield(m, :sig)
        while s isa UnionAll; s = getfield(s, :body); end
        ps = getfield(s::DataType, :parameters)
        isempty(ps) && continue
        ft = ps[1]
        if ft !== last
            last = ft
            asks = (ft !== typeof(Core.implements) && !isempty(_methods_at_sets(ft)))::Bool
            f = _function_of_method(m)
            scoped = (ft !== typeof(Core.implements) && f !== nothing && f in _AMBIG_SCOPED)::Bool
        end
        asks && push!(_NAMED_IMAGE_METHODS, m)
        (scoped && !_own_type_argument(m, ps)) || continue
        old = _replaced_breaker(m, world)
        old === nothing || push!(twice, (old, m))
    end
    return twice
end

function _named_parts_at_load!()
    rs = _NamedPart[]
    by = Any[]                             # the packages that brought each about
    if !isempty(_NAMED_IMAGE_METHODS)
        ms = copy(_NAMED_IMAGE_METHODS)
        empty!(_NAMED_IMAGE_METHODS)
        world = Base.get_world_counter()
        last = nothing
        none = false
        for m in ms                        # (each function's together)
            ft = _function_type(m)
            ft === last || (last = ft; none = isempty(_twins_of(ft))::Bool)
            none && continue
            for r in _named_parts_of(m, world)
                push!(rs, r); push!(by, nothing)
            end
        end
    end
    n = Int(ccall(:jl_activated_memberships_count, Csize_t, ()))
    if n > _NAMED_CURSOR[]
        list = ccall(:jl_activated_memberships, Any, ())::Core.SimpleVector
        from = _NAMED_CURSOR[] + 1
        _NAMED_CURSOR[] = length(list)
        world = Base.get_world_counter()
        # each set once, with the first world its new entries begin in: the findings before it are not this load's
        done = Any[]
        for i in from:length(list)
            en = list[i]
            getfield(en, :max_world, :acquire) == typemax(UInt64) || continue
            _in_by_identity(getfield(en, :set), done) && continue
            push!(done, getfield(en, :set))
            for r in _named_parts_since(getfield(en, :set).wrapper, UInt(getfield(en, :min_world)), world)
                push!(rs, r); push!(by, getfield(en, :declarer))
            end
        end
    end
    isempty(rs) && return nothing
    out = _NamedPart[]
    for (r, d) in zip(rs, by)
        any(x -> x.m === r.m && x.u === r.u, out) && continue
        roots = unique(Module[_package_root(M) for M in (r.m.module, r.u.module, d) if M isa Module])
        any(P -> _saw_all(P, roots), roots) || push!(out, r)
    end
    isempty(out) && return nothing
    if STRICT[]
        @error "strict mode: packages loaded together hide a type that a method names (traits §6.3):\n  " * _named_parts_text(out)
        return nothing
    end
    return _warn_named_parts(out)
end

# whether the package `P` was built with every other of `roots` loaded: its build has said it
function _saw_all(P::Module, roots::Vector{Module})
    length(roots) == 1 && return true
    path = get(Base.pkgorigins, Base.PkgId(P), nothing)
    path = path === nothing ? nothing : path.cachepath
    path === nothing && return false
    needed = try Base.parse_cache_header(path)[3] catch; return false end     # `PkgId => build` of each package loaded there
    return all(Q -> Q === P || any(p -> p.first == Base.PkgId(Q), needed), roots)
end
_named_parts_load_hook!(pkg = nothing) =
    (isempty(_NAMED_IMAGE_METHODS) && Int(ccall(:jl_activated_memberships_count, Csize_t, ())) <= _NAMED_CURSOR[]) ? nothing :
    (_runtime_site(_named_parts_at_load!); nothing)
