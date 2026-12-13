# Strict mode (traits §12.3; lowering §13; compiler §10.2; facts §11). Code compiled by facts is
# invalidated only by a change of code it depends on, a stakeholder's: a pirate that would win at a
# call that code compiled by facts makes is refused (`PirateError`) and does not exist, for any code.

const STRICT = Ref(false)

"""
    TraitWorld.strict!(on = true)

Turn strict mode on or off for this session (traits §12.3); `JULIA_TW_STRICT=1` turns it on at start.
"""
function strict!(on::Bool = true)
    STRICT[] = on
    on ? _validation_log_on!() : _validation_log_off!()
    ccall(:jl_set_strict_memberships, Cint, (Cint,), on)  # an ambiguity at a membership refused (§12.3)
    return nothing
end

"""A pirate's membership (traits §12.2), as `PirateError` names it: the trait, the member, the declaring module; and, where
the pair is made through a set the trait written joins (traits §12.1), the trait written."""
struct PirateMembership
    trait::Any
    member::Any
    mod::Module
    written::Any
end
PirateMembership(@nospecialize(trait), @nospecialize(member), mod::Module) = PirateMembership(trait, member, mod, nothing)

"""
    PirateError

Strict mode refused a method, or a membership by neither the trait's owner nor the type's (`method` is
then a `PirateMembership`), that would change code compiled by facts. For a method: it would win at a call that code compiled by facts makes (`sig`, in
`caller`), and its package owns neither the function nor a type in that signature (traits §11.3).
"""
struct PirateError <: Exception
    method::Union{Method,PirateMembership}
    definer::Any
    sig::Any
    caller::Any
    later::Bool          # found only after the definition: the method was deleted again
end

function _short(@nospecialize(x), n::Int = 80)
    t = sprint(show, x; context = :compact => true)
    return length(t) <= n ? t : first(t, n - 1) * "…"
end

# code by the name its user wrote (traits §11.3): a function by its module and name, a keyword body or a closure as
# its signature is written, the library's own code as such; never a generated name or a method instance
function _code_name(@nospecialize(ci))
    ci isa Core.CodeInstance || return "code compiled by facts"
    mi = CC.get_ci_mi(ci)
    m = mi.def
    m isa Method || return "top-level code in $(m)"
    m.module === (@__MODULE__) && return "the library's own code"
    return startswith(string(m.name), "#") ? "$(_written_method(m)) in $(m.module)" : "$(m.module).$(m.name)"
end

# the type an argument `::Type{T}` or `::Type{<:T}` of a membership's signature names (compiler §5.6)
function _sig_arg(@nospecialize(p))
    t = Base.unwrap_unionall(p)
    t = t isa DataType && !isempty(t.parameters) ? t.parameters[1] : t
    return t isa TypeVar ? t.ub : t
end

# a fact as a message names it: a call, or a non-membership that code relied on
function _fact_text(@nospecialize(sig))
    b = Base.unwrap_unionall(sig)
    if b isa DataType && length(b.parameters) == 3 && b.parameters[1] === typeof(Core.implements)
        return "the answer that `$(_short(_sig_arg(b.parameters[3]), 40))` is not a `$(_short(_sig_arg(b.parameters[2]), 40))`"
    end
    return "the call `$(_callform(sig))`"
end

function Base.showerror(io::IO, e::PirateError)
    m = e.method
    if m isa PirateMembership
        print(io, "PirateError: strict mode refuses the membership of `", _short(m.member, 40), "` in `", _short(m.trait, 40), "`")
        m.written === nothing ||
            print(io, ", made by `@implement ", _short(m.written, 40), "` (a set it joins: a declaration makes a pair for each)")
        print(io, ", declared by ", _owner_name(e.definer), ".\n  It would change ", _fact_text(e.sig),
              ", which code compiled by facts relies on (in `", _code_name(e.caller), "`).\n  ",
              _owner_name(e.definer), " owns neither the trait nor the type (a pirate's membership). ",
              "The trait's owner or the type's owner declares it, a foreign pair in the trait owner's package extension; ",
              "or name the declarer a joint owner (`@joint_owners`), or turn strict mode off (`TraitWorld.strict!(false)`).")
        e.later && print(io, "\n  (found after the declaration; the membership stays: a membership is not taken back)")
        return nothing
    end
    print(io, "PirateError: strict mode refuses `", _callform(m.sig),
          "`, defined by ", _owner_name(e.definer), ".\n  It would win at the call `", _callform(e.sig),
          "`, which code compiled by facts makes (in `", _code_name(e.caller), "`).\n  ")
    if _owner_only_owner(m.sig) === nothing
        print(io, _owner_name(e.definer), " owns neither the function nor a type in that signature (a pirate). ",
              "Define it where a type it is for is owned, name the definer a joint owner (`@joint_owners`), ")
    else
        # a method of another owner's owner-only function, whatever types it names (traits §12.2)
        print(io, "A pirate: ", _owner_only_what(m.sig), ".\n  ", _owner_only_fix(m.sig, e.definer), "; ")
    end
    print(io, "or turn strict mode off (`TraitWorld.strict!(false)`) to follow it as plain Julia does.")
    e.later && print(io, "\n  (found after the definition; the method was deleted again)")
end

# code compiled by facts: Julia's own owner, the facts policy bit in its flags (compiler §2.3)
_facts_code(ci::Core.CodeInstance) = ci.owner === nothing && (ci.flags & 0x20) != 0
# the deep class, which strict mode secures (facts §11.2): the G2 bit, set where the code and every
# callee it rests on, at any depth, rest on facts, bindings and memberships (compiler §3.2). Code
# outside the class could be ended by an unrelated load, and so could everything above it.
_deep(ci::Core.CodeInstance) = (ci.flags & 0x10) != 0

"Whether `definer` is a stakeholder of the signature `s`: it owns, or is a joint owner of, a part of it."
_stakeholder(@nospecialize(definer), @nospecialize(s)) = any(o -> owns(definer, o), sig_owners(s))

"Whether the new method `m` would be selected at `s`: it applies (at `isig`, its signature, or for a replay at a new member its signature with the member in the trait's place), and no current method beats it."
_would_win(m::Method, @nospecialize(s), world::UInt) = _would_win(m, m.sig, s, world)
function _would_win(m::Method, @nospecialize(isig), @nospecialize(s), world::UInt)
    s <: isig || return false
    ms = Base._methods_by_ftype(s, nothing, 1, world, false, Ref{UInt}(typemin(UInt)), Ref{UInt}(typemax(UInt)), Ptr{Int32}(C_NULL))
    (ms isa Vector && length(ms) == 1) || return true      # no method, or ambiguous already: m changes it
    cur = (ms[1]::Core.MethodMatch).method
    cur === m && return false
    return ccall(:jl_type_morespecific, Cint, (Any, Any), cur.sig, m.sig) == 0
end

_owned_or_julia(m::Method) = (d = owner(m.module); d === :Julia || owned_method(m))

"The first fact `(sig, caller)` of code compiled by facts at which `m` would win and `accept(sig)` holds, or `nothing`."
_winning_fact(m::Method, @nospecialize(accept)) = _winning_fact(m, m.sig, accept)
function _winning_fact(m::Method, @nospecialize(isig), @nospecialize(accept))
    world = Base.get_world_counter()
    seen = Set{Core.CodeInstance}()
    function check(@nospecialize(s), @nospecialize(caller))
        caller isa Core.CodeInstance && caller.max_world == typemax(UInt) || return nothing
        _deep(caller) || return nothing                      # outside the deep class: followed (facts §11.2)
        if _facts_code(caller)
            CC.is_fact_sig(s) || return nothing
            _would_win(m, isig, s, world) && accept(s) && return caller
            # a fact at a signature the new method covers only in part (an owner-only function's call at
            # an abstract signature, facts §3): it wins where it is selected on that part
            si = typeintersect(s, isig)
            return si !== Union{} && si != s && _would_win(m, isig, si, world) && accept(si) ? caller : nothing
        end
        caller in seen && return nothing
        si = typeintersect(s, isig)                          # plain code may call at an abstract signature
        (si !== Union{} && _would_win(m, isig, si, world) && accept(si)) || return nothing
        return _facts_dependent(caller, seen)
    end
    # 1. calls that dispatch to an existing method's specializations, where m would win
    ms = Base._methods_by_ftype(isig, nothing, -1, world, false, Ref{UInt}(typemin(UInt)), Ref{UInt}(typemax(UInt)), Ptr{Int32}(C_NULL))
    ms isa Vector || return nothing                          # too many to list: the check after decides
    for mm in ms
        old = (mm::Core.MethodMatch).method
        old === m && continue
        ccall(:jl_type_morespecific, Cint, (Any, Any), old.sig, m.sig) != 0 && continue
        for mi in _runtime_site(Base.specializations, old)     # Base's iterator: code outside the class (W-167)
            mi isa Core.MethodInstance && isdefined(mi, :backedges) || continue
            be = mi.backedges
            i = 1
            while i <= length(be)
                x = be[i]
                if x isa Type
                    i + 1 <= length(be) || break
                    s, caller = x, be[i+1]; i += 2
                else
                    s, caller = mi.specTypes, x; i += 1
                end
                t = check(s, caller)
                t === nothing || return (s, t)
            end
        end
    end
    # 2. calls that found no method: a gap the new method fills
    body = Base.unwrap_unionall(isig)
    if body isa DataType && !isempty(body.parameters)
        ft = body.parameters[1]
        tn = ft isa DataType ? ft.name : nothing
        be = getfield(Core.methodtable, :backedges)
        for i in 1:2:(length(be)::Int)-1
            isassigned(be, i) && be[i] === tn && isassigned(be, i + 1) || continue
            v = be[i+1]
            v isa Vector{Any} || continue
            for j in 1:2:length(v)-1
                t = check(v[j], v[j+1])
                t === nothing || return (v[j], t)
            end
        end
    end
    return nothing
end

"The first valid CodeInstance compiled by facts in the deep class that rests on `ci` through its callers' backedges, through code in the class, or `nothing`."
function _facts_dependent(ci::Core.CodeInstance, seen::Set{Core.CodeInstance})
    stack = Any[ci]
    while !isempty(stack)
        c = pop!(stack)::Core.CodeInstance
        c in seen && continue
        push!(seen, c)
        c.max_world == typemax(UInt) || continue
        _deep(c) || continue                                 # what rests on it is outside the class too
        _facts_code(c) && return c
        mi = CC.get_ci_mi(c)
        isdefined(mi, :backedges) || continue
        be = mi.backedges
        i = 1
        while i <= length(be)
            x = be[i]
            if x isa Type
                i + 1 <= length(be) || break
                y = be[i+1]; i += 2
            else
                y = x; i += 1
            end
            y isa Core.CodeInstance && !(y in seen) && push!(stack, y)
        end
    end
    return nothing
end

# the predicate "the definer holds no stake at the signature": one type, whatever the definer is (W-167)
struct _NoStake
    definer::Any
end
(a::_NoStake)(@nospecialize(s)) = !_stakeholder(a.definer, s)

"The fact `(sig, caller)` a pirate `m` would win at, by a definer that holds no stake there, or `nothing`."
function _strict_violation(m::Method)
    _owned_or_julia(m) && return nothing
    return _winning_fact(m, _NoStake(owner(m.module)))
end

# A package extension counts as its parent (traits §12.1), so its method for the parent's function is
# no pirate. One that would win at a fact of code compiled by facts and names no type of its triggers
# is the parent's change made late: followed, with a warning (traits §12.3).
function _warn_extension_method(m::Method)
    r = Base.moduleroot(m.module)
    _extension_parent(r) === nothing && return nothing
    trig = get(_EXT_TRIGGERS, r, nothing)
    (trig === nothing || isempty(trig)) && return nothing
    for o in sig_owners(m.sig)::Base.IdSet{Any}
        o isa Module && string(nameof(Base.moduleroot(o))) in trig && return nothing
    end
    hit = _winning_fact(m, s -> true)
    hit === nothing && return nothing
    _runtime_site() do
        @warn "strict mode: $(_callform(m.sig)) in the package extension $r names no type of its triggers ($(join(trig, ", "))) " *
              "and wins at $(_callform(hit[1])) in code compiled by facts. It is followed as its parent's change: that code is compiled again."
    end
    return nothing
end

# --- after the definition: Julia's own invalidation log, the check the walk could miss ----------

const _STRICT_LOG = Ref{Any}(nothing)
const _STRICT_MISSES = Any[]                 # (method, sig, code) found only after the definition
_strict_log_start!() = (_STRICT_LOG[] = ccall(:jl_debug_method_invalidation, Any, (Cint,), 1); nothing)
function _strict_log_stop!()
    log = _STRICT_LOG[]
    _STRICT_LOG[] = nothing
    ccall(:jl_debug_method_invalidation, Any, (Cint,), 0)
    return log
end

"From Julia's invalidation log of one definition or declaration: `(sig, code)`, a signature it changed that `definer` holds no stake in, and code compiled by facts that it ended; or `nothing`."
function _strict_log_hit(log::Vector, @nospecialize(definer))
    w = Base.get_world_counter()
    nonstake = nothing
    hit = nothing
    for (k, x) in enumerate(log)
        tag = k < length(log) ? log[k+1] : nothing
        direct = (x isa Core.MethodInstance && (tag == "jl_method_table_insert" || tag == "jl_membership_dispatch_walk")) || x isa Type
        if direct && nonstake === nothing
            S = x isa Core.MethodInstance ? x.specTypes : x
            _stakeholder(definer, S) || (nonstake = S)
        end
        if hit === nothing && x isa Core.MethodInstance && isdefined(x, :cache)
            ci = x.cache
            while true
                if _facts_code(ci) && _deep(ci) && ci.max_world < w && ci.max_world + 2 >= w
                    hit = ci; break
                end
                isdefined(ci, :next) || break
                ci = ci.next
            end
        end
    end
    return nonstake !== nothing && hit !== nothing ? (nonstake, hit) : nothing
end

function _strict_after!(m::Method)
    log = _strict_log_stop!()
    log isa Vector || return nothing
    _owned_or_julia(m) && return nothing
    definer = owner(m.module)
    v = _strict_log_hit(log, definer)
    if v !== nothing
        push!(_STRICT_MISSES, (m, v[1], v[2]))
        Base.delete_method(m)
        throw(PirateError(m, definer, v[1], v[2], true))
    end
    return nothing
end

# --- a pirate's membership (traits §12.2, §12.3): the method's rule ------------------------------

_implements_typename() = (typeof(Core.implements)::DataType).name
_is_membership_method(m::Method) =
    (b = Base.unwrap_unionall(m.sig); b isa DataType && length(b.parameters) == 3 && b.parameters[1] === typeof(Core.implements))

"The first `(sig, code)`: an absence edge that a membership's method at `msig` meets (compiler §5.6), held by code compiled by facts or by code it rests on; or `nothing`."
function _absence_fact(@nospecialize(msig))
    tn = _implements_typename()
    seen = Set{Core.CodeInstance}()
    be = getfield(Core.methodtable, :backedges)
    for i in 1:2:(length(be)::Int)-1
        isassigned(be, i) && be[i] === tn && isassigned(be, i + 1) || continue
        v = be[i+1]
        v isa Vector{Any} || continue
        for j in 1:2:length(v)-1
            s, caller = v[j], v[j+1]
            caller isa Core.CodeInstance && caller.max_world == typemax(UInt) || continue
            typeintersect(s, msig) === Union{} && continue
            c = _facts_dependent(caller, seen)
            c === nothing || return (s, c)
        end
    end
    return nothing
end

"""
The fact `(sig, code)` of code compiled by facts that a membership of `member` in `inst`, declared by
`mod`, would change, or `nothing`: an answer that the member is no member, or a call at which a
method at the trait would be selected at the member. `msig` is the membership's method signature.
"""
function _membership_violation(mod::Module, @nospecialize(member), @nospecialize(inst), @nospecialize(msig))
    definer = owner(mod)
    if msig isa Type
        v = _absence_fact(msig)
        v === nothing || return v
    end
    (member === nothing || inst === nothing) && return nothing
    # a redeclaration ends the entry in force for the same member and instance (compiler §4.3), and with it the code
    # that folded a positive answer through that entry's method
    v = _redeclared_fact(member, inst)
    v === nothing || return v
    rs = ccall(:jl_membership_replay_sigs, Any, (Any, Any), member, inst)::Vector{Any}
    for i in 1:2:length(rs)-1
        m = rs[i]::Method
        sig = rs[i+1]
        # where no one signature says what the membership adds, the walk replays the method at its own signature
        # (compiler §5.5), and so does the check
        v = _winning_fact(m, sig isa Type ? sig : m.sig, _NoStake(definer))
        v === nothing || return v
    end
    return nothing
end

# the fact `(sig, code)` of code compiled by facts that rests on an entry a declaration of `member` in `inst` ends
function _redeclared_fact(@nospecialize(member), @nospecialize(inst))
    home = Base.unwrap_unionall(member)
    home isa DataType || return nothing
    setname = (Base.unwrap_unionall(inst)::DataType).name
    seen = Set{Core.CodeInstance}()
    for en in home.name.memberships
        (getfield(en, :set) === setname && getfield(en, :max_world) == typemax(UInt) &&
         getfield(en, :member) == member && getfield(en, :instance) == inst) || continue
        m = getfield(en, :method)
        m isa Method || continue
        for mi in _runtime_site(Base.specializations, m)
            mi isa Core.MethodInstance && isdefined(mi, :backedges) || continue
            for x in mi.backedges
                x isa Core.CodeInstance || continue
                c = _facts_dependent(x, seen)
                c === nothing || return (m.sig, c)
            end
        end
    end
    return nothing
end

"""
Declare a pirate's membership under strict mode (traits §12.3), by the method's rule: refused, with
`PirateError`, where it would change code compiled by facts; declared otherwise, with the warning.
The invalidation log of the declaration is read after it, as after a method's definition: what it
finds (`_STRICT_MISSES`) is undone as a method's is, the membership taken back, and refused.
"""
function _declare_pirate!(@nospecialize(member), @nospecialize(inst), mod::Module, @nospecialize(by),
                          receiver::Symbol, @nospecialize(X))
    definer = owner(mod)
    # the pair refused: the one written, or the first a set it joins makes (traits §12.1)
    pm = if owns(definer, _type_owner(bare(X))) || owns(definer, _type_owner(member))
        jp = _pirate_joined_pairs(mod, X, member)
        isempty(jp) ? PirateMembership(bare(X), member, mod) : PirateMembership(jp[1][2], jp[1][1], mod, bare(X))
    else
        PirateMembership(bare(X), member, mod)
    end
    msig = ccall(:jl_membership_method_sig, Any, (Any, Any), member, inst)
    v = _membership_violation(mod, member, inst, msig)
    v === nothing || throw(PirateError(pm, definer, v[1], v[2], false))
    _strict_log_start!()
    en = try
        _declare!(member, inst, mod, by, receiver)
    catch
        _strict_log_stop!()
        rethrow()
    end
    log = _strict_log_stop!()
    _warn_pirate_membership(_pirate_membership_text(mod, X, member))
    v = log isa Vector ? _strict_log_hit(log, definer) : nothing
    if v !== nothing
        # the miss is undone as a method's is: the membership taken back (traits §5.13), then refused
        push!(_STRICT_MISSES, (pm, v[1], v[2]))
        ccall(:jl_delete_membership, Cvoid, (Any, Any, Any), member, inst, mod)
        _forget_membership!(X, member, inst)
        throw(PirateError(pm, definer, v[1], v[2], true))
    end
    return en
end

# an image's membership by neither owner: the member and the instance from its method's signature
# (compiler §5.6), as the declaration named them: for a family `S{T} where T` and the instance in `T`
# (`Tuple{…, Type{X{T}}, Type{S{T}}} where T`); for an abstract member `A`, whose signature takes
# `Type{S} where S<:A`, the pattern `A` over the signature's other variables
function _image_membership(m::Method)
    sig = m.sig
    b = Base.unwrap_unionall(sig)::DataType
    px = (b.parameters[2]::DataType).parameters[1]
    pm = (b.parameters[3]::DataType).parameters[1]
    sig isa DataType && return (pm, px)
    vars = TypeVar[]
    s = sig
    while s isa UnionAll
        s.var === pm || push!(vars, s.var)
        s = s.body
    end
    # `UnionAll` keeps a variable only where the body names it
    wrap(@nospecialize(t)) = foldr((v, acc) -> UnionAll(v, acc), vars; init = t)
    member = pm isa TypeVar ? wrap(getfield(pm, :ub)) : wrap(pm)
    return (member, px)
end
function _membership_method_pirate(m::Method)
    b = Base.unwrap_unionall(m.sig)::DataType
    definer = owner(m.module)
    X = bare(_sig_arg(b.parameters[2]))
    owns(definer, _type_owner(X)) || owns(definer, _type_owner(_sig_arg(b.parameters[3]))) || return true
    # a pair made through a set the trait joins (traits §12.1), its holding asked in the world before the membership's;
    # an image's method not yet activated is asked by the image hook's own path (`_image_joined_pirate`)
    pw = m.primary_world
    (pw == typemax(UInt) || pw <= 1) && return false
    return !isempty(_pirate_joined_pairs(m.module, X, _image_membership(m)[1], pw - 1))
end

# The pirate's pair a membership's method makes, as `PirateMembership` names it: the pair written, or the first pair made
# through a set its set joins (traits §12.1), its holding asked in the world before the method's
function _membership_method_pm(m::Method)
    b = Base.unwrap_unionall(m.sig)::DataType
    X = _sig_arg(b.parameters[2]); S = _sig_arg(b.parameters[3])
    definer = owner(m.module)
    pw = m.primary_world
    if (owns(definer, _type_owner(bare(X))) || owns(definer, _type_owner(S))) && pw != typemax(UInt) && pw > 1
        jp = _pirate_joined_pairs(m.module, bare(X), _image_membership(m)[1], pw - 1)
        isempty(jp) || return PirateMembership(jp[1][2], jp[1][1], m.module, bare(X))
    end
    return PirateMembership(X, S, m.module)
end

"Strict mode's part of the definition hook: before the method is visible, the walk; after, the log."
function _strict_on_definition(m::Method, after::Bool)
    STRICT[] || return nothing
    if !after
        v = _strict_violation(m)
        v === nothing || throw(PirateError(m, owner(m.module), v[1], v[2], false))
        _warn_extension_method(m)
        _strict_log_start!()
    else
        _strict_after!(m)
    end
    return nothing
end

"Strict mode's part of the image hook: the image's methods that would win at a fact, left inactive."
# The sets each set of an image joins by the image's own set-in-set memberships, which are not in force while its hook
# runs (compiler §9): set type name => the sets' wrappers, from the image's membership methods whose member is a set.
function _image_set_supers(ms::Vector{Any})
    sup = IdDict{Any,Vector{Any}}()
    for m in ms
        (m isa Method && _is_membership_method(m)) || continue
        b = Base.unwrap_unionall(m.sig)::DataType
        S = Base.unwrap_unionall(_sig_arg(b.parameters[3]))
        X = Base.unwrap_unionall(_sig_arg(b.parameters[2]))
        (S isa DataType && X isa DataType && istrait(S.name.wrapper)) || continue
        push!(get!(() -> Any[], sup, S.name), X.name.wrapper)
    end
    return sup
end

# For an image's membership by the owner of its set but not of its member: the first set the set joins (by the entries in
# force and by the image's own) whose pair with the member neither side's owner declares and that does not hold already
# (traits §12.1); `nothing` where there is none.
function _image_joined_pirate(m::Method, sup::IdDict{Any,Vector{Any}})
    b = Base.unwrap_unionall(m.sig)::DataType
    definer = owner(m.module)
    X = bare(_sig_arg(b.parameters[2]))
    member = _image_membership(m)[1]
    owns(definer, _type_owner(member)) && return nothing
    seen = Core.TypeName[]
    todo = Any[X]
    while !isempty(todo)
        Y = pop!(todo)
        tn = (Base.unwrap_unionall(Y)::DataType).name
        _in_names(seen, tn) && continue
        push!(seen, tn)
        for Z in _sets_joined(Y)
            Z === Y || push!(todo, Z)
        end
        for Z in get(sup, tn, Any[])
            push!(todo, Z)
        end
        Y === X && continue
        owns(definer, _type_owner(Y)) && continue
        _holds_already(member, Y) && continue
        return Y
    end
    return nothing
end

function _strict_image_refusals(ms::Vector{Any})
    STRICT[] || return Any[]
    out = Any[]
    sup = nothing
    for m in ms
        m isa Method || continue
        if _is_membership_method(m)
            # an image's membership (compiler §5.6): a pirate's that would change code compiled by facts
            # is refused; the runtime refuses the entry whose method stays inactive (compiler §9). A pair it makes
            # through a set its set joins is asked too (traits §12.1)
            b = Base.unwrap_unionall(m.sig)::DataType
            if _membership_method_pirate(m)
                member, inst = _image_membership(m)
                v = _membership_violation(m.module, member, inst, m.sig)
                pm = PirateMembership(_sig_arg(b.parameters[2]), _sig_arg(b.parameters[3]), m.module)
            else
                sup === nothing && (sup = _image_set_supers(ms))
                Y = _image_joined_pirate(m, sup)
                Y === nothing && continue
                member = _image_membership(m)[1]
                v = _membership_violation(m.module, member, Y, ccall(:jl_membership_method_sig, Any, (Any, Any), member, Y))
                pm = PirateMembership(Y, member, m.module, _sig_arg(b.parameters[2]))
            end
            v === nothing && continue
            _runtime_site(() -> @error sprint(showerror, PirateError(pm, owner(m.module), v[1], v[2], false)) * "\n  (the image's membership is refused)")
            push!(out, m)
            continue
        end
        if _owned_or_julia(m)
            _warn_extension_method(m)        # an extension's method, its parent's change (traits §12.3)
            continue
        end
        v = _strict_violation(m)
        v === nothing && continue
        _runtime_site(() -> @error sprint(showerror, PirateError(m, owner(m.module), v[1], v[2], false)) * "\n  (the image's method is left inactive)")
        push!(out, m)
    end
    return out
end

# --- after an image's load: the edges that failed validation (compiler §10.2) -------------------

const _VAL_LOG = Ref{Any}(nothing)
_validation_log_ref() = CC.ReinferUtils._jl_debug_method_invalidation
function _validation_log_on!()
    r = _validation_log_ref()
    cur = r[]
    (cur !== nothing && cur === _VAL_LOG[]) && return nothing
    cur === nothing || return nothing                     # another tool's record: left alone
    log = Any[]
    _VAL_LOG[] = log
    r[] = log
    return nothing
end
function _validation_log_off!()
    r = _validation_log_ref()
    r[] === _VAL_LOG[] && _VAL_LOG[] !== nothing && (r[] = nothing)
    _VAL_LOG[] = nothing
    return nothing
end

"A pirate loaded before a package image, which breaks a fact of the image's code compiled by facts."
struct PirateAtLoadError <: Exception
    method::Method
    definer::Any
    sig::Any
    code::Core.CodeInstance
end
function Base.showerror(io::IO, e::PirateAtLoadError)
    print(io, "PirateError: `", e.method.name, "(",
          join((_short(t, 40) for t in (Base.unwrap_unionall(e.method.sig)::DataType).parameters[2:end]), ", "),
          ")`, defined by ", _owner_name(e.definer), " before a package image was loaded, wins at its fact `",
          _callform(e.sig), "` in `", _code_name(e.code), "`.\n  It came first, so strict mode cannot refuse it: ",
          "the image's code is compiled again with it. Load the package before the pirate.")
end

function _load_pirates(log::Vector{Any})
    out = PirateAtLoadError[]
    world = Base.get_world_counter()
    seen = Set{Any}()
    for k in 2:length(log)
        tag = log[k]
        (tag isa String && tag == "insert_backedges_callee" && k + 1 <= length(log)) || continue
        edge, ci = log[k-1], log[k+1]
        ci isa Core.CodeInstance && _facts_code(ci) && _deep(ci) || continue
        s = edge isa Core.MethodInstance ? edge.specTypes : edge isa Type ? edge : continue
        ms = Base._methods_by_ftype(s, nothing, 1, world, false, Ref{UInt}(typemin(UInt)), Ref{UInt}(typemax(UInt)), Ptr{Int32}(C_NULL))
        (ms isa Vector && length(ms) == 1) || continue
        m = (ms[1]::Core.MethodMatch).method
        (m, s) in seen && continue
        push!(seen, (m, s))
        _owned_or_julia(m) && continue
        d = owner(m.module)
        _stakeholder(d, s) && continue
        push!(out, PirateAtLoadError(m, d, s, ci))
    end
    return out
end

const _LOAD_PIRATES = PirateAtLoadError[]

"The ambiguities that images' memberships met at their activation under strict mode, as reported (traits §12.3)."
const _LOAD_AMBIGUITIES = String[]

# The runtime collects them at activation in place of its warning; the report is strict mode's.
function _report_load_ambiguities!()
    msgs = ccall(:jl_take_activation_ambiguities, Any, ())
    msgs isa Vector{Any} || return nothing
    n = length(_LOAD_AMBIGUITIES)
    for m in msgs
        m isa String && push!(_LOAD_AMBIGUITIES, m)
    end
    length(_LOAD_AMBIGUITIES) > n || return nothing
    _runtime_site() do
        @error "strict mode: a package image's membership makes methods ambiguous with code loaded earlier:\n  " *
               join(_LOAD_AMBIGUITIES[n+1:end], "\n  ")
    end
    return nothing
end

"The checked calls of images' memberships that a method already in the session breaks, as reported (traits §12.3)."
const _LOAD_MEMBERSHIPS = String[]
const _STRICT_ENTRY_CURSOR = Ref(0)
# the checked calls of images' memberships at their loads: answered by the kept instance, inferred again
const _LOAD_CHECKS = [0, 0]

# Each checked call (traits §5.10) of each membership the images activated since the last load is
# inferred in the session's world. The image's check passed where it was built; a method the session
# held before the load can serve the call here with a result outside the declared one. The method came
# first, so it is reported, not refused.
function _report_load_memberships!()
    n = Int(ccall(:jl_activated_memberships_count, Csize_t, ()))
    from = _STRICT_ENTRY_CURSOR[] + 1
    n < from && return nothing
    list = ccall(:jl_activated_memberships, Any, ())::Core.SimpleVector
    _STRICT_ENTRY_CURSOR[] = length(list)
    _sync_image_records!()
    new = Any[]                                   # the members with a membership activated since
    for i in from:length(list)
        en = list[i]
        getfield(en, :max_world, :acquire) == typemax(UInt64) || continue
        S = getfield(en, :member)
        isconcretetype(S) && push!(new, S)
    end
    isempty(new) && return nothing
    world = Base.get_world_counter()
    msgs = String[]
    for recs in _CHECKED_LISTS, r in recs
        r = r::_CheckedResult
        _in_by_identity(r.member, new) || continue
        declared = _declared_result(r)
        declared === nothing && continue
        sig = r.sig::DataType
        # the check's instance, kept by the image with its edges and validated at the load (traits §5.10): where it
        # survived, its result answers; only an instance that failed validation is inferred again
        rt = _runtime_site(_kept_check_result, sig, world)    # it reads any CodeInstance: a run-time site by intent (W-167)
        if rt !== nothing && rt <: declared
            _LOAD_CHECKS[1] += 1
            continue
        end
        _LOAD_CHECKS[2] += 1
        rt = try Base.infer_return_type(r.op.f, Tuple{sig.parameters[2:end]...}; world) catch; Any end
        rt <: declared && continue
        cur = _current_method(sig, world)
        by = cur === nothing ? "no one method serves the call" :
             "the call is served by $(cur), defined by $(_owner_name(owner(cur.module)))"
        push!(msgs, "`$(nameof(r.op.f))` at $(r.member), a member of $(r.trait) by a package image, infers its result as " *
                    "$rt, outside the declared $declared ($by).")
    end
    isempty(msgs) && return nothing
    _runtime_site() do
        @error "strict mode: a package image's membership fails its check in this session:\n  " * join(msgs, "\n  ") *
               "\n  A method the session held before the image's load decides the result. It came first, so strict " *
               "mode cannot refuse it: load the package before it."
    end
    append!(_LOAD_MEMBERSHIPS, msgs)
    return nothing
end

# The result of the check's instance at the call `sig`, where a valid one is cached in `world` (an image's, that its
# load validated, or the session's): `nothing` where none is, or where the call has no one method
function _kept_check_result(@nospecialize(sig), world::UInt)
    ms = Base._methods_by_ftype(sig, 1, world)
    (ms isa Vector && length(ms) == 1) || return nothing
    mm = ms[1]::Core.MethodMatch
    # the runtime's lookup itself (Base's `specialize_method` wraps it): no edge out of the deep class (W-167)
    mi = ccall(:jl_specializations_get_linfo, Ref{Core.MethodInstance}, (Any, Any, Any), mm.method, mm.spec_types, mm.sparams)
    ci = isdefined(mi, :cache) ? mi.cache : nothing
    while ci isa Core.CodeInstance
        ci.owner === nothing && ci.min_world <= world <= ci.max_world && return ci.rettype
        ci = isdefined(ci, :next) ? ci.next : nothing
    end
    return nothing
end

"After a package load, in strict mode: the report of the edges that failed validation, with the winning method."
function _strict_at_load!(_pkg = nothing)
    STRICT[] || return nothing
    ccall(:jl_generating_output, Cint, ()) == 0 || return nothing
    _report_load_ambiguities!()
    try
        _report_load_memberships!()
    catch err
        _runtime_site(() -> @warn "TraitWorld: strict mode's inference of an image's memberships failed" exception = err)
    end
    log = _VAL_LOG[]
    if log isa Vector{Any} && _validation_log_ref()[] === log
        isempty(log) && return nothing
        entries = copy(log)
        empty!(log)
        es = _load_pirates(entries)
        isempty(es) || _runtime_site() do
            @error "strict mode: pirates loaded before a package image change its code compiled by facts:\n  " *
                   join(sprint.(showerror, es), "\n  ")
        end
        append!(_LOAD_PIRATES, es)
    else
        _validation_log_on!()
    end
    return nothing
end

# --- deletions (compiler §10.2) ---------------------------------------------------------------

"""
The deletion hook (compiler §10.2): strict mode's check, then the method's forwarders. Deleting a pirate that
code compiled by facts dispatches to is refused; an owned method's deletion is its owner's change. A method
at the kept forms takes its forwarders with it (compiler §6.3, traits §7.8); a declaration's mark, its membership
(traits §5.13).
"""
function _deletion_hook(m::Method)
    _strict_deletion_check(m)
    _delete_forwarders(m)
    _delete_marked_membership(m)
    return nothing
end

"""
The forwarders of `m`, a method as written at the kept forms (compiler §6.3): the methods its definition entered
after it, of the same function, at the same definition (file and line) and arity, marked as forwarders.
"""
function _forwarders_of(m::Method)
    out = Method[]
    _is_forwarder(m) && return out
    ft = Base.unwrap_unionall(m.sig).parameters[1]
    ft isa Type || return out
    ms = Base._methods_by_ftype(Tuple{ft, Vararg{Any}}, -1, Base.get_world_counter())
    ms isa Vector || return out
    for mm in ms
        f = (mm::Core.MethodMatch).method
        f === m && continue
        (f.file === m.file && f.line == m.line && f.nargs == m.nargs && f.module === m.module) || continue
        _is_forwarder(f) && push!(out, f)
    end
    return out
end

_delete_forwarders(m::Method) = foreach(Base.delete_method, _forwarders_of(m))

function _strict_deletion_check(m::Method)
    STRICT[] || return nothing
    _owned_or_julia(m) && return nothing                 # an owner's change
    world = Base.get_world_counter()
    for mi in _runtime_site(Base.specializations, m)
        mi isa Core.MethodInstance && isdefined(mi, :backedges) || continue
        seen = Set{Core.CodeInstance}()
        for x in mi.backedges
            x isa Core.CodeInstance || continue
            c = _facts_dependent(x, seen)
            c === nothing && continue
            throw(PirateError(m, owner(m.module), mi.specTypes, c, false))
        end
    end
    return nothing
end

function _strict_init!()
    STRICT[] = get(ENV, "JULIA_TW_STRICT", "0") == "1"
    STRICT[] && _validation_log_on!()
    STRICT[] && ccall(:jl_set_strict_memberships, Cint, (Cint,), 1)
    push!(Base.package_callbacks, _strict_at_load!)
    return nothing
end
