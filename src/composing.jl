# Where packages meet (the design of fully typed packages, rules 3, 17 and 19; traits §14.4).
# - Rule 19, the second net: a package's precompile checks, at its own types, the checked packages' code its methods and
#   memberships change: an entry that rests on Julia's undeclared function at a variable of its own (rule 14's residual),
#   where the package adds a method of that function at its types; an entry whose code, followed into Julia's, tests its
#   variable against an abstract type, where the package declares a type under it; and the methods at a checked
#   package's trait, at the package's member. Reported to the type's owner; refused where the package is in
#   `@enforce_fully_typed` (rule 1).
# - Rule 17: an ambiguity between two packages' methods, met when they are loaded together, is reported to the one who
#   loads them, who resolves it by defining the method (rule 3). A membership's is the runtime's report (compiler §5.4).

# --- rule 19: the residuals a checked module keeps ----------------------------------------------------------------------

# A residual (rule 14): `(entry::Method, f, pattern, what)`: the entry of a checked module whose code calls Julia's
# undeclared `f` at a type that holds one of its variables; `pattern` is that call with each stand-in a variable
# `V<k>` of the entry (`Tuple{typeof(similar), Vector{V1}} where V1`); `what` its text, or `nothing`: the pattern's.
# function => the residuals at it, from every checked module of the session and of the images loaded
const _RESIDUALS = IdDict{Any,Vector{Any}}()
# the package roots whose modules ran the package check: their residuals are registered
const _CHECKED_ROOTS = Base.IdSet{Module}()
# A type test met in Julia's code at an entry's variable (rule 7's listed test, traits §14.4): `(entry, isa, S, what, k)`,
# the tested abstract type `S` and the entry's variable `k`. Tested type => the residuals at it
const _TESTED = IdDict{Any,Vector{Any}}()

function _register_residuals!(root::Module, res::Vector{Any})
    push!(_CHECKED_ROOTS, root)
    for r in res
        f = getfield(r, 2)
        if nfields(r) == 5 && f === isa
            v = get!(Vector{Any}, _TESTED, getfield(r, 3))
            _listed(v, r, 5) || push!(v, r)
            continue
        end
        f isa Function || continue           # a constructor's residual: no other package adds a method of it
        v = get!(Vector{Any}, _RESIDUALS, f)
        _listed(v, r, 3) || push!(v, r)
    end
    return nothing
end
# whether the entry has a residual of the same `k`-th part in `v` (each residual's type is its own, as its function's is: read by `getfield`,
# in no closure, so that a load compiles nothing for it)
function _listed(v::Vector{Any}, @nospecialize(r), k::Int)
    for x in v
        getfield(x, 1) === getfield(r, 1) && getfield(x, k) == getfield(r, k) && return true
    end
    return false
end

# At a checked module's end: its residuals, registered for this session and kept in the package's image as a binding of
# its root module (`__tw_residuals__`, as `__tw_joint_owners__`), which marks the package as checked
function _record_residuals!(M::Module, res::Vector{Any})
    root = _package_root(M)
    try
        Base.invokelatest(isdefinedglobal, root, :__tw_residuals__) || Core.eval(root, :(const __tw_residuals__ = Any[]))
        v = Base.invokelatest(getglobal, root, :__tw_residuals__)
        v isa Vector{Any} && append!(v, res)
    catch
        # a module whose package has ended (a check after the load): the session keeps its residuals alone
    end
    _register_residuals!(root, res)
    return nothing
end

# After a package's load (`Base.package_callbacks`): a checked package's residuals, from its image
function _residuals_at_load!(pkg = nothing)
    pkg isa Base.PkgId || return nothing
    m = get(Base.loaded_modules, pkg, nothing)
    m isa Module || return nothing
    m in _CHECKED_ROOTS && return nothing
    Base.invokelatest(isdefinedglobal, m, :__tw_residuals__) || return nothing
    v = Base.invokelatest(getglobal, m, :__tw_residuals__)
    v isa Vector{Any} && _register_residuals!(m, v)
    return nothing
end

_checked_package(m::Module) = (r = _package_root(m); r in _CHECKED_ROOTS || _module_mode(m) != 0)

# --- rule 19: the memberships a package declares in a checked package's trait --------------------------------------------

# (module, trait instance, member): declared while a package precompiles, checked at the module's end
const _NET_MEMBERSHIPS = Any[]

function _net_membership!(mod::Module, @nospecialize(inst), @nospecialize(S))
    _net_on() || return nothing
    (S isa DataType && isconcretetype(S)) || return nothing
    push!(_NET_MEMBERSHIPS, (mod, inst, S))
    return nothing
end

_net_on() = ccall(:jl_generating_output, Cint, ()) == 1 && get(ENV, "JULIA_TW_SECOND_NET", "1") != "0"

# --- rule 19: the check -----------------------------------------------------------------------------------------------

"""
    AddedBehaviour

What the second net (rule 19) found: a checked package's entry (`entry`), at the signature `sig` that the checking
package's types give it, has the faults `faults`. `by` is the checking package's method or membership that reaches the
entry there; `via`, how: rule 14's residual the entry rests on (the call of Julia's undeclared function at its own
variable), or the membership.
"""
struct AddedBehaviour
    by::String
    method::Union{Method,Nothing}
    entry::Method
    sig::Any
    via::String
    faults::Vector{StandInFault}
end

function Base.show(io::IO, ::MIME"text/plain", a::AddedBehaviour)
    print(io, a.by, "\n    reaches ", _owner_name(_package_root(a.entry.module)), "'s ", _callform(a.sig), " (",
          a.entry.name, " at ", basename(string(a.entry.file)), ":", a.entry.line, ")\n    ", a.via)
    for f in a.faults
        print(io, "\n    - ", f.what)
    end
end

# whether the signature names a type of the package `root` (its own types: rule 19 checks there)
function _names_own_type(@nospecialize(T), root::Module, depth::Int = 0)
    depth > 8 && return false
    # (the depth counts nested types, not the signature's variables or a union's members)
    T isa UnionAll && return _names_own_type(T.var.ub, root, depth) || _names_own_type(T.body, root, depth)
    T isa Union && return _names_own_type(T.a, root, depth) || _names_own_type(T.b, root, depth)
    T isa TypeVar && return _names_own_type(_upper(T), root, depth + 1)
    T isa DataType || return false
    _within_module(T.name.module, root) && !istrait(T) && return true
    return any(p -> _names_own_type(p, root, depth + 1), T.parameters)
end

# the variables of a residual's pattern, outermost first, each its entry's variable number (`V<k>`)
function _pattern_ks(@nospecialize(pat))
    ks = Int[]
    while pat isa UnionAll
        n = string(pat.var.name)
        push!(ks, startswith(n, "V") ? something(tryparse(Int, n[2:end]), 0) : 0)
        pat = pat.body
    end
    return ks
end

# The entries a method `pm` of the package at `root` reaches through a residual: each entry at the signature `pm`'s
# types give its variables
function _residual_items!(items, pm::Method, root::Module, world::UInt)
    u = Base.unwrap_unionall(pm.sig)
    (u isa DataType && !isempty(u.parameters)) || return
    F = u.parameters[1]
    (F isa DataType && isdefined(F, :instance)) || return
    recs = get(_RESIDUALS, F.instance, nothing)
    recs === nothing && return
    for r in recs
        (entry, f, pat, what) = r
        ks = _pattern_ks(pat)
        res = try ccall(:jl_type_intersection_with_env, Any, (Any, Any), pm.sig, pat)::Core.SimpleVector catch; continue end
        res[1] === Union{} && continue
        env = res[2]::Core.SimpleVector
        overrides = Dict{Int,Any}()
        # (a residual at an abstract type that is no set has no variable: the method's own types answer the call there,
        # and the entry is checked at its own signature, with the method in force)
        own = isempty(ks)
        for (i, k) in enumerate(ks)
            i <= length(env) || break
            v = env[i]
            (k > 0 && v isa Type && !(v isa TypeVar) && !Base.has_free_typevars(v)) || continue
            overrides[k] = v
            own |= _names_own_type(v, root)
        end
        own || continue
        cs = check_signature(entry; overrides, counts = @static _BOUNDS_COMPILED ? Bounds.use_bounds() : false)
        cs.sig === nothing && continue
        any(it -> it[2] === entry && it[3].sig == cs.sig, items) && continue
        push!(items, (string("the method ", _callform(pm.sig), " (", basename(string(pm.file)), ":", pm.line, ")"), entry, cs,
                      string("which rests on ", what === nothing ? replace(string("Julia's `", f, "` at ", _callform(Base.unwrap_unionall(pat))), r"\bV\d+\b" => "…") :
                                                replace(what, r"Opaque\{\d+\}" => "…"), ": a call of Julia's undeclared `", nameof(f), "` at ",
                             isempty(ks) ? "an abstract type that is no set" : "a variable of its own",
                             " (rule 14's residual), here at your type, where your method answers it"), pm))
    end
    return
end

# The entries a type `T` the package at `root` declares reaches: each entry of another checked package whose code, followed
# into Julia's, tests its variable against an abstract type `T` is under. Checked at `T`, which takes the branch the
# stand-in did not
function _tested_items!(items, @nospecialize(T), root::Module)
    for (S, recs) in _TESTED
        T <: S || continue
        for (entry, _, _, what, k) in recs
            _package_root(entry.module) === root && continue
            cs = try check_signature(entry; overrides = Dict{Int,Any}(k => T)) catch; continue end
            cs.sig === nothing && continue
            any(it -> it[2] === entry && it[3].sig == cs.sig, items) && continue
            push!(items, (string("the type `", T, " <: ", S, "`"), entry, cs,
                          string("which rests on ", replace(what, r"Opaque\{\d+\}" => "…"), ": a type test in Julia's code at a ",
                                 "variable of its own (a residual), here at your type, which takes the branch the check did not"), nothing))
        end
    end
    return
end

# the concrete types a module declares: rule 19's trigger at a tested type
function _declared_types(M::Module)
    out = Any[]
    for nm in names(M; all = true)
        Base.invokelatest(isdefinedglobal, M, nm) || continue
        T = try Base.invokelatest(getglobal, M, nm) catch; continue end
        (T isa DataType && isconcretetype(T) && parentmodule(T) === M) && push!(out, T)
    end
    return out
end

# The entries a membership `S` of the trait instance `inst` reaches: the methods at a checked package's trait, at `S`
# (the compile requests of traits §16)
function _membership_items!(items, @nospecialize(inst), @nospecialize(S), world::UInt)
    for (T, bit) in ahead_requests(inst, S)
        bit == 0 && continue                 # an operation's method at S: the member's own, the membership's check
        mm = Base._methods_by_ftype(T, 1, world)
        (mm isa Vector && length(mm) == 1) || continue
        qm = (mm[1]::Core.MethodMatch).method
        _checked_package(qm.module) || continue
        any(it -> it[2] === qm && it[3].sig == T, items) && continue
        push!(items, (string("the membership `@implement ", bare(inst), " ", S, "`"), qm,
                      CheckSignature(qm, T, StandInVar[], String[]),
                      string("a method at the trait ", bare(inst), ", here at your member"), nothing))
    end
    return
end

"""
    check_added_behaviour(M::Module) -> Vector{AddedBehaviour}

Rule 19, the second net: the checked packages' code that `M`'s methods and memberships change, checked at `M`'s types.
- Each method `M` defines of another package's function, at a type of `M`'s package, that answers a call a checked
  package's entry makes at a variable of its own (rule 14's residual: Julia's undeclared function, `similar(v)` at
  `v::Vector{T}`): the entry, checked at the signature `M`'s types give that variable.
- Each membership `M` declared in this session (while its package precompiles) in a checked package's trait: the
  methods at the trait, checked at the member.
- Each concrete type `M` declares under an abstract type that a checked package's entry tests its variable against, in
  Julia's code (`x isa Number` in Base's code at the entry's variable): the entry, checked at that type.
Each is the closed check of a package at that signature, with the entry's own module as the owner of its code; a
finding is an entry with a "no method" its owner answers for, or a call a closed build refuses. Run at the end of each
module of a package that precompiles; `JULIA_TW_SECOND_NET=0` turns it off.
"""
function check_added_behaviour(M::Module; memberships::Vector{Any} = Any[])
    world = Base.get_world_counter()
    root = _package_root(M)
    items = Any[]          # (by, entry, CheckSignature, via, method or nothing)
    for (f, _) in _RESIDUALS
        for pm in Base.methods(f)
            pm.module === M || continue
            _names_own_type(pm.sig, root) || continue
            _residual_items!(items, pm, root, world)
        end
    end
    for (_, inst, S) in memberships
        _membership_items!(items, inst, S, world)
    end
    if !isempty(_TESTED)
        for T in _declared_types(M)
            _tested_items!(items, T, root)
        end
    end
    out = AddedBehaviour[]
    isempty(items) && return out
    # each item the closed check of a package at its signature (`fully_typed_by_type(…; package = true)`): the entry's
    # module is the program's own code there, so a "no method" its owner answers for is refused or reported
    for it in items
        sig = it[3].sig
        # (a variable the package's types leave open is at its stand-in, whose memberships only the bounds check assumes)
        @static if _BOUNDS_COMPILED
            if Bounds.use_bounds() && ccall(:jl_has_standin_type, Cint, (Any, Cint), sig, 0) != 0
                fs = StandInFault[StandInFault(0, x.kind, string(x.what, " (", basename(string(x.file)), ":", x.line, ")"), "") for x in Bounds.faults_at(it[2], it[3])]
                isempty(fs) || push!(out, AddedBehaviour(it[1], it[5], it[2], sig, it[4], fs))
                continue
            end
        end
        r = try fully_typed_by_type(sig; package = true) catch err
            push!(out, AddedBehaviour(it[1], it[5], it[2], sig, it[4], [StandInFault(0, :note, string("the check failed: ", first(sprint(showerror, err), 300)), "")]))
            continue
        end
        fs = StandInFault[]
        for x in vcat(r.nomethods, r.nomethods_reported)
            push!(fs, StandInFault(0, :nomethod, string(x.call, " has no method (", basename(string(x.file)), ":", x.line, ")"), ""))
        end
        for x in r.refusals
            startswith(x, "no method") && continue        # the "no method"s above, as the verifier names them
            push!(fs, StandInFault(0, :refusal, x, ""))
        end
        isempty(fs) || push!(out, AddedBehaviour(it[1], it[5], it[2], sig, it[4], fs))
    end
    return out
end

"""
    AddedBehaviourError

Raised at the end of a module in `@enforce_fully_typed @trait_module` whose methods or memberships break a checked
package's code at the module's types (rule 19, the second net): the package's precompile fails.
"""
struct AddedBehaviourError <: Exception
    mod::Module
    found::Vector{AddedBehaviour}
end
function Base.showerror(io::IO, e::AddedBehaviourError)
    print(io, "AddedBehaviourError: ", _added_behaviour_text(e.mod, e.found))
end

function _added_behaviour_text(M::Module, found::Vector{AddedBehaviour})
    io = IOBuffer()
    print(io, "the second net (rule 19): ", M, " changes what a checked package's code runs at its types, and that code ",
          "is then not fully typed:")
    for a in found
        print(io, "\n  ")
        show(io, MIME"text/plain"(), a)
    end
    print(io, "\n  The type's owner can act: give the method the result the code expects, or leave the type out of that code. ",
          "The code's owner can declare the function it rests on, or take it through a trait's operation (rules 13, 14).")
    return String(take!(io))
end

# At a module's end, while its package precompiles: the second net, reported, or refused in enforce mode
function _second_net_at_end(M::Module)
    _net_on() || return nothing
    mine = Any[]
    j = 0
    for x in _NET_MEMBERSHIPS
        if x[1] === M
            push!(mine, x)
        else
            j += 1; _NET_MEMBERSHIPS[j] = x
        end
    end
    resize!(_NET_MEMBERSHIPS, j)
    (isempty(_RESIDUALS) && isempty(_TESTED) && isempty(mine)) && return nothing
    found = _outside_the_image() do
        t = time()
        r = check_added_behaviour(M; memberships = mine)
        haskey(ENV, "JULIA_TW_PACKAGE_CHECK") && println(stderr, "[second net] ", M, ": ", length(r), " found in ",
            round(time() - t; digits = 2), " s")
        r
    end
    isempty(found) && return nothing
    _module_mode(M) == 2 && throw(AddedBehaviourError(M, found))
    @warn _added_behaviour_text(M, found)
    return nothing
end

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
_residuals_load_hook!(pkg = nothing) = (_runtime_site(_residuals_at_load!, pkg); nothing)
_ambiguities_load_hook!(pkg = nothing) = (_runtime_site(_ambiguities_at_load!, pkg); nothing)
