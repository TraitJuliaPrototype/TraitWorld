# The package check (the design of fully typed packages, rules 1, 2, 7, 9, 13, 14, 16; its implementation plan §3.1,
# §3.4; traits §14.3; compiler §2.7). Every entry of a module is checked at its check signature, all of them in one
# closed check of a package: a set's members are not final there, an operation's call and a declared function's at an
# open value has its declared result, and the members the check assumes at its places are its input. The boundary pass,
# the library's hook on the check, judges where each call that takes an open value goes. The modes act on the report:
# `@enforce_fully_typed @trait_module` refuses at the module's end (the package's precompile fails, with every fault in
# one report); `@warn_not_fully_typed @trait_module` reports.

# --- the boundary pass (rules 13, 14, 16's half for arguments) ---------------------------------------------------------

"""
    BoundaryUse

A call in the checked module's own code that takes an open value (a value known by its set, a box, a stand-in, or a
type that holds one at any depth), with the boundary pass's verdict: `:fault` (rule 13, 7, 14 or 16) or `:rests_on`
(rule 14's residual: a call of Base's undeclared function at a type that holds an open variable, until Base declares
it). `rule` is the rule it falls under.
"""
struct BoundaryUse
    rule::Int
    kind::Symbol
    what::String
    method::Method
    line::Int
    mi::Any
    standin::Int          # the stand-in it names, or 0
    call::Any             # Tuple{typeof(f), argument types…}: the call as the check met it (rule 19 reads a residual's)
end

mutable struct _BoundaryState
    root::Module
    strict_base::Bool       # rule 14's residual a fault too (Base's own audit)
    uses::Vector{BoundaryUse}
    seen::Set{Any}
end

# the hook the compiler calls at each known call that takes an open value (the check mode's `hook`, `CompileMode`; compiler §2.7)
struct _BoundaryHook
    st::_BoundaryState
end
(h::_BoundaryHook)(interp, @nospecialize(f), argtypes::Vector{Any}, sv) = (_boundary!(h.st, interp, f, argtypes, sv); nothing)
# and at a call the check resolved at an abstract type that is no set (compiler §2.7): the function's methods there
(h::_BoundaryHook)(interp, @nospecialize(f), argtypes::Vector{Any}, sv, kind::Symbol) =
    (kind === :abstract && _boundary_abstract!(h.st, interp, f, argtypes, sv); nothing)

# How an argument's type is open: `:set` (a value known by its trait: a set instance or an intersection, not a concrete
# member, or a box), `:standin` (a stand-in itself), `:holds` (a type that holds one at any depth), or `:none`
function _open_class(@nospecialize(a))
    a isa Core.TypeofVararg && (a = isdefined(a, :T) ? a.T : Any)
    T = CC.widenconst(a)
    T isa Type || return :none
    # a box is a concrete type: its calls are settled by Lemma O (the implementation plan §3.4); one that holds a
    # stand-in holds an open variable
    T isa DataType && T <: Core.Dynamic && return mentions_standin(T) ? :holds : :none
    _trait_of(T) !== nothing && return :set
    # a stand-in under a set (traits §14.1): a value known by its set, of one type the check does not name
    CC.standin_set(T) !== nothing && return :set
    is_standin(T) && return :standin
    (mentions_standin(T) || (!isconcretetype(T) && ccall(:jl_has_open_set, Cint, (Any,), T) != 0)) && return :holds
    return :none
end

# The library's machinery and Core's kept forms act on any member: the box's own API (`unwrap`, `like`, `withfields`,
# `compiled_for`, `Dynamic{X}(x)`) and the forwarders the library makes. A call of one is no call at the member's type.
function _trait_machinery(@nospecialize(f))
    o = f isa Type ? (u = Base.unwrap_unionall(f); u isa DataType ? u.name.module : nothing) :
        f isa Function ? parentmodule(typeof(f)) : nothing
    o === nothing && return false
    return o === Core && f isa Type ? (Base.unwrap_unionall(f)::DataType).name in _KEPT_NAMES :
           _within_module(o, @__MODULE__)
end

# each combination of the argument types over their unions, up to 64; `nothing` past that
function _combinations(ts::Vector{Any})
    comps = Any[t isa Union ? Base.uniontypes(t) : Any[t] for t in ts]
    prod(length, comps) > 64 && return nothing
    return Any[collect(c) for c in Iterators.product(comps...)]
end

# Rule 16's half for arguments: each combination of the call's argument types lies within one of the function's
# declared signatures (an operation's entries, or a declared function's). Returns the first combination outside
# every one, or nothing.
function _outside_declarations(@nospecialize(f), wts::Vector{Any}, isop::Bool)
    F = _callee_type(f)
    # the operations' entries of the sets an argument is known by (a set's value, a stand-in under a set), each read with
    # its `Self` positions (traits §10.6, §14.1: two values known only by the set, or a stand-in and another value, are no
    # call of a same-type operation); a parameter left free in an entry's signature taken from the argument's set
    ops = Any[]
    if isop
        es = Any[]
        for p in wts
            ccall(:jl_has_open_set, Cint, (Any,), p) != 0 && CC.operation_entries!(es, F, p, 0)
            X = CC.standin_set(p)
            X === nothing || CC.operation_entries!(es, F, X, 0)
        end
        for e in es
            e = e::Core.SimpleVector
            S = e[2]
            if S isa Type && Base.has_free_typevars(S)
                for p in wts
                    ccall(:jl_has_open_set, Cint, (Any,), p) != 0 || continue
                    S2 = try Base.rewrap_unionall(S, bare(p)) catch; S end
                    Base.has_free_typevars(S2) || (S = S2; break)
                end
            end
            push!(ops, Core.svec(e[1], S, e[3], e[4], length(e) >= 5 ? e[5] : 0))
        end
    end
    # (a function that is both an operation and a declared function, `convert`: `ConvertsTo{T}`'s operation and the
    # identity's declaration, traits §10.6; a call lies within one of either)
    sigs = Any[(e::Core.SimpleVector)[1] for e in _entries_at(F)]
    (isempty(ops) && isempty(sigs)) && return nothing
    combos = _combinations(wts)
    combos === nothing && return nothing
    # (loops, not closures: a closure capturing `tt` is a type of its own for each call's types, and the function it is
    # passed to would be compiled again for each; tools/closure_types)
    for c in combos
        tt = try Tuple{F, c...} catch; continue end
        _within_entries(ops, tt) && continue
        _within_sigs(sigs, tt) || return tt
    end
    return nothing
end
function _within_entries(ops::Vector{Any}, @nospecialize(tt))
    for e in ops
        r = try CC.operation_entry_result(e::Core.SimpleVector, tt) catch; nothing end
        r === nothing || return true
    end
    return false
end
function _within_sigs(sigs::Vector{Any}, @nospecialize(tt))
    for S in sigs
        (try tt <: S catch; false end) && return true
    end
    return false
end
# whether a narrowed branch of the variable `k` at the value `val` is among the jobs (a loop: `val` is a type)
function _has_job(jobs, k::Int, @nospecialize(val))
    for jb in jobs
        (jb[3] == k && isequal(jb[2], val)) && return true
    end
    return false
end

# whether a set an argument is known by (a set's value, or a stand-in under a set) has an operation's entry for the
# function of type `F` (compiler §4.1)
function _set_entries_at(@nospecialize(F), wts::Vector{Any})
    es = Any[]
    for p in wts
        if ccall(:jl_has_open_set, Cint, (Any,), p) != 0
            CC.operation_entries!(es, F, p, 0)
        else
            X = CC.standin_set(p)
            X === nothing || CC.operation_entries!(es, F, X, 0)
        end
        isempty(es) || return true
    end
    return false
end

# a use the boundary pass records (the call's types `tt` an argument, not captured by a local function: a closure that
# captures a type value is a type of its own for each value, compiled again for each; tools/closure_types)
_add_use!(st, m, line, mi, sk, @nospecialize(tt), rule, kind, what) = push!(st.uses, BoundaryUse(rule, kind, what, m, line, mi, sk, tt))

function _boundary!(st::_BoundaryState, interp, @nospecialize(f), argtypes::Vector{Any}, sv)
    sv isa CC.InferenceState || return
    mi = sv.linfo
    m = mi.def
    m isa Method || return
    return _boundary_at!(st, mi, m, sv, f, argtypes)
end
# the frame's line of the call: read from the frame being inferred, or given (the record's replay in shadow, W-192 FT-A3)
_line_at(sv::CC.InferenceState, m::Method) = _line(sv, m)
_line_at(line::Int, ::Method) = line
# the boundary pass at one call of the method `m`'s instance `mi`, `at` the frame being inferred or the call's line
function _boundary_at!(st::_BoundaryState, mi, m::Method, at, @nospecialize(f), argtypes::Vector{Any})
    # the module's own code (the owner rule, traits §14.1): Base's and other packages' code is theirs
    _within_module(m.module, st.root) || return
    (_is_trait_method(m) || _is_forwarder(m)) && return
    # a call with keywords is the call of the function it names
    args = argtypes
    if f === Core.kwcall && length(argtypes) >= 3
        g = CC.singleton_type(CC.widenconst(argtypes[3]))
        g === nothing && return
        f = g
        args = Any[argtypes[3], argtypes[4:end]...]
    end
    _trait_machinery(f) && return
    f === Base.kwerr && return                         # a keyword method's sorter reporting an unknown keyword
    classes = Symbol[_open_class(args[k]) for k in 2:length(args)]
    all(c -> c === :none, classes) && return
    line = _line_at(at, m)
    key = (m, line, f, Any[CC.widenconst(a) for a in args[2:end] if !(a isa Core.TypeofVararg)])
    key in st.seen && return
    push!(st.seen, key)
    any(a -> a isa Core.TypeofVararg, args) && return  # a splat: judged where its elements are passed on
    wts = Any[CC.widenconst(a) for a in args[2:end]]
    loc = string(m.name, " (", basename(string(m.file)), ":", line, ")")
    sk = 0
    for t in wts
        ks = standins_in(t)
        isempty(ks) || (sk = minimum(ks); break)
    end
    F = _callee_type(f)          # (a type called as a constructor: `Type{f}`, whose declared signatures are its own)
    tt = try Tuple{F, wts...} catch; nothing end
    callform = _callform(Tuple{F, wts...})
    # an operation of a trait the value is known by, a declared function: within one declared signature (rule 16). An
    # operation is a function with an entry in a set an argument is known by (a set's value, a stand-in under a set),
    # Base's sets' among them, whose functions are Base's and carry no binding flag
    isop = _is_operation_fn(F) || _set_entries_at(F, wts)
    if isop || _has_declared(F)
        bad = _outside_declarations(f, wts, isop)
        bad === nothing && return
        (isop || !_declared_in_part(f)) && return _add_use!(st, m, line, mi, sk, tt, 16, :fault, string(_callform(bad), " lies in no declared signature of `", nameof(f), "`",
            isop && any(w -> w isa UnionAll, wts) ? ": its values may come from two values of a trait with an open parameter, each of a type of its own; a method at the trait with its parameter (`f(c::X{T}) where {T}`) opens one value" : "",
            ", in ", loc))
        return
    end
    # an owner-only function (facts §3): no other package adds a method of it; the check follows it at the open type
    # (a constructor's function is its type's: `Type{S}`)
    CC.is_owner_only(f isa Type ? Type{f} : F) && return
    # a struct's constructor, or a store, that keeps the value in a slot typed by its trait; a declared field written
    for k in 2:length(args)
        classes[k-1] === :set || continue
        X = _trait_of(wts[k-1])
        X === nothing && (X = CC.standin_set(wts[k-1]))
        X === nothing && (X = wts[k-1] <: Core.Dynamic ? (wts[k-1]::DataType).parameters[1] : nothing)
        X === nothing && continue
        _stores_in_slot(f, args, k, X) && (classes[k-1] = :none; continue)
        if f isa Type
            S = Base.unwrap_unionall(f)
            if S isa DataType && isstructtype(S) && !isabstracttype(S) && k - 1 <= fieldcount(S)
                FT = fieldtype(S, k - 1)
                FT = _upper(FT)
                (FT isa Type && X <: FT) && (classes[k-1] = :none; continue)
            end
        end
        if (f === convert && k == 3) || (f === isa && k == 2)
            Y = _type_bound(args[f === convert ? 2 : 3])
            (Y !== nothing && istrait(Base.unwrap_unionall(Y)) && X <: Y) && (classes[k-1] = :none; continue)
        end
        if f === setproperty! && k == 2 && length(args) == 4 && args[3] isa CC.Const && args[3].val isa Symbol
            any(fd -> fd.name === args[3].val && !fd.isconst, (fd for (c, _) in _contracts_of(X) for fd in c.fields)) &&
                (classes[k-1] = :none; continue)
        end
        k == 2 && length(args) == 2 && _equation_function(X, f) && (classes[k-1] = :none; continue)
    end
    all(c -> c === :none, classes) && return
    owner = f isa Function ? parentmodule(F) : f isa Type ? _owner_module(f) : nothing
    base = owner !== nothing && (owner === Base || owner === Core || _within_module(owner, Base) || _is_stdlib(owner))
    if any(c -> c === :set, classes)
        # rule 13: a value known by its trait passed to a function outside its contract
        _add_use!(st, m, line, mi, sk, tt, 13, :fault, string(callform, " passes a value known by its trait to `", f isa Function ? nameof(f) : f,
            "`: no operation of its trait, no declared signature, not owner-only. A member's owner may add a method of it ",
            "that this check cannot see. Make it an operation, declare it, or keep it internal; in ", loc))
        return
    end
    # rule 14: a value of an open variable, or whose type holds one, passed to a function whose result is not declared in
    # its terms. Where the function is Julia's (Base, Core, a standard library) it waits on Base's declarations (rule 22)
    # and is listed; a call that needs a method the variable has not is a "no method" there, the package's by rule 15's
    # stand-in clause, or a call that only raises at the stand-in (rule 7)
    if base && !st.strict_base
        _add_use!(st, m, line, mi, sk, tt, 14, :rests_on, string("Base's `", f isa Function ? nameof(f) : f, "` at ", callform, " in ", loc))
    else
        _add_use!(st, m, line, mi, sk, tt, 14, :fault, string(callform, " passes a value whose type holds an open variable to `",
            f isa Function ? nameof(f) : f, "`, whose result is not declared in terms of it; in ", loc))
    end
    return
end
# No method of a function the package does not own is final in its check (traits §14.3): other packages add methods in
# the programs that use it, as they add members to its sets. A call in the module's own code that the check resolved at
# an abstract type that is no set (an assertion `x::S`, a field typed `S`, an undeclared function's abstract result)
# rests on the function's methods there. Julia's undeclared function: a residual, rule 14's ("rests on Base's `f` at
# …"), which rule 19 checks where a package adds a method at its own type under `S`. Another package's undeclared
# function: a fault, as at an open value. The module's own function, a declared one (rule 10 holds a method to its
# declaration where it is defined) and an owner-only one are settled.
function _boundary_abstract!(st::_BoundaryState, interp, @nospecialize(f), argtypes::Vector{Any}, sv)
    sv isa CC.InferenceState || return
    mi = sv.linfo
    m = mi.def
    m isa Method || return
    return _boundary_abstract_at!(st, mi, m, sv, f, argtypes)
end
function _boundary_abstract_at!(st::_BoundaryState, mi, m::Method, at, @nospecialize(f), argtypes::Vector{Any})
    _within_module(m.module, st.root) || return
    (_is_trait_method(m) || _is_forwarder(m)) && return
    args = argtypes
    if f === Core.kwcall && length(argtypes) >= 3
        g = CC.singleton_type(CC.widenconst(argtypes[3]))
        g === nothing && return
        f = g
        args = Any[argtypes[3], argtypes[4:end]...]
    end
    _trait_machinery(f) && return
    f === Base.kwerr && return
    any(a -> a isa Core.TypeofVararg, args) && return
    wts = Any[CC.widenconst(a) for a in args[2:end]]
    # (a call that holds an open value is the boundary pass's, above)
    any(t -> _open_class(t) !== :none, wts) && return
    F = typeof(f)
    owner = f isa Function ? parentmodule(F) : f isa Type ? _owner_module(f) : nothing
    owner === nothing && return
    _within_module(owner, st.root) && return
    (_is_operation_fn(F) || (_has_declared(_callee_type(f)) && !(_declared_in_part(f) && _outside_declarations(f, wts, false) !== nothing))) && return
    CC.is_owner_only(f isa Type ? Type{f} : F) && return
    line = _line_at(at, m)
    key = (m, line, f, wts, :abstract)
    key in st.seen && return
    push!(st.seen, key)
    loc = string(m.name, " (", basename(string(m.file)), ":", line, ")")
    tt = try Tuple{F, wts...} catch; nothing end
    callform = _callform(Tuple{F, wts...})
    abs = join(string.(filter(t -> !isconcretetype(t), wts)), ", ")
    name = f isa Function ? nameof(f) : f
    if owner === Base || owner === Core || _within_module(owner, Base) || _is_stdlib(owner)
        st.strict_base ||
            (push!(st.uses, BoundaryUse(14, :rests_on, string("Base's `", name, "` at ", callform, " in ", loc), m, line, mi, 0, tt)); return)
    end
    push!(st.uses, BoundaryUse(14, :fault, string(callform, " calls `", name, "`, ", owner === Base || owner === Core ? "Julia's" : string(_owner_name(owner), "'s"),
        " undeclared function, at ", abs, ", an abstract type that is no set: its methods there are not final (another package ",
        "adds one at its own type). Declare it, or call it at concrete types; in ", loc), m, line, mi, 0, tt))
    return
end

_is_stdlib(m::Module) = (r = _package_root_of(m); r !== nothing && occursin(string(Sys.STDLIB), string(pathof(r))))
function _package_root_of(m::Module)
    while true
        p = parentmodule(m)
        (p === m || Base.is_root_module(m)) && return m
        m = p
    end
end

# --- raises on purpose (rule 7: what the check decides because of the stand-in's type) ---------------------------------

# Whether a call at types that hold stand-ins may return where nothing is known of the variables (the generalized
# signature: each stand-in replaced by a variable under its bound, a box by its trait). A call that only raises at the
# stand-in and may return at the bound needs a method the stand-in has not; one that raises at the bound too raises
# on purpose.
function _may_return_at_bound(@nospecialize(tt), world::UInt; interp = _walk_interp(world))
    G = _generalize(_unbox(tt))
    G === nothing && return true
    ct = try Base.code_typed_by_type(G; optimize = false, world, interp) catch; return true end
    isempty(ct) && return true
    return any(p -> p.second !== Union{}, ct)
end

# a box `Dynamic{X}` read as a value known by its trait `X`, at any depth (the generalized form of a box, traits §7.3)
function _unbox(@nospecialize(T), depth::Int = 0)
    depth > 8 && return T
    if T isa DataType
        T <: Core.Dynamic && !isempty(T.parameters) && return T.parameters[1]
        isempty(T.parameters) && return T
        ps = Any[p isa Type ? _unbox(p, depth + 1) : p for p in T.parameters]
        return try T.name.wrapper{ps...} catch; T end
    end
    return T
end

# A method that serves an operation for a member is called only within the operation's declared signature (rule 10):
# its untyped arguments are read at the declared types at the member's trait instance (`cput!(c, x)` of `@implement
# Col{T} Vector{T} where {T}` at `cput!(::Vector{T}, ::T)`, the trait's `T` the member's). Subtyping meets a set with a
# member pattern without binding the trait's parameters, so the instance comes from the membership (`_member_instance_at`).
function _served_check_signature(m::Method, cs::CheckSignature)
    cs.sig === nothing && return cs
    _serves_operation(m) || return cs
    msig = Base.unwrap_unionall(m.sig)::DataType
    F = msig.parameters[1]
    X = _operation_of(F)
    X === nothing && return cs
    ps = Any[(cs.sig::DataType).parameters...]
    length(ps) >= 2 || return cs
    at = try _member_instance_at(ps[2], X) catch; nothing end
    at === nothing && return cs
    inst = at.inst
    es = Any[]
    CC.operation_entries!(es, F, X, 0)
    for e in es
        S = (e::Core.SimpleVector)[2]
        S isa Type || continue
        Base.has_free_typevars(S) && (S = try Base.rewrap_unionall(S, X) catch; continue end)
        length((Base.unwrap_unionall(S)::DataType).parameters) == length(ps) || continue
        probe = try Tuple{F, inst, Any[Any for _ in 3:length(ps)]...} catch; continue end
        I = try typeintersect(probe, S) catch; continue end
        (I isa DataType && !Base.has_free_typevars(I)) || continue
        out = copy(ps)
        for k in 3:length(ps)
            msig.parameters[k] === Any && (out[k] = I.parameters[k])
        end
        sig = try Tuple{out...} catch; continue end
        return CheckSignature(cs.method, sig, cs.vars, cs.unhandled)
    end
    return cs
end

# --- the package check ----------------------------------------------------------------------------------------------

# the methods that serve an operation for a member, defined in `M` at a type that names no set: entries too (the
# review's P6, a family's implementation at an open parameter)
function _serves_operation(m::Method)
    u = Base.unwrap_unionall(m.sig)
    (u isa DataType && !isempty(u.parameters)) || return false
    _is_operation_fn(u.parameters[1]) || return false
    return !any(p -> ccall(:jl_has_open_set, Cint, (Any,), p) != 0, u.parameters[2:end])
end

"""
The entries of a module (the implementation plan §3.1): the methods of its exported and `public` functions and types,
its methods of other packages' functions, the methods that serve an operation for its members. `own`: only the methods
of `M` itself, not of its submodules (a module's mode does not cover its submodules, compiler §2.7).
"""
function package_entries(M::Module; own::Bool = false, methods = _package_methods(M))
    out = Method[]
    for (m, kind) in methods
        own && m.module !== M && continue
        if kind in (:public, :foreign)
            push!(out, m)
        elseif kind === :machinery && !_is_trait_method(m) && !_is_forwarder(m) && _serves_operation(m) &&
               !startswith(string(m.name), "#")
            push!(out, m)
        elseif kind === :internal && (_serves_operation(m) || _declared_by(m, M))
            # (a function the module declares is an entry, public or not: its declaration is trusted by the packages
            # after only where the check read its methods, rule 9; the review of FT-S3, V3)
            push!(out, m)
        end
    end
    return out
end
# whether `m` is a method of a function the module `M` owns and declares (`@declare`)
function _declared_by(m::Method, M::Module)
    F = _function_type_of(m)
    return F isa DataType && _has_declared(F) && _within_module(CC.declared_typename(F).module, M)
end

# the code instance of each method instance the check made, and the roots each reaches, through the edges
function _check_reach(keep, mis::Vector{Any})
    byMI = IdDict{Any,Vector{Any}}()
    for ci in keep.codes
        ci = ci::Core.CodeInstance
        push!(get!(() -> Any[], byMI, CC.get_ci_mi(ci)), ci)
    end
    roots = IdDict{Any,Vector{Int}}()     # method instance => the entries whose code reaches it
    for (r, mi) in enumerate(mis)
        work = Any[mi]
        seen = IdSet{Any}()
        while !isempty(work)
            x = pop!(work)
            x in seen && continue
            push!(seen, x)
            push!(get!(() -> Int[], roots, x), r)
            for ci in get(byMI, x, Any[])
                es = isdefined(ci, :edges) ? ci.edges : Core.svec()
                for e in es
                    e isa Core.CodeInstance && (e = CC.get_ci_mi(e))
                    e isa Core.MethodInstance && push!(work, e)
                end
            end
        end
    end
    return byMI, roots
end

"""
    _check_methods(ms; root, overrides, depth, branch, strict_base) -> Vector{MethodCheck}

The methods `ms` checked at their check signatures, all in one closed check of a package (`fully_typed(…; package =
true)`), with the boundary pass as its hook and the members it assumes at each place as its input; then, for each, the
walk of rule 7's type tests, each test narrowed and its branch checked again at a fresh stand-in. The check leaves
nothing in the world: its code is dropped at its end.
"""
function _check_methods(ms::Vector{Method}; root::Union{Nothing,Module} = nothing, overrides = Dict{Int,Any}(),
                        depth::Int = 0, branch::String = "", nopen::Int = 2, strict_base::Bool = false,
                        css::Union{Nothing,Vector{CheckSignature}} = nothing, residuals::Union{Nothing,Vector{Any}} = nothing,
                        walk::Bool = true, boundary::Bool = true, lists::Tuple = (1,),
                        results::Union{Nothing,Vector{Any}} = nothing, tags::Union{Nothing,Vector{Any}} = nothing,
                        ats::Union{Nothing,Vector{Any}} = nothing, reach::Union{Nothing,IdDict{Any,Vector{Method}}} = nothing,
                        where_::String = "", readings = nothing, layout::Union{Nothing,Set{Any}} = nothing,
                        each::Union{Nothing,Vector{Any}} = nothing)
    # `each`: per method, `(overrides, branch, where)`: the narrowed branches of one level, checked in one closed check
    # (GT-39; the review of FT-S1, §4, batching 1)
    br(i) = each === nothing ? branch : each[i][2]::String
    base = _build_base()                            # (read before the world is taken, as `fully_typed` does)
    world = Base.get_world_counter()
    out = Vector{Any}(undef, length(ms))
    sigs = Any[]; idx = Int[]; allvars = Vector{Vector{StandInVar}}(); places = Vector{Set{Int}}()
    assumed = Any[]
    for (i, m) in enumerate(ms)
        at = ats === nothing ? nothing : ats[i]
        cs = css !== nothing ? css[i] : at === nothing ? _served_check_signature(m, check_signature(m; overrides)) :
             check_signature(m; overrides, sig = at)
        vars = cs.vars
        verdicts = Dict{Int,Symbol}()
        for v in vars
            verdicts[v.k] = v.kind in (:trait, :member) ? :bounded : v.kind in (:concrete, :count, :contract) ? :none : :parametric
        end
        if cs.sig === nothing
            out[i] = MethodCheck(m, nothing, vars, verdicts, StandInFault[], String[], String[], String[], nothing, join(cs.unhandled, "; "))
            continue
        end
        seeds, pvars = _place_seeds(cs.sig, nopen)
        append!(vars, pvars)
        for v in pvars; verdicts[v.k] = :parametric; end
        for (X, M) in seeds; push!(assumed, M => X); end
        out[i] = MethodCheck(m, cs.sig, vars, verdicts, StandInFault[], String[], String[], String[], Any, join(cs.unhandled, "; "))
        push!(sigs, cs.sig); push!(idx, i); push!(allvars, vars); push!(places, Set{Int}(v.k for v in pvars))
    end
    isempty(sigs) && return MethodCheck[out...]
    rootmod = root === nothing ? _package_root(ms[1].module) : root
    st = _BoundaryState(rootmod, strict_base, BoundaryUse[], Set{Any}())
    # (its frames' typed code as written is kept for the walk: one inference answers both, GT-39 (a))
    keep = CC.ClosedCheck(base; package = true, hook = _BoundaryHook(st), assumed, unopt = walk, modular = _MODULAR[] && _MODULAR_CC[], root = rootmod)
    mis = Any[]
    entry_of = IdDict{Any,Int}()
    for (j, sig) in enumerate(sigs)
        mm = Base._methods_by_ftype(sig, 1, world)
        if mm isa Vector && length(mm) == 1
            mi = CC.specialize_method(mm[1]::Core.MethodMatch)
            push!(mis, mi); entry_of[mi] = j
        else
            push!(out[idx[j]].notes, "the check signature selects no one method")
        end
    end
    fault!(j, f::StandInFault) = (c = out[idx[j]]; f in c.faults || push!(c.faults, f))
    resulted = Set{Int}()      # the checks whose reading has a result (the check signature selected the method)
    try
        errors, parents = isempty(mis) ? (Any[], nothing) :
            _with_build_settings(() -> CC.closed_check(mis, world, base; keep))[1:2]
        # the record of each inferred call in shadow (W-192 FT-A3 step (a)): the boundary pass replayed from it
        isempty(mis) || !_shadow_on() || _shadow_reader5(keep, st, world)
        byMI, reach_ = _check_reach(keep, mis)
        entries_of(mi) = [entry_of[mis[r]] for r in get(reach_, mi, Int[])]
        # the functions each entry's check reached (a method added to one later checks the entry again, traits §14.3)
        if reach !== nothing
            for (mi, rs) in reach_
                d = mi.def
                d isa Method || continue
                u = Base.unwrap_unionall(d.sig)
                (u isa DataType && !isempty(u.parameters)) || continue
                # only what a later method can change a verdict through: the package's own functions (the review of
                # FT-S1, §4); Base's undeclared functions are rule 14's residual, and a declared function's new method is
                # judged itself
                # field access at another package's type that is not fully typed, through Julia's default `getproperty`
                # (`setproperty!`): a residual resting on that function at that type (traits §10.5, rule 19; the
                # review of FT-T1, H2), and a key a later method of it at the type checks the entries again by
                if _is_default_property(d)
                    pk = _property_key(mi.specTypes, rootmod)
                    pk === nothing && continue
                    for r in rs
                        mm = ms[idx[entry_of[mis[r]]]]
                        v = get!(() -> Method[], reach, pk)
                        any(x -> x === mm, v) || push!(v, mm)
                        residuals === nothing && continue
                        f = pk[1] === typeof(getproperty) ? getproperty : setproperty!
                        pat = pk[1] === typeof(getproperty) ? Tuple{typeof(getproperty), pk[3], Symbol} :
                                                             Tuple{typeof(setproperty!), pk[3], Symbol, Any}
                        any(x -> x[1] === mm && x[2] === f && x[3] == pat, residuals) ||
                            push!(residuals, (mm, f, pat, string("field access at ", pk[3], ", a type of ", parentmodule(pk[3]),
                                                                 ", through Julia's default `", nameof(f), "`")))
                    end
                    continue
                end
                F = _reach_key(u.parameters[1], rootmod)
                F === nothing && continue
                for r in rs
                    mm = ms[idx[entry_of[mis[r]]]]
                    v = get!(() -> Method[], reach, F)
                    any(x -> x === mm, v) || push!(v, mm)
                end
            end
        end
        V = CC.TrimVerifier
        seen = Set{Tuple{Symbol,Int,String}}()
        for (warn, e) in errors
            if e isa V.NoMethod
                found = (NoMethodSite[], NoMethodSite[], NoMethodSite[])
                _nomethod_sites!(found, seen, e, parents)
                js = entries_of(CC.get_ci_mi(e.site.codeinst))
                isempty(js) && (js = collect(1:length(sigs)))
                for l in lists, s in found[l], j in js
                    fault!(j, StandInFault(_named_standin(s.call), :nomethod, string(s.call, " has no method (", basename(string(s.file)), ":", s.line, ")"), br(idx[j])))
                end
                continue
            end
            warn && continue
            e isa V.CallMissing || continue
            frames = V.verify_create_stackframes(e.codeinst, e.stmtidx, parents)
            at = isempty(frames) ? "" : string(" at ", basename(string(frames[1].file)), ":", frames[1].line)
            call = sprint(io -> V.verify_print_stmt(io, e.codeinfo, e.sptypes, e.stmtidx))
            # named at the first frame of the module's own code that reaches it, once there (as `fully_typed` names a
            # refusal inside Base at the call in the user's code that leads to it)
            k = findfirst(f -> (mm = _frame_method(f); mm isa Method && _within_module(mm.module, rootmod)), frames)
            own = k === nothing ? "" : string(" below ", frames[k].func, " (", basename(string(frames[k].file)), ":", frames[k].line, ")")
            key = (k === nothing ? Symbol(at) : Symbol(frames[k].file), k === nothing ? 0 : Int(frames[k].line), e.desc)
            key in seen && continue
            push!(seen, key)
            txt = string(e.desc, ": ", call, at, own)
            js = entries_of(CC.get_ci_mi(e.codeinst))
            isempty(js) && (js = collect(1:length(sigs)))
            for j in js
                fault!(j, StandInFault(_named_standin(txt), :refusal, txt, br(idx[j])))
            end
        end
        # the module's own calls at an open value that only raise there and may return at the variable's bound
        for (mi, cis) in byMI
            js = entries_of(mi)
            isempty(js) && continue
            pl = union(Set{Int}(), (places[j] for j in js)...)
            for (k, what) in _raises_in(cis, rootmod, pl, world)
                for j in js
                    fault!(j, StandInFault(k, :throws, what, br(idx[j])))
                end
            end
        end
        # the boundary pass's verdicts
        for u in st.uses
            js = entries_of(u.mi)
            isempty(js) && (js = [j for (j, i) in enumerate(idx) if ms[i] === u.method])
            # rule 14's residual, kept for rule 19's second net: the entry, the function and the call with each stand-in a
            # variable of the entry (`V<k>`), so that a package that adds a method at its own types finds the entry
            if residuals !== nothing && u.kind === :rests_on && u.call !== nothing
                pat = _generalize(u.call)
                # (a call at an abstract type that is no set holds no variable: its pattern is the call itself, and
                # rule 19 checks the entry at its own signature where a package adds a method under that type)
                if pat !== nothing && (Base.has_free_typevars(Base.unwrap_unionall(pat)) || u.standin == 0)
                    F = (Base.unwrap_unionall(u.call)::DataType).parameters[1]
                    f = something(_callee_object(F), F)
                    for j in js
                        push!(residuals, (ms[idx[j]], f, pat, u.what))
                    end
                end
            end
            boundary || continue
            for j in js
                c = out[idx[j]]
                if u.kind === :rests_on
                    x = replace(string("rests on ", u.what), r"Opaque\{1\d{5}\}" => "Opaque{…}")
                    x in c.rests_on || push!(c.rests_on, x)
                else
                    fault!(j, StandInFault(u.standin, u.rule == 16 ? :existential : u.rule == 13 ? :boundary : u.rule == 14 ? :boundary : :needs_method,
                                            string("rule ", u.rule, ": ", u.what), br(idx[j])))
                end
            end
        end
        # the calls the check settled at a checked package's declaration (traits §14.3): the callee's residuals carry up to
        # the caller's check as its own, not trusted away (rule 14's calls that rest on Base, rule 19's points)
        obliged = Dict{Any,Any}()       # each settled call's types at which the callee is checked, and the verdict
        for x in keep.settled
            cmi, catype, cm = x[1], x[2], x[3]
            cm isa Method || continue
            rs = _package_residuals(cm.module)
            isempty(rs) && continue
            js = cmi isa Core.MethodInstance ? entries_of(cmi) : Int[]
            # the obligation discharged at the caller's call (traits §14.3): at types that settle it, the callee's entry
            # is checked at them, as the second net checks it at a package's own types (rule 19); a fault there is the
            # caller's, at its call. (Elsewhere, the residual is listed for the second net of the packages after.)
            if any(r -> r[1] === cm, rs) && Base.isdispatchtuple(catype) && !isempty(js)
                v = get!(obliged, catype) do
                    # (the callee's own code is read here, through the declarations of the packages it rests on: the stop
                    # off, or the check would settle the very calls whose residuals it discharges)
                    saved = _MODULAR[]
                    _MODULAR[] = false
                    rep = try fully_typed_by_type(catype; package = true) catch; nothing finally _MODULAR[] = saved end
                    rep === nothing || isfullytyped(rep) ? nothing :
                        string(isempty(rep.nomethods) ? (isempty(rep.sites) ? "not fully typed" : string(rep.sites[1].call)) :
                               string(rep.nomethods[1].call, " has no method"))
                end
                if v !== nothing
                    for j in js
                        fault!(j, StandInFault(0, :boundary, string("rule 19: the call ", _callform(catype), " is settled at ",
                            cm.module, ".", cm.name, "'s declaration, whose check rests on a function another package can change; ",
                            "at the call's types it is not fully typed: ", v), br(idx[j])))
                    end
                end
            end
            for r in rs
                r[1] === cm || continue
                for j in js
                    c = out[idx[j]]
                    x2 = replace(string("rests on ", r[4], " (through ", cm.module, ".", cm.name, ")"), r"Opaque\{1\d{5}\}" => "Opaque{…}")
                    x2 in c.rests_on || push!(c.rests_on, x2)
                    residuals === nothing || push!(residuals, (ms[idx[j]], r[2], r[3], string(r[4], " (through ", cm.module, ".", cm.name, ")")))
                end
            end
        end
        # a module restricted to a surface (traits §13; the review of FT-S3, proposal 3): each frame of Julia's code the
        # closed check inferred, entered directly from the module's own code, is a call the surface did not settle
        if haskey(_SURFACE, rootmod)
            v = get!(() -> Any[], _SURFACE_CALLS, rootmod)
            for ci in keep.codes
                ci = ci::Core.CodeInstance
                cmi = CC.get_ci_mi(ci)
                (cmi.def isa Method && _within_module((cmi.def::Method).module, rootmod)) || continue
                es = isdefined(ci, :edges) ? ci.edges : Core.svec()
                for e in es
                    e isa Core.CodeInstance && (e = CC.get_ci_mi(e))
                    (e isa Core.MethodInstance && e.def isa Method && _julias_own((e.def::Method).module)) || continue
                    haskey(byMI, e) || continue      # a frame the check inferred (a settled call leaves an edge, no frame)
                    # (the runtime's membership queries are the language)
                    u = Base.unwrap_unionall(e.specTypes)
                    (u isa DataType && !isempty(u.parameters) && u.parameters[1] === typeof(Core.implements)) && continue
                    # (field access at a type whose `getproperty` is Julia's default is syntax, traits §10.5)
                    _is_default_property(e.def::Method) && continue
                    k = (cmi.def, e.specTypes)
                    any(x -> x[1] === k[1] && x[2] == k[2], v) || push!(v, k)
                end
            end
        end
        _CODES_PROBE[] === nothing || append!(_CODES_PROBE[]::Vector{Any}, Any[CC.get_ci_mi(ci::Core.CodeInstance) for ci in keep.codes])
        _CODES_PROBE[] === nothing || append!(_SETTLED_PROBE, keep.settled)
        # each entry's result at its check signature
        for mi in mis
            for ci in get(byMI, mi, Any[])
                push!(resulted, entry_of[mi])
                out[idx[entry_of[mi]]] = _with_result(out[idx[entry_of[mi]]], (ci::Core.CodeInstance).rettype)
                break
            end
        end
    catch err
        for i in idx
            push!(out[i].notes, string("the check failed: ", first(sprint(showerror, err), 300)))
        end
    finally
        CC.closed_drop!(keep, world)
    end
    # rule 7's walk, per entry: the type tests in the module's own code, and what code followed elsewhere rests on; its
    # readings at the stand-ins from the check's own inference (GT-39 (a))
    if walk
        # one package check's readings and memos, shared by its narrowed branches (GT-39; the review of FT-S1, §4); each
        # closed check lends its own frames to its own walk
        rd = readings === nothing ? _WalkReadings(world) : readings::_WalkReadings
        saved = rd.unopt
        for (j, i) in enumerate(idx)
            rd.unopt = keep.unopt
            c = out[i]
            _walk_and_narrow!(c, ms[i], allvars[j], rootmod; overrides = each === nothing ? overrides : each[i][1],
                              depth, branch = br(i), nopen, strict_base, residuals,
                              readings = rd, results, tag = tags === nothing ? nothing : tags[i],
                              at = ats === nothing ? nothing : ats[i], reach, where_ = each === nothing ? where_ : each[i][3]::String, layout)
        end
        rd.unopt = saved
        readings === nothing && (_WALK_STATS[1] += rd.hits; _WALK_STATS[2] += rd.misses)
    end
    # each reading's result, for rule 10 (traits §6.8): `(tag, check signature, result, the faults of this reading that
    # make it raise, where the reading's variables are narrowed, the reading's variables)`
    if results !== nothing && tags !== nothing
        for (j, i) in enumerate(idx)
            j in resulted || continue
            c = out[i]
            # (every fault of the reading: in a plain module no fault refuses, so the verdict carries it; the review of
            # FT-S1, P4)
            push!(results, (tags[i], sigs[j], c.result, count(f -> f.branch == br(i), c.faults),
                            each === nothing ? where_ : each[i][3]::String, allvars[j]))
        end
    end
    return MethodCheck[out...]
end
# the walk's readings from the check's own inference, and those read apart (GT-39 (a); `JULIA_TW_PACKAGE_CHECK` prints them)
const _WALK_STATS = [0, 0]

# The key under which a check notes that it reached a function, or nothing where a later method cannot change a verdict
# through it: the package's own functions and constructors (by their type's name), not a declared function (rule 10
# judges its new method itself), an operation, nor Base's undeclared functions (rule 14's residual, rule 19's net)
function _reach_key(@nospecialize(F), root::Module)
    F = Base.unwrap_unionall(F)
    F isa DataType || return nothing
    # (a declared callee, a function or a type's constructor, traits §6.8: rule 10 judges its new method itself)
    _has_declared(F) && return nothing
    if F.name === Type.body.name
        X = Base.unwrap_unionall(F.parameters[1])
        X isa DataType || return nothing
        _within_module(X.name.module, root) || return nothing
        return X.name
    end
    _is_operation_fn(F) && return nothing
    _within_module(F.name.module, root) || return nothing
    return F
end
_frame_method(f) = (li = f.linfo; li isa Core.CodeInstance && (li = CC.get_ci_mi(li)); li isa Core.MethodInstance ? li.def : li)
_with_result(c::MethodCheck, @nospecialize(r)) =
    MethodCheck(c.method, c.sig, c.vars, c.verdicts, c.faults, c.narrowed, c.rests_on, c.notes, r, c.unhandled)

# In a check's code instances of one method instance: the rest of a split over a union of stand-ins where two values of
# an existential meet, wherever the statement is (rule 15's stand-in clause). (The module's own calls that only raise
# at an open value are read by the walk, on the code as written, rule 7.)
function _raises_in(cis::Vector{Any}, root::Module, places::Set{Int}, world::UInt)
    out = Tuple{Int,String}[]
    for ci in cis
        ci = ci::Core.CodeInstance
        cmi = CC.get_ci_mi(ci)
        m = cmi.def
        m isa Method || continue
        own = _within_module(m.module, root)
        inf = ci.inferred
        src = inf isa Core.CodeInfo ? inf : inf isa String ? (try Base._uncompressed_ir(ci, inf) catch; nothing end) : nothing
        src isa Core.CodeInfo || continue
        sv = src.ssavaluetypes
        sv isa Vector || continue
        spt = CC.sptypes_from_meth_instance(cmi)
        for (i, st) in enumerate(src.code)
            sv[i] === Union{} || continue
            Meta.isexpr(st, :(=)) && (st = st.args[2])
            (Meta.isexpr(st, :call) || Meta.isexpr(st, :invoke)) || continue
            args = st.head === :invoke ? st.args[2:end] : st.args
            fT = try CC.argextype(args[1], src, spt) catch; continue end
            f = fT isa Core.Const ? fT.val : (fT isa DataType && isdefined(fT, :instance)) ? fT.instance : nothing
            if f === Core.throw_methoderror && length(args) >= 2
                ts = Any[_ci_argtype(a, src, spt, cmi) for a in args[2:end]]
                bad = _mismatched_standins(ts, world, places)
                bad === nothing || push!(out, (minimum(standins_in(bad)), string(_callform(bad),
                    " has no method: two values of an open parameter meet, in ", m.name, " (", basename(string(m.file)), ":", m.line, ")")))
                continue
            end
        end
    end
    return unique!(out)
end

# rule 7's walk and narrowing for one checked method (the second half of `check_method`)
function _walk_and_narrow!(c::MethodCheck, m::Method, vars::Vector{StandInVar}, root::Module; overrides, depth, branch,
                           nopen, strict_base, residuals = nothing, readings = nothing, results = nothing, tag = nothing,
                           at = nothing, reach = nothing, where_::String = "", layout = nothing)
    sig = c.sig
    sig === nothing && return c
    faults, narrowed, rests, notes, verdicts = c.faults, c.narrowed, c.rests_on, c.notes, c.verdicts
    w = _walk_tests(sig, root; readings)
    append!(rests, w.rests)
    # the calls the walk stopped at a checked package's declaration carry the callee's residuals up (traits §14.3; the
    # review of FT-S3, V4), listed for the second net and for the callers' checks that settle this entry
    for (tt, cm) in w.settled
        cm isa Method || continue
        for r in _package_residuals(cm.module)
            r[1] === cm || continue
            x2 = replace(string("rests on ", r[4], " (through ", cm.module, ".", cm.name, ")"), r"Opaque\{1\d{5}\}" => "Opaque{…}")
            x2 in rests || push!(rests, x2)
            residuals === nothing || any(x -> x[1] === m && x[2] === r[2] && x[3] == r[3], residuals) ||
                push!(residuals, (m, r[2], r[3], string(r[4], " (through ", cm.module, ".", cm.name, ")")))
        end
    end
    # every callee the walk met at an open value is in the reach too (a constructor that folds to `new` leaves no edge)
    if reach !== nothing
        for F in w.called
            key = _reach_key(F, root)
            key === nothing && continue
            v = get!(() -> Method[], reach, key)
            any(x -> x === m, v) || push!(v, m)
        end
    end
    # the tests met in Julia's code at an abstract type, at the entry's own variable: rule 19's residuals (traits §14.4),
    # `(entry, isa, tested type, the test, variable)`, so that a package declaring a type under it finds the entry
    if residuals !== nothing && depth == 0
        for (k, S, what) in w.tested
            any(v -> v.k == k, vars) || continue
            r = (m, isa, S, what, k)
            any(x -> x[1] === m && x[2] === isa && x[3] == S && x[5] == k, residuals) || push!(residuals, r)
        end
    end
    for f in w.faults
        push!(faults, StandInFault(f[1], f[2], f[3], branch))
    end
    append!(notes, w.notes)
    known = Set{String}(f.what for f in faults)
    if layout !== nothing
        # the reading at the immutable stand-in narrows nothing of its own: a test it meets that the reading at the opaque
        # stand-in did not is a fault (default deny, the review of FT-S1)
        for (k, S, what) in w.tests
            (k, S isa _Exact ? S.T : S) in layout && continue
            push!(faults, StandInFault(k, :test, string(what, ": met at the immutable stand-in only, which the check does not narrow: bound the variable by a trait"), branch))
        end
    elseif depth >= 2
        # past the last level of narrowing a test is a fault, not dropped (the review of FT-S1, S2)
        done = Set{Tuple{Int,Any}}()
        for (k, S, what) in w.tests
            (k, S) in done && continue
            push!(done, (k, S))
            push!(faults, StandInFault(k, :depth, string(what, ": met past the check's two levels of narrowing: bound the variable by a trait"), branch))
        end
    else
        done = Set{Tuple{Int,Any}}()
        jobs = Any[]
        for (k, S, what) in w.tests
            (k, S) in done && continue
            push!(done, (k, S))
            v = findfirst(x -> x.k == k || standin_id(x.standin) == k, vars)
            if v === nothing
                # a test at a variable of a place, which the check does not narrow: a fault (default deny)
                push!(faults, StandInFault(k, :test, string(what, ": a test at a trait's open parameter at a place, which the check does not narrow: open it by a method at the trait with its parameter"), branch))
                push!(narrowed, string(what, ": not followed (a variable of a place)"))
                continue
            end
            k = vars[v].k
            for val in (S isa _Exact ? Any[S.T] : _narrowed_standins(S, vars[v]))
                if val === nothing
                    push!(narrowed, string(what, ": the branch is dead at the variable's bound"))
                    continue
                end
                if val isa String
                    # a test the check cannot follow is a fault (traits §14.1; the review of FT-S1, choice 4 and its
                    # proposal): what the branch or the method it selects does is checked nowhere
                    push!(faults, StandInFault(k, startswith(what, "dispatch:") ? :dispatch : :test, string(what, ": the check cannot narrow to it (",
                        val, "): bound the variable by a trait, or test a type it can stand under"), branch))
                    push!(narrowed, string(what, ": not followed (", val, ")"))
                    continue
                end
                ov = copy(overrides); ov[k] = val
                uo = get(_UNDER_OF, val, nothing)
                w2 = string(isempty(where_) ? "" : string(where_, ", "), vars[v].name, " is ",
                            uo === nothing ? _tstr(val) : string("a subtype of ", uo[1]))
                # (one branch per variable and value: two tests that narrow alike are one reading)
                _has_job(jobs, k, val) || push!(jobs, (what, val, k, ov, string(what, " → ", _tstr(val)), w2))
            end
        end
        # the narrowed branches of this level, checked in one closed check (batching 1)
        if !isempty(jobs)
            css2 = Any[]
            for jb in jobs
                cs = at === nothing ? _served_check_signature(m, check_signature(m; overrides = jb[4])) :
                     check_signature(m; overrides = jb[4], sig = at)
                push!(css2, cs)
            end
            n2 = length(jobs)
            c2s = _check_methods(fill(m, n2); root, depth = depth + 1, nopen, strict_base, results,
                                 css = CheckSignature[css2...], tags = tag === nothing ? nothing : Any[tag for _ in 1:n2],
                                 ats = at === nothing ? nothing : Any[at for _ in 1:n2], reach, readings,
                                 each = Any[(jb[4], jb[5], jb[6]) for jb in jobs])
            for (jb, c2) in zip(jobs, c2s)
                what, val, k = jb[1], jb[2], jb[3]
                n = 0
                for f in c2.faults
                    f.what in known && continue
                    kk = (f.k == 0 || f.k == standin_id(val)) ? k : f.k
                    push!(faults, StandInFault(kk, f.kind, f.what, f.branch)); n += 1
                end
                for x in c2.rests_on; x in rests || push!(rests, x); end
                push!(narrowed, string(what, " → ", _tstr(val), ": ", n, " fault", n == 1 ? "" : "s"))
                append!(narrowed, c2.narrowed)
            end
        end
    end
    if depth == 0
        for k in w.layout
            v = findfirst(x -> x.k == k, vars)
            (v === nothing || vars[v].kind !== :open) && continue
            ov = copy(overrides); ov[k] = OpaqueBits{k}
            c2 = _check_methods([m]; root, depth = 2, overrides = ov, branch = string("at the immutable stand-in OpaqueBits{", k, "}"), nopen,
                                strict_base, results, tags = tag === nothing ? nothing : Any[tag], ats = at === nothing ? nothing : Any[at],
                                reach, where_ = string(isempty(where_) ? "" : string(where_, ", "), vars[v].name, " is an immutable value with a field"),
                                readings, layout = Set{Any}((kk, S isa _Exact ? S.T : S) for (kk, S, _) in w.tests))[1]
            n = 0
            for f in c2.faults
                (f.k == k && !(f.what in known)) || continue
                push!(faults, f); n += 1
            end
            push!(narrowed, string("a test of layout of ", vars[v].name, " → OpaqueBits{", k, "}: ", n, " fault", n == 1 ? "" : "s"))
        end
    end
    unique!(f -> (f.k, f.kind, f.what, f.branch), faults)
    for f in faults
        haskey(verdicts, f.k) && verdicts[f.k] === :parametric && (verdicts[f.k] = :fault)
    end
    unique!(narrowed); unique!(rests); unique!(notes)
    return c
end

# --- the modes: refused at the module's end, reported, checked again at an edit -------------------------------------

"""
    PackageCheckError

Raised at the end of a module in `@enforce_fully_typed @trait_module` whose package check has a fault (traits §14.3):
the package's precompile fails, with every fault in one report. Raised too where a method defined after the module's
end fails the check; the method does not exist.
"""
struct PackageCheckError <: Exception
    report::FullyTypedModuleReport
end
function Base.showerror(io::IO, e::PackageCheckError)
    print(io, "PackageCheckError: the module ", e.report.mod, " is in `@enforce_fully_typed`, and its package check found ",
          "faults (traits §14.3):\n")
    show(io, MIME"text/plain"(), e.report)
end

# the modules whose package check ran at their end in this session: a method defined later is checked alone
const _PACKAGE_CHECKED = IdDict{Module,Bool}()

"""
    BoundsCheckError

The bounds check's refusal (move 2, behind its switch): of a module at its end in `@enforce_fully_typed`, or of a
method defined after a checked module's end. Its report is a `Bounds.BoundsReport`.
"""
struct BoundsCheckError <: Exception
    report::Any
end
const _BOUNDS_NOT_COMPILED = "JULIA_TW_ENGINE=bounds: the bounds engine is not compiled into this TraitWorld; set its preference `bounds_engine = true` (LocalPreferences.toml, or `[preferences.TraitWorld]` in an environment of the load path)"

# At a module's end (the module-end hook, compiler §10.1; it runs while a package's image is written): a module in a
# fully typed mode is checked, its surface and all its entries in one closed check of a package
function _package_check_at_end(M::Module)
    mode = _module_mode(M)
    # (a measurement's knob, X-5: `JULIA_TW_PACKAGE_CHECK=<module names>` checks those modules as in warn mode)
    mode == 0 && string(nameof(M)) in split(get(ENV, "JULIA_TW_PACKAGE_CHECK", ""), ',') && (mode = 1)
    mode == 0 && return nothing
    # the bounds check (move 2): the engine of every module's end where the library's preference `bounds_engine`
    # compiles it in (the preference keys the library's image, and so every checked package's image)
    @static if _BOUNDS_COMPILED
        Bounds.use_bounds() && return Bounds.check_at_end(M, mode)
    else
        get(ENV, "JULIA_TW_ENGINE", "") == "bounds" && throw(ArgumentError(_BOUNDS_NOT_COMPILED))
    end
    err = _outside_the_image() do
        t = time()
        res = Any[]
        R = IdDict{Any,Vector{Method}}()
        _WALK_STATS .= 0
        r = check_fully_typed(M; own = true, residuals = res, rule10 = _take_pending!(M), reach = R)
        _record_entry_reach!(M, R)
        _WALK_INTERP[] = nothing                    # the walk's code goes with the check
        _record_residuals!(M, res)                  # rule 14's residual, for the second net of the packages after (rule 19)
        haskey(ENV, "JULIA_TW_PACKAGE_CHECK") && println(stderr, "[package check] ", M, ": ", length(r.methods),
            " entries in ", round(time() - t; digits = 2), " s; fully typed ", isfullytyped(r), "; walk readings from the check ",
            _WALK_STATS[1], ", apart ", _WALK_STATS[2], "; narrowed ", sum(c -> length(c.narrowed), r.methods; init = 0))
        lock(_RULE10_LOCK); try _PACKAGE_CHECKED[M] = true finally unlock(_RULE10_LOCK) end
        _surface_calls_report(M)
        isfullytyped(r) && (_mark_check!(M, true, _checked_declared(r)); return nothing)
        mode == 2 && return PackageCheckError(r)
        @warn("@warn_not_fully_typed: " * sprint(show, MIME"text/plain"(), r))
        return nothing
    end
    err === nothing || throw(err)
    return nothing
end

# A module whose package check passed (traits §14.3): marked in the module (`__tw_check_passed__`, kept in its image, which
# Julia loads only with the dependencies it was written with), so that a later package's check stops at its entries'
# declarations (`Compiler.declared_entries_trusted`); a later edit that its check refuses and that stays clears it
function _mark_check!(M::Module, ok::Bool, tns::Vector{Any} = Any[])
    try
        if Base.invokelatest(isdefinedglobal, M, :__tw_check_passed__)
            v = Base.invokelatest(getglobal, M, :__tw_check_passed__)
            v isa Base.RefValue{Any} && (v[] = ok ? tns : Any[])
        elseif ok
            Core.eval(M, :(const __tw_check_passed__ = $(Ref{Any}(tns))))
        end
    catch
        # a module whose definition has ended (a check after the load): nothing is marked
    end
    return nothing
end
# the declared functions whose methods the check read: the functions of its entries that carry declared signatures (the
# mark holds them, so that a declaration is trusted only where the check checked it, the review of FT-S3, V3)
function _checked_declared(r)
    tns = Any[]
    for c in r.methods
        F = _function_type_of(c.method)
        (F isa DataType && _has_declared(F)) || continue
        tn = CC.declared_typename(F)
        any(x -> x === tn, tns) || push!(tns, tn)
    end
    return tns
end
# The check leaves nothing in the world (traits §14.1; T-194): every code instance at a stand-in type left in Julia's own
# caches, by whatever reading made it, is ended and taken out, as `closed_drop!` takes out the closed check's own; the
# count is kept (`_STANDIN_DROPPED`), a gate's to read
const _STANDIN_DROPPED = Ref(0)
# Whether a signature is at a stand-in the check made. The check's stand-ins have a number; a signature that names the
# family alone (`Type{OpaqueBits{N}} where N`) is the library's own code that makes one (`OpaqueBits{k}` as a value), which
# no check read: ended, it takes the check's compiled code with it, its callers, at every module's end. (Deeper than this
# reads: yes, the code is ended. A variable is at one where a bound of it is.)
function _at_standin(@nospecialize(p), depth::Int = 0)
    depth > 8 && return true
    p isa TypeVar && return _at_standin(p.lb, depth + 1) || _at_standin(p.ub, depth + 1)
    p isa Union && return _at_standin(p.a, depth + 1) || _at_standin(p.b, depth + 1)
    p isa UnionAll && return _at_standin(p.var, depth + 1) || _at_standin(p.body, depth + 1)
    Base.isvarargtype(p) && return isdefined(p, :T) && _at_standin(Base.unwrapva(p), depth + 1)
    p isa DataType || return false
    (p.name === _OPAQUE_NAME || p.name === _BITS_NAME) && return !(p.parameters[1] isa TypeVar)
    CC.has_standin(p.name.wrapper) && return true
    for x in p.parameters
        _at_standin(x, depth + 1) && return true
    end
    return false
end
function _drop_standin_code!()
    world = Base.get_world_counter()
    n = 0
    Base.visit(Core.methodtable) do m
        m isa Method || return
        for mi in Base.specializations(m)
            mi isa Core.MethodInstance || continue
            isdefined(mi, :cache) || continue
            CC.has_standin(mi.specTypes) && _at_standin(mi.specTypes) || continue
            ci = mi.cache
            drop = Any[]
            while ci isa Core.CodeInstance
                # (the bounds check's own, under its owner, is what its kept verdicts read their frames from, in the process)
                ci.owner isa CC.ClosedCheck || ci.owner isa Base.RefValue{UInt} || push!(drop, ci)
                ci = isdefined(ci, :next) ? ci.next : nothing
            end
            for c in drop
                CC.closed_end_code!(c, world); CC.closed_unlink_code!(c); n += 1
            end
        end
    end
    _STANDIN_DROPPED[] += n
    return n
end
# a checked package's residuals, by the module of a method (its root's `__tw_residuals__`)
function _package_residuals(m::Module)
    root = _package_root(m)
    Base.invokelatest(isdefinedglobal, root, :__tw_residuals__) || return Any[]
    v = Base.invokelatest(getglobal, root, :__tw_residuals__)
    return v isa Vector{Any} ? v : Any[]
end
# a gate's probe: the instances each closed check infers, and the calls it settles at a declaration, while set
const _CODES_PROBE = Ref{Any}(nothing)
const _SETTLED_PROBE = Any[]

# The check's own code, compiled while a package is precompiled, is the library's, not the package's: it is not recorded
# for the package's image (traits §14.1, the check leaves nothing in the world), as Julia records none of the code it
# compiles for a load's validation (`Base.include_package_for_output`). Julia's own code at the package's types that is
# inferred there (`push!(::Vector{Axis}, ::Axis)`) is ended with it: left in Julia's caches, the package's workload would
# find it there, and the image, which holds what is inferred while it is recorded, would hold none.
const _OUTSIDE_DEPTH = Ref(0)
const _INFERRED_OUTSIDE = Any[]
function _outside_the_image(f)
    ccall(:jl_generating_output, Cint, ()) == 0 && return f()
    # (nested: only the outermost turns the record off and on again)
    _OUTSIDE_DEPTH[] += 1
    _OUTSIDE_DEPTH[] == 1 && ccall(:jl_set_newly_inferred, Cvoid, (Any,), _INFERRED_OUTSIDE)
    try
        return f()
    finally
        _OUTSIDE_DEPTH[] -= 1
        if _OUTSIDE_DEPTH[] == 0
            ccall(:jl_set_newly_inferred, Cvoid, (Any,), nothing)
            _runtime_site(_end_inferred_outside!)
            ccall(:jl_set_newly_inferred, Cvoid, (Any,), Base.newly_inferred)
        end
    end
end
function _end_inferred_outside!()
    world = Base.get_world_counter()
    for ci in _INFERRED_OUTSIDE
        ci isa Core.CodeInstance && ci.owner === nothing || continue
        _names_unwritten(CC.get_ci_mi(ci).specTypes) && (CC.closed_end_code!(ci, world); CC.closed_unlink_code!(ci))
    end
    empty!(_INFERRED_OUTSIDE)
    return nothing
end
# whether a type names a module of the package whose image is being written (one that no image holds)
function _names_unwritten(@nospecialize(p), depth::Int = 0)
    depth > 8 && return false
    p isa TypeVar && return _names_unwritten(p.lb, depth + 1) || _names_unwritten(p.ub, depth + 1)
    p isa Union && return _names_unwritten(p.a, depth + 1) || _names_unwritten(p.b, depth + 1)
    p isa UnionAll && return _names_unwritten(p.var, depth + 1) || _names_unwritten(p.body, depth + 1)
    Base.isvarargtype(p) && return isdefined(p, :T) && _names_unwritten(Base.unwrapva(p), depth + 1)
    p isa DataType || return false
    ccall(:jl_object_in_image, Cuchar, (Any,), p.name.module) == 0 && return true
    for x in p.parameters
        _names_unwritten(x, depth + 1) && return true
    end
    return false
end

# the functions each entry's check reached, by the module checked at its end (`_reach_key`): a method added to one later
# checks the entries that reached it again (traits §14.3); and each such key's checked modules
const _ENTRY_REACH = IdDict{Module,IdDict{Any,Vector{Method}}}()
const _REACHED_KEYS = IdDict{Any,Vector{Module}}()
# the property keys among them (`_property_key`), by the type's TypeName: a later method of `getproperty` or `setproperty!`
# finds its keys without a walk over the reach
const _PROPERTY_KEYS = IdDict{Core.TypeName,Vector{Any}}()
function _record_entry_reach!(M::Module, R::IdDict{Any,Vector{Method}})
    lock(_RULE10_LOCK)
    try
        _ENTRY_REACH[M] = R
        for key in keys(R)
            v = get!(() -> Module[], _REACHED_KEYS, key)
            any(x -> x === M, v) || push!(v, M)
            if key isa Tuple{Any, Any, Any} && getfield(key, 2) isa Core.TypeName
                pv = get!(() -> Any[], _PROPERTY_KEYS, getfield(key, 2)::Core.TypeName)
                seen = false
                for x in pv
                    seen |= x === key
                end
                seen || push!(pv, key)
            end
        end
    finally
        unlock(_RULE10_LOCK)
    end
    return nothing
end
# The key field access at a type `X` of another package that is not fully typed is noted under in the reach, from the
# call's types `Tuple{typeof(getproperty), X, Symbol}` (`setproperty!`): `(the function's type, X's TypeName, X)`;
# nothing at the module's own types, a fully typed package's, or a type that is not concrete
function _property_key(@nospecialize(tt), root::Module)
    u = Base.unwrap_unionall(tt)
    (u isa DataType && length(u.parameters) >= 2) || return nothing
    F = u.parameters[1]
    (F === typeof(getproperty) || F === typeof(setproperty!)) || return nothing
    X = u.parameters[2]
    (X isa DataType && isconcretetype(X)) || return nothing
    mod = X.name.module
    (_within_module(mod, root) || _julias_own(mod) || _checked_package(mod)) && return nothing
    return (F, X.name, X)
end
# the keys a later method is looked up by in the reach: its function's, and at `getproperty` or `setproperty!` the
# property key of the type it is defined at
function _edit_keys(m::Method)
    F = _function_type_of(m)
    F === nothing && return Any[]
    keys_ = Any[]
    key = _reach_lookup_key(F)
    key === nothing || push!(keys_, key)
    if F === typeof(getproperty) || F === typeof(setproperty!)
        u = Base.unwrap_unionall(_positional_sig(m))
        if u isa DataType && length(u.parameters) >= 2
            X = Base.unwrap_unionall(_upper(u.parameters[2]))
            if X isa DataType
                # (a typed index and builtins: the library's hooks stay in the deep class, gate n36)
                pv = get(_PROPERTY_KEYS, X.name, nothing)
                if pv !== nothing
                    for k in pv
                        k isa Tuple{Any, Any, Any} && getfield(k, 1) === F && push!(keys_, k)
                    end
                end
            end
        end
    end
    return keys_
end
# whether a definition after a module's end changes a checked module's entries: its own module checked, or a function
# (a constructor, by its type) whose owner's checked entries reached it
function _edit_needed(m::Method)
    (_module_mode(m.module) != 0 && get(_PACKAGE_CHECKED, m.module, false)) && return true
    for k in _edit_keys(m)
        haskey(_REACHED_KEYS, k) && return true
    end
    return false
end

# A method defined after a checked module's end (an edit), keyed on the function's owner (the review of FT-S1, S7): the
# entries whose check reached its function (a later method of an owner-only function changes what dispatch selects in
# them, traits §14.1), and the method itself where it is an entry of its own checked module. The owner's own edit is
# refused in enforce mode (the method goes); another module's method (a pirate, traits §12.2) is never deleted: it is
# refused where its module is in `@enforce_fully_typed`, else reported to its module, naming both methods, and the
# owner is not named at fault
function _package_check_edit(m::Method)
    eks = _edit_keys(m)
    owners = Module[]
    (_module_mode(m.module) != 0 && get(_PACKAGE_CHECKED, m.module, false)) && push!(owners, m.module)
    for key in eks
        for M in get(_REACHED_KEYS, key, Module[])
            any(x -> x === M, owners) || push!(owners, M)
        end
    end
    world = Base.get_world_counter()
    for M in owners
        mode = _module_mode(M)
        mode == 0 && continue
        entries = @static(_BOUNDS_COMPILED ? Bounds.use_bounds() : false) ? Bounds.bounds_entries(M; own = true) : package_entries(M; own = true)
        again = Method[]
        m.module === M && m in entries && push!(again, m)
        R = get(_ENTRY_REACH, M, nothing)
        if R !== nothing
            for key in eks, e in get(R, key, Method[])
                (e === m || any(x -> x === e, again)) && continue
                any(x -> x === e, entries) && _method_in_table(e, world) && push!(again, e)
            end
        end
        isempty(again) && continue
        # the bounds check (move 2) checks the edit where it checked the module's end
        @static if _BOUNDS_COMPILED
            if Bounds.use_bounds()
                Bounds.check_edit(M, m, again, mode)
                continue
            end
        end
        R2 = IdDict{Any,Vector{Method}}()
        cs = _check_methods(again; root = _package_root(M), reach = R2)
        R === nothing || _merge_reach!(R, R2)
        all(isfullytyped, cs) && continue
        # (the module's check no longer passes, but where its owner's edit is refused and goes: callers' checks read its
        # entries again, traits §14.3)
        (mode == 2 && m.module === M && ccall(:jl_generating_output, Cint, ()) == 0) || _mark_check!(M, false)
        r = FullyTypedModuleReport(M, (:off, :warn, :enforce)[mode + 1], SurfaceFault[], MethodCheck[c for c in cs if !isfullytyped(c)], String[])
        if m.module !== M
            msg = string("the method ", m, " at ", m.file, ":", m.line, " (", m.module, "), defined after the end of ", M,
                         ", changes what ", M, "'s checked entries run (traits §14.3, §12.2): ", m.module, " answers for it, not ", M,
                         ":\n", sprint(show, MIME"text/plain"(), r))
            _method_mode(m) == 2 && throw(DeclarationError(msg))
            _runtime_site(() -> @warn msg maxlog = 1 _id = Symbol(msg))
            continue
        end
        if mode == 2
            ccall(:jl_generating_output, Cint, ()) == 0 && Base.delete_method(m)
            throw(PackageCheckError(r))
        end
        _runtime_site(() -> @warn("@warn_not_fully_typed: " * sprint(show, MIME"text/plain"(), r)))
    end
    return nothing
end
