# Concreteness and fully typed mode (traits §14; lowering §14; compiler §2.7).
#
# Fully typed code: every call in it, and in what it calls, has known argument types, so code
# compiled by facts infers it as plain code does. `fully_typed(f, argtypes)` reports the calls the closed build's own
# check refuses, and the calls a session leaves to run time on a path that returns, read from the record of each
# inferred call (compiler §3.4), each with its root cause. The modes `@warn_not_fully_typed` and `@enforce_fully_typed` are the
# compiler's (compiler §2.7): code that fails them starts with a check that calls this library's hook.

const CC = Base.Compiler

"A call in the code that is dispatched when it runs (a run-time site), with its root cause."
mutable struct RuntimeSite
    const kind::Symbol      # :dispatch, :callee, :splat, :latest
    const code::Any         # the MethodInstance whose code holds it
    const file::Symbol
    const line::Int
    # `call`, the call at the types inference knows, and `cause`, from the call to its root cause, last. The session's sites are
    # many and few are shown: a function that makes both, until one is asked for
    texts::Any
end
RuntimeSite(kind::Symbol, @nospecialize(code), file::Symbol, line::Int, call::String, cause::Vector{String}) = RuntimeSite(kind, code, file, line, (call, cause))
Base.propertynames(::RuntimeSite) = (:kind, :code, :file, :line, :call, :cause)
function Base.getproperty(s::RuntimeSite, name::Symbol)
    name === :call && return _texts(s)[1]
    name === :cause && return _texts(s)[2]
    return getfield(s, name)
end
function _texts(s::RuntimeSite)
    t = getfield(s, :texts)
    t isa Tuple{String,Vector{String}} || (t = setfield!(s, :texts, _runtime_site(t)::Tuple{String,Vector{String}}))
    return t::Tuple{String,Vector{String}}
end

"""
A call that no method takes at the types it knows (rule 15; traits §14), and who answers for it: the module of the
frame that holds it, or of the owned frame above it whose call can only raise because of it (lifting). The site is
named at that frame's line; `call` is the call there, `cause` the failing call below it, then the calls that reach it.
`stakeholders` are the owners of the failing call's function and argument types: the ones who can act on it.
"""
struct NoMethodSite
    code::Any               # the MethodInstance whose code holds the statement
    file::Symbol
    line::Int
    call::String            # the call at the types it knows (where lifted, the owned frame's call that can only raise)
    cause::Vector{String}   # the failing call, then the calls that reach it
    owner::Union{Nothing,Module}   # the module of the frame that answers for it
    method::Any             # that frame's method
    stakeholders::Vector{Module}   # the owners of the failing call's function and argument types (Lemma O, facts §3)
end

"""
    FullyTypedReport

What `fully_typed` found (traits §14): the calls a closed build refuses (`sites`; none for code fully typed when
closed), the calls a build resolves and a session leaves to run time (`session_sites`), the calls that select a
pirate's method (`pirates`: settled, but a pirate's later change ends the code; strict mode refuses one defined later),
the entry's result type and, where it is abstract, its root cause.

The calls no method takes at the types they know, code that can only raise `MethodError` there, in three lists by
who answers for them (rule 15): `nomethods`, refused (code in `@enforce_fully_typed`, or the program's own: the entry
method's module and its submodules; none for code fully typed); `nomethods_reported` (code in `@warn_not_fully_typed`);
`nomethods_elsewhere` (Base's code, a plain package's: each raises the `MethodError` a session raises), counted per
owner by `nomethod_counts`.
"""
struct FullyTypedReport
    sig::Any
    sites::Vector{RuntimeSite}
    result::Any
    result_cause::Vector{String}
    complete::Bool          # false where the record's query stopped at its bound
    session_sites::Vector{RuntimeSite}
    pirates::Vector{RuntimeSite}
    refusals::Vector{String}  # the build's own refusals, one per error, as its verifier names them (traits §14)
    unread::Int               # the records the query had queued and did not read, where it stopped at its bound
    nomethods::Vector{NoMethodSite}            # refused: the calls no method takes at the types they know, or that are ambiguous there
    package::Bool             # the check of a package (`fully_typed(…; package = true)`), not of a program
    nomethods_reported::Vector{NoMethodSite}   # in code in `@warn_not_fully_typed`
    nomethods_elsewhere::Vector{NoMethodSite}  # in code of no mode that is not the program's: counted per owner
    asserted::Vector{String}  # the members by use whose result the build asserts within an operation's declaration (compiler §7.6)
    causes::Vector{Any}       # the causes of the refused calls (`sites`), each a `RefusalCause` with the calls it answers for
    by_name::Vector{Any}      # the exceptions the program prints by type and message, each with the call in its `showerror` that is refused
    raising::Vector{Any}      # the calls of the program's own code that can only raise, each a `RaisingCall`
    evaluates::Vector{RuntimeSite}   # the calls that evaluate code at run time: assumed to make no member the program does not name
end

"""
    nomethod_counts(report) -> Vector{Pair{Module,Int}}

The calls with no method at the types known that the report counts and does not refuse (`nomethods_elsewhere`), by
the package that owns their frame, most first (rule 15). Each raises the `MethodError` a session raises.
"""
# the package a module belongs to: its outermost module, or the outermost below `Main` for code of the session
function _owner_package(m::Module)
    while true
        p = parentmodule(m)
        (p === m || p === Main || Base.is_root_module(m)) && return m
        m = p
    end
end
function nomethod_counts(r::FullyTypedReport)
    c = Dict{Module,Int}()
    for s in r.nomethods_elsewhere
        s.owner === nothing && continue
        o = _owner_package(s.owner)
        c[o] = get(c, o, 0) + 1
    end
    return sort!(collect(c); by = p -> (-p.second, string(p.first)))
end

"""
    isfullytyped(report; session = false) -> Bool

Whether the code `fully_typed` checked is fully typed when closed: no call a closed build refuses, and no call that
no method takes at the types it knows in code that answers for it (`nomethods`, rule 15), and no call of the program's own
code that can only raise (`raising`). With `session = true`, fully typed in a session too: no call left to run time
in a session either (traits §14).
"""
isfullytyped(r::FullyTypedReport; session::Bool = false) =
    _resolved(r) && isempty(r.raising) && (!session || isempty(r.session_sites))
# (what a method's own mode asks: a call that can only raise raises there, as in any session)
_resolved(r::FullyTypedReport) = isempty(r.sites) && isempty(r.nomethods)

"""
    fully_typed(f, argtypes; package = false) -> FullyTypedReport

The calls in `f` at `argtypes`, and in what it calls, that a closed build from that signature cannot
resolve (traits §14, §16), each with its root cause through any number of layers, and the calls that no
method takes at the types they know (rule 15). Such a call is refused (`nomethods`) where its frame is in
`@enforce_fully_typed` or is the program's own code (`f`'s method's module and its submodules), or where a call
there can only raise because of it; reported (`nomethods_reported`) in `@warn_not_fully_typed`; counted elsewhere
(`nomethods_elsewhere`, `nomethod_counts`). A call of the program's own code that raises at the types and constants it is
given, and that can return at others its method takes, is refused too (`raising`), with what it raises: a column that a
table's schema lacks, a field that a struct lacks, `sqrt(-1.0)`. A raise on purpose is none: `error("…")`, `throw(e)`, a
helper that only raises, a raise that the function itself catches. `f` is fully typed there exactly where these lists
are empty: it then builds under `juliac --trim`, and the build refuses the calls listed. The check is the
build's own, run in the session with every member the session has: a call on a value known only by its
trait is resolved by the members. The report lists apart the calls a build resolves and a session leaves
to run time (`isfullytyped(report; session = true)` asks for none), and the calls that select a pirate's method.

With `package = true`, the check of a package's code rather than a program's (traits §14): a trait with no
member yet passes no code vacuously. An operation's call at it is typed by its declared result, and the
code after it is checked.
"""
fully_typed(@nospecialize(f), @nospecialize(argtypes::Tuple); package::Bool = false) =
    fully_typed_by_type(Base.signature_type(f, argtypes); package)
fully_typed(@nospecialize(f), @nospecialize(argtypes::Type{<:Tuple}); package::Bool = false) =
    fully_typed(f, Tuple(argtypes.parameters); package)

# `verify_main` reads a whole program
const _VERIFY_BOUND = 100_000

# What a program finds in `stdin`, `stdout` and `stderr`: where it starts, Julia stores in each a stream of the type of what is
# there, a file, a pipe or a terminal (`Base.reinit_stdio`). A check takes a global that a start assigns (code of an `__init__`) at
# the types stored there, and any other at the value the session holds. So each program is checked beside this start, which only
# stores, and raises what Julia's can raise (a caught error is one of those the program's code raises): the verdict is the same
# wherever this session prints, and code that reads no stream costs nothing more.
module Start
    const In = Union{IOStream, Base.PipeEndpoint, Base.TTY}
    const Out = Union{In, IOContext{IOStream}, IOContext{Base.PipeEndpoint}, IOContext{Base.TTY}}     # (`--color`)
    const Raised = Union{SystemError, Core.PrecompilableError, Base.CodePointError{UInt32}}
    __init__() = nothing                               # (this module's own: Julia runs it)
    @noinline function __init__(r::Base.RefValue{Any})  # (checked, never run)
        setglobal!(Base, :stdin, r[]::In)
        setglobal!(Base, :stdout, r[]::Out)
        setglobal!(Base, :stderr, r[]::Out)
        throw(r[]::Raised)
    end
end
const _START = Tuple{typeof(Start.__init__),Base.RefValue{Any}}

# (`beside`: signatures a build compiles beside the program, for its driver)
function fully_typed_by_type(@nospecialize(sig); world::Union{Nothing,UInt} = nothing, package::Bool = false, beside::Vector{Any} = Any[])
    _build_base()                                   # (read before the world is taken)
    package || (beside = Any[beside; _START])
    package || world !== nothing || _forget_by_name!()
    latest = world === nothing
    world === nothing && (world = Base.get_world_counter())
    # the session's calls left to run time and their root causes, from the record of each inferred call (compiler §3.4)
    q = _record_sites(sig, world)
    got = _build_sites(sig, world, q; package, beside)
    # an error whose `showerror` the build cannot compile prints by its type and its message, and the check is asked again:
    # each time for the errors the code below them hid
    while latest && !package && got !== nothing && !isempty(got[8])
        foreach(_print_by_name!, got[8])
        got = _build_sites(sig, Base.get_world_counter(), q; package, beside)
    end
    got === nothing && return FullyTypedReport(sig, q.sites, q.result, q.result_cause, q.complete, RuntimeSite[], RuntimeSite[],
                                               String[], q.unread, NoMethodSite[], package, NoMethodSite[], NoMethodSite[], String[],
                                               _causes_unread(q.sites), Any[], Any[], RuntimeSite[])
    sites, used, refusals, nm, asserted, pirates = got[1:6]
    # the session's run-time sites that no refusal of the build names: a build resolves them (traits §14)
    session = RuntimeSite[q.sites[k] for k in eachindex(q.sites) if !(k in used)]
    # the verdict is the build's own check, whole; the query's sites and causes are cut where it stopped (open issue 259)
    return FullyTypedReport(sig, sites, q.result, q.result_cause, q.complete, session, pirates, refusals, q.unread,
                            nm[1], package, nm[2], nm[3], asserted, got[9], Any[(x[1], x[3]) for x in _BY_NAME], got[10], package ? RuntimeSite[] : _evaluating_sites(got[7]))
end

# The compiler, run in the world where Julia's image ends: its code is in that image, and no package ends it there. In the
# latest world a method of a compiler function ends that code (the bounds check's own interpreter defines some), and the first
# report would compile the compiler again (finding 665). Memberships are asked in `world`, the one the code is read for.
# (Not the compiler's own world: it is before the closed check's verifier, and there a member of a family is not checked at
# its first use, so a report would miss what the session finds at it.)
function _in_compiler(f, world::UInt, args...)
    mq = ccall(:jl_set_membership_query_world, UInt, (UInt,), world)
    try
        return Core._call_in_world(Base.get_require_world(), f, args...)
    finally
        ccall(:jl_set_membership_query_world, UInt, (UInt,), mq)
    end
end

const _NO_PARENTS = CC.TrimVerifier.ParentMap()
const _CHECKS_KEPT = Dict{Any,Any}()     # (entry signature, build Base, package, modular) => a package's closed check kept for the entry; build Base => the programs' one
# The kept checks ended, their code taken out of the caches: a session keeps them for the next call; a process that writes
# an image has none, and the image would hold their code (traits §14.1, the check leaves nothing in the world)
function _drop_kept_checks!()
    world = Base.get_world_counter()
    for c in values(_CHECKS_KEPT)
        _in_compiler(CC.closed_drop!, world, c, world)
    end
    empty!(_CHECKS_KEPT); _PROGRAM_ENTRY[] = _EMPTY_ENTRY[] = _LAST_ANSWER[] = nothing
    return nothing
end
function _end_kept_check!(@nospecialize(key), world::UInt)
    keep = pop!(_CHECKS_KEPT, key, nothing)
    keep === nothing || _in_compiler(CC.closed_drop!, world, keep, world)
    return nothing
end
# The check of the programs asked about in this session: one, for its code that read no member is the same in every
# program. What read the members is this entry's own, by the types its code uses (compiler §7.6): it ends, with its
# callers, where another entry is asked about, as between two rounds of one check. Taken out while it is used: a report
# asked for meanwhile has a check of its own, and a check that raised is dropped (`_keep_program_check!`)
const _PROGRAM_ENTRY = Ref{Any}(nothing)
const _EMPTY_ENTRY = Ref{Any}(nothing)               # the entry, and the world, that the check begun with nothing answered last
const _LAST_ANSWER = Ref{Any}(nothing)               # the program's check that answered last
# The calls in code, for the test after each question (`_hidden_recursion`): an instance's callers; by method, each call of one of its
# instances that a recursion can limit (caller, callee, whether one of several matches) and the methods that call it
struct _Calls
    callers::IdDict{Core.MethodInstance,Vector{Core.MethodInstance}}
    calls::IdDict{Any,Vector{Tuple{Core.MethodInstance,Core.MethodInstance,Bool}}}
    methods::IdDict{Any,IdSet{Any}}
    limited::IdSet{Any}                              # the instances named that got no code, a recursion above them limited
end
_Calls() = _Calls(IdDict{Core.MethodInstance,Vector{Core.MethodInstance}}(), IdDict{Any,Vector{Tuple{Core.MethodInstance,Core.MethodInstance,Bool}}}(), IdDict{Any,IdSet{Any}}(), IdSet{Any}())
# those in the code that checks left for every program, and in the frames they inferred without giving them code: the session's first, then
# those of each image loaded (`kept_store.jl`)
const _KEPT_CALLS = _Calls[]
# The instances whose code holds a call that a recursion above it limits, where the question met them on that way. What a check finds for
# them depends on where it came from: their code, and what rests on it, is kept for none, in this session and in those that load its image
const _KEPT_FOR_NONE = IdSet{Any}()
# (a type without parameters is never more complex than another, compiler `type_more_complex`: no recursion limits a call at such types)
_never_limited(mi::Core.MethodInstance) = !(mi.def::Method).isva && mi.specTypes isa DataType && all(@nospecialize(T) -> T isa DataType && isempty(T.parameters), mi.specTypes.parameters)
function _add_calls!(c::_Calls, mi::Core.MethodInstance, edges)
    several, seen = 0, IdSet{Any}()
    for e in edges
        e isa Int && (several = abs(e) > 1 ? abs(e) : 0)
        e isa Core.CodeInstance && (e = CC.get_ci_mi(e))
        (e isa Core.MethodInstance && e.def isa Method) || continue
        one = several > 0
        one && (several -= 1)
        e in seen && !one && continue
        push!(seen, e)
        push!(get!(() -> Core.MethodInstance[], c.callers, e), mi)
        push!(get!(() -> IdSet{Any}(), c.methods, e.def), mi.def)
        _never_limited(e) || push!(get!(() -> Tuple{Core.MethodInstance,Core.MethodInstance,Bool}[], c.calls, e.def), (mi, e, one))
    end
    return nothing
end
# (`kept`: it reads what the checks before it left for every program, and leaves such code itself)
function _empty_program_check(@nospecialize(base), world::UInt; kept::Bool = false)
    keep = CC.ClosedCheck(base; package = false, modular = false, kept)
    _in_compiler(CC.closed_errors!, world, keep.tables)         # the errors the program can raise are known, as in its build (traits §16)
    return keep
end
function _take_program_check!(@nospecialize(sig), world::UInt, @nospecialize(base))
    keep = get(_CHECKS_KEPT, base, nothing)
    keep === nothing && return _empty_program_check(base, world; kept = _KEEP_CHECKS[])
    keep = keep::CC.ClosedCheck
    delete!(_CHECKS_KEPT, base)
    _PROGRAM_ENTRY[] === sig && return keep
    # what holds for every program is kept under an owner of its own: the rest was the other entry's
    _in_compiler(CC.closed_drop!, world, keep, world)
    empty!(keep.opinsts); empty!(keep.tables.members_read)
    return keep
end
function _keep_program_check!(keep::CC.ClosedCheck, @nospecialize(sig), world::UInt, @nospecialize(key), whole::Bool)
    drop = whole ? get(_CHECKS_KEPT, key, nothing) : keep
    drop === nothing || _in_compiler(CC.closed_drop!, world, drop, world)
    whole || return nothing
    _CHECKS_KEPT[key] = _LAST_ANSWER[] = keep
    key isa Tuple ? (_EMPTY_ENTRY[] = (sig, world)) : (_PROGRAM_ENTRY[] = sig)
    return nothing
end
# The code instances of `mi` the check reads in `world`: its own, and those kept for every program, the first made first
function _check_codes(keep::CC.ClosedCheck, mi::Core.MethodInstance, world::UInt)
    out = Any[]
    ci = isdefined(mi, :cache) ? mi.cache : nothing
    while ci !== nothing
        CC.reads_owner(ci.owner, keep) && ci.min_world <= world <= ci.max_world && pushfirst!(out, ci)
        ci = isdefined(ci, :next) ? ci.next : nothing
    end
    return out
end
# The code of the check that an entry reaches, callees first: through the edges of each code instance, which name the
# callees it calls and those it inlined. What is reached is what a check from nothing reaches: an instance whose answer such code took, and
# whose own code has ended since or was another program's, is inferred again, with the check's `interp`. Whose answer was taken is named by
# a code instance; an instance named alone gave none, and has no code from nothing either, nor has one that a recursion above it limited.
# So this ends: what it infers names no answer without its code but a limited one's
function _reached_codes(keep::CC.ClosedCheck, mi::Core.MethodInstance, world::UInt, interp = nothing)
    out, seen, work, gave = Any[], IdSet{Any}(), Any[(mi, false)], IdSet{Any}()
    while !isempty(work)
        (m, done) = pop!(work)::Tuple{Core.MethodInstance,Bool}
        cis = _check_codes(keep, m, world)
        if isempty(cis) && interp !== nothing && m in gave && !(m in seen) && !_limited_there(keep, m) && m.def isa Method && !_is_membership_method(m.def)
            cc(f, xs...) = Base.invoke_in_typeinf_world(f, xs...)
            cc(CC.typeinf_ext, cc(CC.interp_for_policy, interp, cc(CC.mi_policy_facts_at, m, true)), m, CC.SOURCE_MODE_NOT_REQUIRED)
            cis = _check_codes(keep, m, world)
        end
        isempty(cis) && (m in gave && push!(seen, m); continue)      # (one named alone may still be named by an answer)
        done && (append!(out, cis); continue)
        m in seen && continue
        push!(seen, m); push!(work, (m, true))
        for ci in Iterators.reverse(cis)
            isdefined(ci, :edges) || continue
            for e in Iterators.reverse((ci::Core.CodeInstance).edges)
                e isa Core.CodeInstance && (e = CC.get_ci_mi(e); push!(gave, e))
                e isa Core.MethodInstance && !(e in seen) && push!(work, (e, false))
            end
        end
    end
    return out
end
_limited_there(keep::CC.ClosedCheck, mi::Core.MethodInstance) = mi in keep.limited || any(c -> mi in c.limited, _KEPT_CALLS)
# Whether code that was there hid a recursion whose types grow from the last question. Inference judges a call by the nearest frame
# above it that is a recursion of the same method (compiler, `edge_matches_sv`), and limits the call where its types are more complex
# than inference allows. Where the caller has its code already, inference does not meet the call. If the frame is the question's own,
# it would have been limited there:
# - the call is in code kept from another question: the answer would be another than an empty check's, the build's own. That code ends, and
#   the question is asked again. True;
# - it is in code the question made earlier: the answer is an empty check's, but neither the frame's code nor the call's caller's is what a
#   question that begins elsewhere gives them.
# In both, the caller is kept for none from then on (`_KEPT_FOR_NONE`): what is kept hides the recursion from no later question.
# (Where the call and the frame are both in kept code, the question that made the frame's was asked this.)
# `held`: the check's own code that a question before this one made
function _hidden_recursion(keep::CC.ClosedCheck, held::IdSet{Any}, world::UInt)
    own, old, mine = _Calls(), _Calls(), IdSet{Any}()      # the question's calls, those of `held`, the instances inferred for the question
    for ci in keep.codes
        ci = ci::Core.CodeInstance
        (ci.min_world <= world <= ci.max_world && isdefined(ci, :edges)) || continue
        mi = CC.get_ci_mi(ci)
        ci in held ? _add_calls!(old, mi, ci.edges) : (push!(mine, mi); _add_calls!(own, mi, ci.edges))
    end
    isempty(mine) && return false
    for f in keep.uncached                               # (the question's frames without code)
        mi = (f::Core.SimpleVector)[1]::Core.MethodInstance
        push!(mine, mi); _add_calls!(own, mi, f[2]::Vector{Any})
    end
    all = keep.kept === nothing ? _Calls[own, old] : _Calls[own; old; _KEPT_CALLS]
    cycle = _method_cycles(all)
    above = IdDict{Any,Vector{Core.MethodInstance}}()    # the instances of a method in a cycle that the question made, or calls
    for mi in mine
        haskey(cycle, mi.def) && push!(get!(() -> Core.MethodInstance[], above, mi.def), mi)
    end
    for mi in keys(own.callers)
        mi in mine || haskey(cycle, mi.def) && push!(get!(() -> Core.MethodInstance[], above, mi.def), mi)
    end
    again, limiting, hiding = false, IdSet{Any}(), IdSet{Any}()      # the frames that would have limited a call, and the callers of such a call: in the check's own code; in kept code
    may = IdDict{Core.MethodInstance,Vector{Core.MethodInstance}}()        # a callee, with the frames that limit it whatever its caller holds
    under = IdSet{Any}()                                 # the instances with no frame of the method above them
    for (m, as) in above, c in all, (caller, callee, several) in get(c.calls, m, ())
        c === own && empty!(under)                       # (the first of `all`: another method)
        (cycle[m] === get(cycle, caller.def, 0) && !(caller in under)) || continue
        those = as
        if !(several || caller.def === m)
            those = get(may, callee, nothing)
            those === nothing && (those = may[callee] = Core.MethodInstance[a for a in as if _limited(callee, a, a, false)])
        end
        (any(a -> _limited(callee, a, caller, several), those) && _meets!(limiting, under, all, mine, cycle, caller, callee, several)) || continue
        push!(c === own || c === old ? limiting : hiding, caller)
        again |= c !== own
    end
    if keep.kept !== nothing
        # (an instance that got no code is in its callers')
        for (from, owner) in ((limiting, keep), (hiding, keep.kept))
            marked, work = IdSet{Any}(), collect(Any, from)
            while !isempty(work)
                mi = pop!(work)
                mi in marked && continue
                push!(marked, mi)
                any(ci -> ci.owner === owner, _check_codes(keep, mi, world)) || append!(work, _callers(all, mi))
            end
            union!(_KEPT_FOR_NONE, marked)
        end
        isempty(hiding) || _end_hiding!(hiding, world)
    end
    return again
end
# Ends the kept code of these instances and what rests on it, and forgets its calls
function _end_hiding!(hiding::IdSet{Any}, world::UInt)
    gone, work = IdSet{Any}(), collect(Any, hiding)
    while !isempty(work)
        mi = pop!(work)::Core.MethodInstance
        mi in gone && continue
        push!(gone, mi)
        for c in _KEPT_CALLS; append!(work, get(c.callers, mi, ())); end
        ci = isdefined(mi, :cache) ? mi.cache : nothing
        while ci !== nothing
            ci.owner === _BUILD_BASE && ci.max_world == typemax(UInt) && _in_compiler(CC.closed_end_code!, world, ci, world)
            ci = isdefined(ci, :next) ? ci.next : nothing
        end
    end
    for c in _KEPT_CALLS
        for l in values(c.calls); filter!(x -> !(x[1] in gone), l); end
        for l in values(c.callers); filter!(x -> !(x in gone), l); end
    end
    return nothing
end
function _callers(all::Vector{_Calls}, mi::Core.MethodInstance)
    out = Core.MethodInstance[]
    for c in all; haskey(c.callers, mi) && append!(out, c.callers[mi]); end
    return out
end
# Whether a frame of the question's own is the nearest one that inference judges the call by, and limits it: each is added to `limiting`
function _meets!(limiting::IdSet{Any}, under::IdSet{Any}, all::Vector{_Calls}, made::IdSet{Any}, cycle::IdDict{Any,Int}, caller::Core.MethodInstance, callee::Core.MethodInstance, several::Bool)
    m, own = callee.def, cycle[callee.def]
    meets(p) = p.def === caller.def
    # (a call at types of other definitions passes over a frame, compiler `recursion_by_definitions`)
    concrete = caller.def !== m && CC.at_concrete_types(caller.specTypes)
    passes(a, n) = concrete && n < CC.MAX_FRAMES_PASSED_OVER && CC.at_concrete_types(a.specTypes) && CC.lacks_definition(callee.specTypes, a.specTypes)
    met = found = false
    seen, work = [IdSet{Any}() for _ in 0:CC.MAX_FRAMES_PASSED_OVER], [(caller, 0)]      # a frame above the call, and how many it passed over
    while !isempty(work)
        a, n = pop!(work)
        (a in seen[n+1] || a in under || get(cycle, a.def, 0) !== own) && continue
        push!(seen[n+1], a)
        up = _callers(all, a); found |= a.def === m
        # one of several matches is judged by every frame of its method; the only match by one with a caller of the same method as its own
        if a.def === m && a !== callee && (several || any(meets, up))
            if !passes(a, n)
                # (a held frame judged the call before, unless it had no such caller then: one that an inference began with)
                (a in made || !several && Base.all(p -> !meets(p) || p in made, up)) && _limited(callee, a, caller, several) && (met = true; push!(limiting, a))
                continue
            end
            n += 1
        end
        append!(work, ((p, n) for p in up))
    end
    found || union!(under, seen[1])
    return met
end
# whether inference limits the call at `mi` of `caller`, a recursion of the frame `frame` (compiler, `limited_signature`)
function _limited(mi::Core.MethodInstance, frame::Core.MethodInstance, caller::Core.MethodInstance, several::Bool)
    mi === frame && return false
    T, m = mi.specTypes, mi.def::Method
    len(@nospecialize(t)) = length((Base.unwrap_unionall(t)::DataType).parameters)
    hard = several || isdefined(m, :recursion_relation)
    by = m === caller.def ? caller.specTypes : hard ? m.sig : frame.specTypes
    n = m === caller.def ? max(len(m.sig) + 1, len(by)) : len(m.sig) + 1
    return CC.limit_type_size(T, by, hard ? by : caller.specTypes, CC.InferenceParams().tuple_complexity_limit_depth, n) !== T
end
# whether the call at `mi` is one more step of a recursion whose types grow from `first`: for the walk of the session's records
function _grown(mi::Core.MethodInstance, first::Core.MethodInstance, passes::Bool)
    T, F, S = mi.specTypes, first.specTypes, (mi.def::Method).sig
    passes && CC.lacks_definition(T, F) && return false
    len(@nospecialize(t)) = length((Base.unwrap_unionall(t)::DataType).parameters)
    return CC.limit_type_size(T, F, F, CC.InferenceParams().tuple_complexity_limit_depth, max(len(S) + 1, len(F))) !== T
end
# What a question leaves to those after it: its code that holds for every program, with its calls and those of the frames that got no code
function _leave!(keep::CC.ClosedCheck, world::UInt)
    keep.kept === nothing && return nothing
    isempty(_KEPT_CALLS) && push!(_KEPT_CALLS, _Calls())
    _leave!(_KEPT_CALLS[1], keep, world)
    _note_left!(keep)
    return nothing
end
function _leave!(calls::_Calls, keep::CC.ClosedCheck, world::UInt)
    union!(keep.reads, _KEPT_FOR_NONE)
    _in_compiler(CC.closed_keep!, world, keep)
    named, frames = Any[], IdDict{Any,Vector{Any}}()
    for f in keep.uncached
        push!(get!(() -> Any[], frames, (f::Core.SimpleVector)[1]), f[2])
    end
    empty!(keep.uncached)
    for ci in keep.made
        ci = ci::Core.CodeInstance
        _add_calls!(calls, CC.get_ci_mi(ci), ci.edges); append!(named, ci.edges)
    end
    # (a frame without code is in the code of its callers: it is there where one of them is kept)
    while !isempty(named)
        mi = pop!(named)
        mi isa Core.CodeInstance && (mi = CC.get_ci_mi(mi))
        for edges in something(pop!(frames, mi, nothing), ())
            isempty(_check_codes(keep, mi::Core.MethodInstance, world)) || continue
            _add_calls!(calls, mi, edges::Vector{Any}); append!(named, edges)
            mi in keep.limited && push!(calls.limited, mi)
        end
    end
    return nothing
end
# The methods that call themselves, themselves or through others, each with its cycle's number (Tarjan's components)
function _method_cycles(calls::Vector{_Calls})
    others(@nospecialize(m)) = Iterators.flatten(get(c.methods, m, ()) for c in calls)
    order, low, open, stack, cycle = IdDict{Any,Int}(), IdDict{Any,Int}(), IdSet{Any}(), Any[], IdDict{Any,Int}()
    function visit(@nospecialize(m))
        order[m] = low[m] = length(order) + 1
        push!(stack, m); push!(open, m)
        for e in others(m)
            if !haskey(order, e)
                visit(e)
                low[m] = min(low[m], low[e])
            elseif e in open
                low[m] = min(low[m], order[e])
            end
        end
        low[m] == order[m] || return nothing
        alone = stack[end] === m && !any(e -> e === m, others(m))
        while true
            e = pop!(stack); delete!(open, e)
            alone || (cycle[e] = order[m])
            e === m && return nothing
        end
    end
    for c in calls, m in keys(c.methods)
        haskey(order, m) || visit(m)
    end
    return cycle
end
const _BUILD_KINDS = (
    "unresolved call to function" => :splat,
    "unresolved argument to call" => :splat,
    "builtin `Core.invokelatest`" => :latest,
    "builtin `Core.invoke_in_world`" => :latest,
    "unresolved call" => :dispatch,
)

_a_no_asks_again() = true                                 # (a function: a gate takes the rule out)

"""
The calls a closed build from `sig` refuses (traits §14, §16; compiler §2.7): the build's own check,
run in the session. Fully typed code is exactly the code with none. Each call is named as the build
names it; where the session's record names the same call or a call above it as left to run time (`q`, by the
call's place in the code as written: its instance and statement), the site and its root cause are the session's.
A call that no method takes at the types it knows (the verifier's "no method", traits §14) is listed apart, with the
calls that reach it, by who answers for it (rule 15): refused, reported, elsewhere.
Returns the sites, the indices of the session's sites they name, the refusals' texts, the "no method" sites' three
lists, the asserted results, the calls that select a pirate's method (`_pirate_sites`) and the check's code the entry reaches;
`nothing` where `sig` selects no one method. `package`: the check of a package, not of a program (traits §14).
"""
function _build_sites(@nospecialize(sig), world::UInt, q; package::Bool = false, beside::Vector{Any} = Any[], empty::Bool = false, tries::Int = 0)
    ms = Base._methods_by_ftype(sig, 1, world)
    (ms isa Vector && length(ms) == 1) || return nothing
    mi = CC.specialize_method(ms[1]::Core.MethodMatch)
    # the program's own code (rule 15): the module of `f`'s method and its submodules, a root module being none
    pm = (ms[1]::Core.MethodMatch).method.module
    program = Base.is_root_module(pm) ? Core : pm
    base = _build_base()
    # the check kept between calls for this entry and this build's Base (open issue 258): its code is ended by the
    # definitions after it, and the code that read the program's members is inferred again at each call. Kept by the
    # entry's signature, not its instance: an edit that redefines the entry's method ends the code that reached it,
    # and keeps the rest
    # (a package's check stops at declarations unless asked not to: an obligation's discharge reads the callee's code)
    modular = package && _MODULAR[]
    reused = !package && _PROGRAM_ENTRY[] === sig && haskey(_CHECKS_KEPT, base)
    # (`empty`: a check of its own that starts with nothing, beside the programs' one; it is kept for no other question)
    alone = !package && (empty || _EMPTY_ENTRY[] == (sig, world))
    key = package ? (sig, base, package, modular) : alone ? (base, :empty) : base
    empty && _end_kept_check!(key, world)
    # (a program's is taken out while it is used, see above)
    keep = package ? get!(() -> CC.ClosedCheck(base; package, modular), _CHECKS_KEPT, key)::CC.ClosedCheck :
        alone ? something(pop!(_CHECKS_KEPT, key, nothing), _empty_program_check(base, world))::CC.ClosedCheck : _take_program_check!(sig, world, base)
    held = IdSet{Any}(keep.codes)         # (its own from the question before; what is kept for every program is under another owner)
    empty!(keep.uncached)
    whole = false
    # (the refusals are read, and their causes, while the check's tables hold)
    # The reader is the check's, not an option of the call: the compiler's method for the options is one, in the library's image
    keep.reader = function (errors, parents, interp)
        reached = _reached_codes(keep, mi, world, interp)
        return _read_refusals(errors, parents, interp, q, program, pm, package, () -> reached, world),
            package ? Any[] : _raising_calls(reached, pm, interp, world), reached
    end
    read, raising, codes = try
        found = _with_build_settings(() -> _in_compiler(Core.kwcall, world, (; keep, beside = _instances(beside, world)), CC.closed_check, Any[mi], world))
        whole = true
        found[5]
    finally
        package || _keep_program_check!(keep, sig, world, key, whole)
    end
    # an answer that rests on kept code is the one an empty check gives, but where a recursion's types grow
    if !alone
        if _hidden_recursion(keep, held, world)
            package && return _build_sites(sig, world, q; package, beside, empty = true)
            _PROGRAM_ENTRY[] = nothing                   # (without the kept code that hid it: each time there is less, and after three with none)
            return _build_sites(sig, world, q; beside, empty = tries == 3, tries = tries + 1)
        end
        package || _leave!(keep, world)
    end
    sites, used, refusals, nomethods, asserted, by_name, causes = read
    # The program's own code, kept since the last question, may hold members that the program no longer makes: those that only an edited
    # program made, or that the code which split over them makes itself. A yes that counts more members is still right, a no may not be. So a
    # plain yes stands, and anything else is asked again with the members counted from nothing, now and at the next question
    if _a_no_asks_again() && !(package || isempty(refusals) && all(isempty, nomethods[1:2]) && isempty(asserted) && isempty(raising))
        _PROGRAM_ENTRY[] = nothing
        reused && !alone && return _build_sites(sig, world, q; beside)
    end
    return sites, used, refusals, nomethods, asserted, _pirate_sites(codes, world), codes, by_name, causes, raising
end
function _read_refusals(errors, parents, interp, q, program::Module, pm::Module, package::Bool, codes, world::UInt)
    known = q.sites
    sites = RuntimeSite[]
    nomethods = (NoMethodSite[], NoMethodSite[], NoMethodSite[])   # refused, reported, elsewhere
    places = Any[]                         # of each site: the statement and the calls above it, as written
    used = Set{Int}()
    refusals = String[]
    asserted = String[]
    seen = Set{Tuple{Symbol,Int,String}}()
    V = CC.TrimVerifier
    for (warn, e) in errors
        # a member by use whose result the build asserts (compiler §7.6): named, never refused
        if e isa V.DeclaredWider
            e.site.desc in asserted || push!(asserted, e.site.desc)
            continue
        end
        if e isa V.NoMethod
            # a call that can only raise `MethodError`, by who answers for it (rule 15)
            warn || push!(refusals, string(e.site.desc, " from statement ",
                                           sprint(io -> V.verify_print_stmt(io, e.site.codeinfo, e.site.sptypes, e.site.stmtidx))))
            _nomethod_sites!(nomethods, seen, e, parents, program)
            continue
        end
        warn && continue                       # a call that only raises: the build accepts it
        push!(refusals, e isa V.CallMissing ?
              string(e.desc, " from statement ", sprint(io -> V.verify_print_stmt(io, e.codeinfo, e.sptypes, e.stmtidx))) :
              sprint(show, e))
        e isa V.CallMissing || continue
        frames = V.verify_create_stackframes(e.codeinst, e.stmtidx, parents)
        file, line = isempty(frames) ? (Symbol("?"), 0) : (Symbol(frames[1].file), Int(frames[1].line))
        call = sprint(io -> V.verify_print_stmt(io, e.codeinfo, e.sptypes, e.stmtidx))
        (file, line, call) in seen && continue
        push!(seen, (file, line, call))
        code = CC.get_ci_mi(e.codeinst)
        # an instance the program made at a type that is no declared type: the program's line answers (rule 18)
        r18 = program === Core ? nothing : _rule18_site(e.codeinst, e.stmtidx, parents, program)
        if r18 !== nothing
            (f18, l18, c18, why) = r18
            (f18, l18, c18) in seen && continue
            push!(seen, (f18, l18, c18))
            cause = String[why, string(e.desc, ": ", replace(call, r"\s+" => " "), " at ", file, ":", line)]
            push!(sites, RuntimeSite(:instance, code, f18, l18, c18, cause)); push!(places, ())
            # the session's sites on the way are this one's
            for (fmi, fpc) in _chain_places(e, parents)
                k = get(q.at, (fmi, fpc), nothing)
                k === nothing || push!(used, k)
            end
            continue
        end
        # the session's site for it: the same call, or the nearest call above it that the session leaves to run time
        # (the build compiles a callee the session leaves to run time, and refuses a call below it), each by its place
        # in the code as written: the frame of the statement's inlining scope and the statement's index there.
        # The report then names the call in the user's code, with its root cause
        # A call above counts only where the build did not know the callee's argument types either: where
        # it compiled the callee for concrete types (a member the session compiles once, compiler §7.6),
        # the session's cause there is the session's, not the build's
        k = nothing
        ci, idx, callee = e.codeinst, e.stmtidx, nothing
        walked = IdSet{Any}()                  # a recursion's parents form a cycle: each frame once
        while !(ci in walked)
            push!(walked, ci)
            if callee === nothing || !Base.isdispatchtuple(CC.get_ci_mi(callee).specTypes)
                di = ci === e.codeinst ? e.codeinfo.debuginfo : ci.debuginfo
                for (fmi, fpc) in Iterators.reverse(_written_frames(di, idx))
                    k = get(q.at, (fmi, fpc), nothing)
                    k === nothing || break
                end
                k === nothing || break
            end
            up = get(parents, ci, nothing)
            up === nothing && break
            callee = ci
            ci, idx = up
        end
        if k !== nothing
            push!(used, k)
            x = known[k]
            (x.file, x.line, x.call) in seen && continue
            push!(seen, (x.file, x.line, x.call))
            push!(sites, RuntimeSite(x.kind, x.code, x.file, x.line, x.call, x.cause)); push!(places, _chain_places(e, parents))
            continue
        end
        kind = :build
        for (text, kd) in _BUILD_KINDS
            occursin(text, e.desc) && (kind = kd; break)
        end
        cause = String[e.desc]
        for f in frames[2:end]
            push!(cause, "reached from $(f.func) at $(f.file):$(f.line)")
            length(cause) > 6 && break
        end
        push!(sites, RuntimeSite(kind, code, file, line, call, cause)); push!(places, _chain_places(e, parents))
    end
    by_name = package || isempty(refusals) ? Any[] : _unprintable(errors, parents)
    return sites, used, refusals, nomethods, asserted, by_name, _causes(sites, places, world, pm, codes, interp)
end
_causes_unread(sites) = Any[_plain_cause(sites, Int[i]) for i in eachindex(sites)]
function _instances(sigs::Vector{Any}, world::UInt)
    out = Any[]
    for s in sigs
        ms = Base._methods_by_ftype(s, 1, world)
        (ms isa Vector && length(ms) == 1) && push!(out, CC.specialize_method(ms[1]::Core.MethodMatch))
    end
    return out
end
# the exceptions whose `showerror` holds a refused call: of each, the nearest `showerror(io, e::T)` that reaches it, where
# it does not print by name already
function _unprintable(errors, parents)
    out = Any[]
    for (warn, e) in errors
        (warn || !(e isa CC.TrimVerifier.CallMissing)) && continue
        for (mi, _) in _chain_places(e, parents)
            mi isa Core.MethodInstance || continue
            ps = (Base.unwrap_unionall(mi.specTypes)::DataType).parameters
            (length(ps) >= 3 && ps[1] === typeof(Base.showerror)) || continue
            T = ps[3]
            (T isa DataType && T <: Exception && isconcretetype(T)) || continue
            any(x -> x[1] === T, _BY_NAME) || any(x -> x[1] === T, out) || push!(out, (T, sprint(show, e)))
            break
        end
    end
    return out
end

# the places in the code as written of a fault's statement and of the calls that reach it (the build's callers): each
# frame of each statement's inlining scope, the innermost first
function _chain_places(e, parents)
    out = Tuple{Any,Int}[]
    ci, idx = e.codeinst, e.stmtidx
    walked = IdSet{Any}()
    while !(ci in walked)
        push!(walked, ci)
        di = ci === e.codeinst ? e.codeinfo.debuginfo : ci.debuginfo
        append!(out, Iterators.reverse(_written_frames(di, idx)))
        up = get(parents, ci, nothing)
        up === nothing && break
        ci, idx = up
    end
    return out
end

"""
The calls of the build's check's code that select a pirate's method (facts §11.3's lint; traits §14): each dispatch edge
of each code instance the entry reaches (`_reached_codes`), whose method is neither owned nor Julia's, nor a membership's
method, and whose definer holds no stake in the call's signature. Settled, but a later change by the pirate ends the code. Named at the call's
line where the caller's record reaches the edge, else at the caller's method; one per line, in the order of the files and lines (the code's
own order is that in which the checks of the session made it).
"""
function _pirate_sites(codes::Vector{Any}, world::UInt)
    pirates = RuntimeSite[]
    for ci in codes
        ci = ci::Core.CodeInstance
        isdefined(ci, :edges) || continue
        caller = CC.get_ci_mi(ci)
        for (sigx, e) in CC.ForwardToBackedgeIterator(ci.edges)
            e isa Core.MethodInstance || continue          # (a binding, a method table's edge)
            m = e.def
            m isa Method || continue
            # (a membership's method, `Core.implements`, is the edge of a membership answer the code folded, which no
            # call selects (compiler §5.6); who may declare the membership is the membership's own rule, traits §12.1)
            _is_membership_method(m) && continue
            T = sigx isa CC.CallSigBackedge ? sigx.sig : sigx isa Type ? sigx : e.specTypes
            _owned_or_julia(m) && continue
            definer = owner(m.module)
            definer === (@__MODULE__) && continue          # (the library's own methods, of `Dynamic` and `compiled_for`: the design's)
            (_stakeholder(definer, T) || _no_pirate(m)) && continue
            file, line = _edge_place(ci, caller, e)
            push!(pirates, RuntimeSite(:pirate, caller, file, line, _callform(T),
                String["selects a pirate's method, defined by $(definer): $(m.name) at $(m.file):$(m.line)"]))
        end
    end
    sort!(pirates; by = p -> (string(p.file), p.line, p.call))
    return unique!(p -> (p.file, p.line), pirates)
end
# The calls of code that is neither Julia's nor this library's which evaluate code at run time (`eval`, `@eval`, `include`): a check
# and a build are of the code they are given, so a member that only evaluated code makes is in no set (compiler §7.6). One per line
const _Evaluating = Union{typeof(Core.eval),typeof(Base.eval),typeof(Base.include),typeof(Base.include_string),Core.EvalInto,Base.IncludeInto}
function _evaluating_sites(codes::Vector{Any})
    out = RuntimeSite[]
    for ci in codes
        ci isa Core.CodeInstance || continue
        caller = CC.get_ci_mi(ci)
        r = owner(_module_of(caller)) in (:Julia, @__MODULE__) ? nothing : CC.call_record(ci)
        r === nothing && continue
        for row in r.rows, t in row.targets
            mi = _target_instance(t)
            mi isa Core.MethodInstance && mi.def isa Method && Base.unwrap_unionall(mi.def.sig).parameters[1] <: _Evaluating || continue
            file, line = _row_place(r, row)
            push!(out, RuntimeSite(:evaluates, caller, file, line, _callform(mi.specTypes), String[]))
        end
    end
    return unique!(s -> (s.file, s.line), sort!(out; by = s -> (string(s.file), s.line)))
end
function _show_evaluates(io::IO, r::FullyTypedReport)
    for s in r.evaluates
        print(io, "\n  assumed: the code evaluated at ", _short_path(s.file), ":", s.line, " makes no member that the program does not name (a build does not see it)")
    end
end
# the instance that a target of a record's row names
_target_instance(@nospecialize(t)) =
    t isa Core.CodeInstance ? CC.get_ci_mi(t) : t isa Core.MethodMatch ? CC.specialize_method(t; preexisting = true) :
    t isa CC.CallRecord || t isa CC.FrameBits ? t.mi : t
# the line of the call through which a caller's code reaches an instance: its record's row whose targets name it, else
# (a call inference folded to a constant reaches nothing) the caller's method's line
function _edge_place(ci::Core.CodeInstance, caller::Core.MethodInstance, callee::Core.MethodInstance)
    r = CC.call_record(ci)
    if r !== nothing
        for row in r.rows
            for t in row.targets
                _target_instance(t) === callee && return _row_place(r, row)
            end
        end
    end
    m = caller.def
    return m isa Method ? (m.file, Int(m.line)) : (Symbol("?"), 0)
end

# A "no method" (rule 15) as the report's sites: one at the statement's frame where that frame answers for it or no
# owned frame above it does (named as the call at the types it knows, where it is), and one at each owned frame above
# it whose call can only raise because of it (named as that call, at that line). Each goes to the list of its severity
function _nomethod_sites!(lists, seen, e, parents, program::Module = Core)
    V = CC.TrimVerifier
    site = e.site
    # an instance the program made at a type that is no declared type: refused at the program's line (rule 18)
    if program !== Core && e.owner_severity > V.NOMETHOD_COUNTED
        r18 = _rule18_site(site.codeinst, site.stmtidx, parents, program)
        if r18 !== nothing
            (f18, l18, c18, why) = r18
            key = (f18, l18, c18)
            key in seen && return lists
            push!(seen, key)
            failing = _callform(Tuple{e.types...})
            push!(lists[1], NoMethodSite(CC.get_ci_mi(site.codeinst), f18, l18, c18,
                  String[why, string(site.desc, ": ", failing, " has no method")], program, nothing, Module[]))
            return lists
        end
    end
    code = CC.get_ci_mi(site.codeinst)
    frames = V.verify_create_stackframes(site.codeinst, site.stmtidx, parents)
    failing = _callform(Tuple{e.types...})
    at = isempty(frames) ? "" : " at $(frames[1].file):$(frames[1].line)"
    stake = Module[m for m in e.recipients if m isa Module]
    reached = String[]
    for f in frames[2:end]
        push!(reached, "reached from $(f.func) at $(f.file):$(f.line)")
        length(reached) > 5 && break
    end
    owner = e.owner isa Method ? e.owner.module : nothing
    if e.owner_severity > V.NOMETHOD_COUNTED || isempty(e.lifted)
        file, line = isempty(frames) ? (Symbol("?"), 0) : (Symbol(frames[1].file), Int(frames[1].line))
        if !((file, line, failing) in seen)
            push!(seen, (file, line, failing))
            push!(lists[3 - e.owner_severity], NoMethodSite(code, file, line, failing,
                  String[string(site.desc, " (", e.why, ")"); reached], owner, e.owner, stake))
        end
    end
    for x in e.lifted
        (m, file, line, callee, sev) = x
        call = callee isa Core.MethodInstance ? _callform(callee.specTypes) :
               callee isa Method ? string(callee.name, "(…)") : string(callee)
        key = (Symbol(file), Int(line), call)
        key in seen && continue
        push!(seen, key)
        cause = String["the call can only raise `MethodError`: below it, $failing has no method$at";
                       string(site.desc); reached]
        push!(lists[3 - sev], NoMethodSite(code, Symbol(file), Int(line), call, cause, m.module, m, stake))
    end
    return lists
end

# --- the record's query: a session's sites and their root causes (compiler §3.4, §2.7; traits §14) ----------------

# How many records the query reads at most (the report's `complete`, `unread`)
const _QUERY_BOUND = 400

"""
The session's reading of a frame (traits §14, fully typed in a session; compiler §3.4): the record of the frame's code
compiled by facts, else one made on demand and used only where the code it describes has the same result and effects;
`nothing` where there is none (a constant's frame inferred without a record, `FrameBits`, has its code's bits only).
Memoized per query by instance.
"""
struct _SessionRecords
    world::UInt
    recs::IdDict{Any,Any}
    ondemand::Dict{Symbol,Int}
end
_SessionRecords(world::UInt) = _SessionRecords(world, IdDict{Any,Any}(), Dict{Symbol,Int}())
function (q::_SessionRecords)(@nospecialize(t))
    t isa CC.CallRecord && return t
    t isa CC.FrameBits && return nothing
    t isa Core.MethodMatch && (t = CC.specialize_method(t; preexisting = true))
    mi = t isa Core.CodeInstance ? CC.get_ci_mi(t) : t
    mi isa Core.MethodInstance || return nothing
    return get!(q.recs, mi) do
        ci = CC.record_code_of(mi, nothing, true)
        if ci !== nothing
            r = CC.call_record(ci)
            (r !== nothing && (r::CC.CallRecord).facts) && return r
        end
        rec, how = _in_compiler(CC.call_record_on_demand, q.world, mi, q.world, true)
        q.ondemand[how] = get(q.ondemand, how, 0) + 1
        how === :differs ? nothing : rec
    end
end

"""
    _record_sites(sig, world; bound) -> (; sites, at, result, result_cause, complete, unread, read)

The calls a session leaves to run time from `sig` (traits §14), each with its root cause, read from the record of each
inferred call (compiler §3.4): from the entry's record, down the settled calls whose `below` says a fault lies in the
code they reach, to each call left to run time on a path that returns; its root cause is each argument's reaching
definition in the code as written, followed through a call's result into the callee's record. `at` maps a site's place
in the code as written, `(instance, statement)`, to its index. The entry's result, and its root cause where it is
abstract. At most `bound` records are read.
"""
function _record_sites(@nospecialize(sig), world::UInt; bound::Int = _QUERY_BOUND, q::_SessionRecords = _SessionRecords(world))
    sites = RuntimeSite[]
    at = Dict{Any,Int}()
    result, result_cause = Any, String[]
    complete, unread, nread = true, 0, 0
    ms = Base._methods_by_ftype(sig, 1, world)
    (ms isa Vector && length(ms) == 1) || return (; sites, at, result, result_cause, complete, unread, read = nread)
    mi0 = CC.specialize_method(ms[1]::Core.MethodMatch)
    result = try _in_compiler(CC.typeinf_type, world, CC.NativeInterpreter(world; facts = true), mi0) catch; nothing end
    result === nothing && (result = Any)
    r0 = q(mi0)
    r0 === nothing && return (; sites, at, result, result_cause, complete, unread, read = nread)
    ft_abstract(result) && (result_cause = _result_cause(r0, q, 0))
    work = Any[r0]
    seen = IdSet{Any}()
    from = IdDict{Any,Any}()                    # a record, with the one that first led to it
    while !isempty(work)
        r = popfirst!(work)
        r in seen && continue
        if nread >= bound
            complete = false
            unread += 1 + count(x -> !(x in seen) && x !== r, unique(work))
            break
        end
        push!(seen, r)
        nread += 1
        m = r.mi.def
        (m isa Method && Base.moduleroot(m.module) === (@__MODULE__)) && continue     # the library's own machinery
        for row in r.rows
            (row.flags & CC.CRF_NESTED) == 0 || continue
            ((row.flags & CC.CRF_RETURNS) != 0 && (row.flags & CC.CRF_RAISES) == 0) || continue
            if row.kind === CC.CR_RTSITE || row.kind === CC.CR_DYNAMIC
                key = (r.mi, Int(row.pc))
                haskey(at, key) && continue
                push!(sites, _row_site(r, row, q))
                at[key] = length(sites)
            elseif CC.cr_settled(row.kind) && row.below != 0
                for t in row.targets
                    tr = q(t)
                    (tr === nothing || tr in seen) && continue
                    # (a recursion whose types grow has a next record without end, each at larger types)
                    _chain_grows(tr.mi, r, from) && (complete = false; unread += 1; continue)
                    get!(from, tr, r)
                    push!(work, tr)
                end
            end
        end
    end
    return (; sites, at, result, result_cause, complete, unread, read = nread)
end

# whether the instance is one more step of a recursion whose types grow, on the way of records that led to `r`
function _chain_grows(mi::Core.MethodInstance, @nospecialize(r), from::IdDict{Any,Any})
    n, itself = 0, r.mi.def === mi.def
    while r !== nothing
        r.mi.def === mi.def && r.mi !== mi && _grown(mi, r.mi, !itself && (n += 1) <= CC.MAX_FRAMES_PASSED_OVER) && return true
        r = get(from, r, nothing)
    end
    return false
end

# the file and line of a row: a generated function's kept with the row; else read from the method's code as written
const _WRITTEN_SRC = IdDict{Any,Any}()
function _row_place(r, row)
    m = r.mi.def
    m isa Method || return (Symbol("?"), 0)
    row.line != 0 && return (m.file, Int(row.line))
    src = get!(_WRITTEN_SRC, m) do
        try Base.uncompressed_ast(m) catch; nothing end
    end
    src === nothing && return (m.file, Int(m.line))
    nodes = try Base.IRShow.buildLineInfoNode((src::Core.CodeInfo).debuginfo, nothing, Int(row.pc)) catch; Any[] end
    isempty(nodes) && return (m.file, Int(m.line))
    n = last(nodes)
    return (Symbol(n.file), Int(n.line))
end

# a call left to run time as a site of the report: its kind, its place, the call at the types inference knew, its root cause
function _row_site(r, row, q)
    file, line = _row_place(r, row)
    f = row.callee
    kind = f === nothing ? :callee : f === Core._apply_iterate ? :splat :
           (f === Core._call_latest || f === Core.invoke_in_world) ? :latest : :dispatch
    return RuntimeSite(kind, r.mi, file, line, () -> _row_texts(r, row, q, kind))
end
function _row_texts(r, row, q, kind::Symbol)
    f = row.callee
    args = row.argtypes === nothing ? Any[Any] : Any[CC.widenconst(a) for a in row.argtypes::Vector{Any}]
    fname = f === nothing ? "(::" * _tstr(args[1]) * ")" : sprint(show, f)
    call = fname * "(" * join(("::" * _tstr(t) for t in args[2:end]), ", ") * ")"
    o = row.origin
    cause = String[]
    if kind === :callee
        push!(cause, "the function called is a value of type " * _tstr(args[1]) * ", not known when compiled")
        o === nothing || append!(cause, _origin_text(r, o[1], args[1], q, 0))
    elseif kind === :splat
        push!(cause, "a splat of a collection whose length is not known when compiled")
    elseif kind === :latest
        push!(cause, "a call in the latest world, which is not known when compiled")
    else
        for k in 2:length(args)
            ft_abstract(args[k]) || continue
            push!(cause, "argument $(k - 1) is " * _tstr(args[k]))
            (o !== nothing && k <= length(o)) && append!(cause, _origin_text(r, o[k], args[k], q, 0))
            break
        end
    end
    isempty(cause) && push!(cause, "its argument types are not known when compiled")
    return (call, cause)
end

# the type of a frame's argument `n` at its instance
function _argument_type(mi::Core.MethodInstance, n::Int)
    st = Base.unwrap_unionall(mi.specTypes)
    st isa DataType || return Any
    ps = st.parameters
    isempty(ps) && return Any
    n <= length(ps) || (n = length(ps))
    p = ps[n]
    p isa Core.TypeofVararg && (p = Base.unwrapva(p))
    return p
end

# the instance a frame's statement `pc` calls, where it reaches one: every target names it (a call read at both its
# instance and its constant's frame, compiler §3.4, reaches one instance)
function _row_target_at(r, pc::Int)
    for row in r.rows
        (row.pc == pc && (row.flags & CC.CRF_NESTED) == 0) || continue
        mi = nothing
        for t in row.targets
            t isa Core.MethodMatch && (t = CC.specialize_method(t; preexisting = true))
            m = t isa Core.CodeInstance ? CC.get_ci_mi(t) : (t isa CC.CallRecord || t isa CC.FrameBits) ? t.mi :
                t isa Core.MethodInstance ? t : nothing
            (m === nothing || (mi !== nothing && m !== mi)) && return nothing
            mi = m
        end
        return mi
    end
    return nothing
end

"""
Where a value of a frame comes from, in the code's own terms (traits §14): its reaching definition in the code as
written (the record's origin, compiler §3.4), through a call's result into the callee's record.
"""
function _origin_text(r, @nospecialize(o), @nospecialize(T), q, depth::Int)
    out = String[]
    (depth > 6 || !(o isa Tuple) || isempty(o)) && return out
    h = o[1]
    if h === :argument
        m = r.mi.def
        names = m isa Method ? Base.method_argnames(m) : Symbol[]
        n = o[2]::Int
        nm = n <= length(names) ? names[n] : Symbol("#", n)
        push!(out, "the argument `$nm` is " * _tstr(_argument_type(r.mi, n)))
    elseif h === :global
        g = o[2]::GlobalRef
        push!(out, isconst(g.mod, g.name) ? "the global `$(g.mod).$(g.name)`" :
                   "the global `$(g.mod).$(g.name)`, which is not constant")
    elseif h === :phi
        ts = length(o) >= 3 ? o[3]::Vector{Any} : Any[T]
        push!(out, "a variable whose type differs between paths: " * join(map(_tstr, ts), ", "))
    elseif h === :field
        O, name = o[3], o[4]
        push!(out, name isa Symbol ? _field_cause(O, name, T) :
                   "a field of " * _tstr(O) * ", read by a name not known when compiled")
    elseif h === :element
        A = o[3]
        push!(out, "an element of " * _tstr(A) * ", whose element type is " * _tstr(eltype(A)))
    elseif h === :row
        how = o[3]
        f = length(o) >= 4 ? o[4] : nothing
        fs = f === nothing ? "?" : string(f)
        if how === :operation
            push!(out, "the result of `$(fs)`, an operation declared to return " * _tstr(T))
        elseif how === :dispatched
            push!(out, "the result of a call dispatched when it runs: `$(fs)(…)` is " * _tstr(T))
        else
            callee = _row_target_at(r, o[2]::Int)
            push!(out, "`$(fs)` returns " * _tstr(T) * (callee === nothing ? "" : " at " * _callform(callee.specTypes)))   # a call, never the tuple type (traits §11.3)
            if callee !== nothing && depth < 3
                cr = q(callee)
                cr === nothing || append!(out, _result_cause(cr, q, depth + 1))
            end
        end
    elseif h === :new
        push!(out, "a new " * _tstr(T))
    else
        push!(out, "a value of type " * _tstr(T))
    end
    return out
end

# the root cause of a frame's abstract result: the first value it returns of an abstract type (the record's `result`)
function _result_cause(r, q, depth::Int)
    res = r.result
    res === nothing && return String[]
    for x in res::Vector{Any}
        (_, T, o) = x
        ft_abstract(T) || continue
        return _origin_text(r, o, T, q, depth)
    end
    return String[]
end

# the frames of a statement of optimized code, from the outermost: `(instance, its statement in its code as written)`
function _written_frames(di, pc::Int)
    out = Tuple{Any,Int}[]
    depth = 0
    while di !== nothing && depth < 64
        depth += 1
        loc = CC.getdebugidx(di, pc)
        d = di.def
        mi = d isa Core.MethodInstance ? d : d isa Core.CodeInstance ? CC.get_ci_mi(d) : nothing
        push!(out, (mi, Int(loc[1])))
        loc[2] == 0 && break
        di = di.edges[Int(loc[2])]
        pc = Int(loc[3])
    end
    return out
end

# `verify_main`'s targets (traits §16): every signature the code reaches on normal paths, inferred by facts, and the
# targets beyond the calls it resolves (the members of an operation's call on a value known by its trait, a wrapper's,
# a `Callable`'s). Its sites and pirates are the build's check's (`_build_sites`), its root causes the record's.
# (A second reading of the code, kept for `verify_main` alone: open issue 291.)
function _verify_walk(@nospecialize(sig), world::UInt; bound::Int = _VERIFY_BOUND)
    interp = CC.NativeInterpreter(world; facts = true)
    seen = Any[]
    queue = Any[sig]
    extra = Any[]
    complete = true
    while !isempty(queue)
        T = popfirst!(queue)
        T in seen && continue
        if length(seen) >= bound
            complete = false
            break
        end
        push!(seen, T)
        got = _ircode(T, interp, world)
        got === nothing && continue
        ir, _, mi = got
        _module_of(mi) === (@__MODULE__) && continue        # the library's own machinery
        _scan_targets!(queue, extra, ir)
    end
    return (; seen, extra, complete)
end

function _ircode(@nospecialize(T), interp, world)
    res = try
        Base.code_ircode_by_type(T; world, interp, optimize_until = "CC: COMPACT_1")
    catch
        return nothing
    end
    length(res) == 1 || return nothing
    ir, rt = res[1]
    ms = Base._methods_by_ftype(T, 1, world)
    (ms isa Vector && length(ms) == 1) || return nothing
    mi = CC.specialize_method(ms[1]::Core.MethodMatch)
    return ir, rt, mi
end

_module_of(mi::Core.MethodInstance) = mi.def isa Method ? (mi.def::Method).module : mi.def

"Whether a type fails fully typed mode as a value's type: as the compiler's rule (compiler §2.7)."
# whether a result's type is abstract in the report's sense: neither concrete, a union of at most four
# concrete types, a type's type, nor a trait or an intersection of traits. The report names its cause.
function ft_abstract(@nospecialize(rt))
    rt = CC.widenconst(rt)
    (rt === Union{} || isconcretetype(rt) || CC.isType(rt)) && return false
    if rt isa Union
        ts = Base.uniontypes(rt)
        length(ts) <= 4 && all(t -> isconcretetype(t) || CC.isType(t), ts) && return false
    end
    ccall(:jl_is_trait_arg_type, Cint, (Any,), rt) != 0 && return false
    return true
end

# the blocks on a normal path: those from which a return with a value is reachable
function _normal_blocks(ir)
    cfg = ir.cfg
    n = length(cfg.blocks)::Int    # `ir` is untyped: a range of an untyped length reaches Base's promotion (E-307)
    ok = falses(n)
    work = Int[]
    for b in 1:n
        last = ir.stmts[cfg.blocks[b].stmts[end]][:stmt]
        if last isa Core.ReturnNode && isdefined(last, :val)
            ok[b] = true
            push!(work, b)
        end
    end
    while !isempty(work)
        b = pop!(work)
        for p in cfg.blocks[b].preds
            (p >= 1 && !ok[p]) || continue
            ok[p] = true
            push!(work, p)
        end
    end
    return ok
end

function _scan_targets!(queue, extra, ir)
    normal = _normal_blocks(ir)
    for i in 1:(length(ir.stmts)::Int)
        normal[CC.block_for_inst(ir.cfg, i)] || continue
        inst = ir.stmts[i]
        stmt = inst[:stmt]
        info = inst[:info]
        Meta.isexpr(stmt, :call) || continue
        ft = CC.widenconst(CC.argextype(stmt.args[1], ir))
        f = CC.singleton_type(CC.argextype(stmt.args[1], ir))
        kind = _site_kind(info, f, ft)
        if kind !== :none && _wrapper_targets!(extra, queue, ir, stmt, f)
            # the wrapper of a value known only by its trait: its targets at the declared members
        elseif kind === :resolved
            for T in _callee_sigs(info)
                push!(queue, T)
            end
            _callable_targets!(extra, queue, info, ir, stmt)
        elseif kind === :none
            _operation_targets!(extra, queue, info, ir, stmt, f)
        end
    end
end

# the trait a value is known by where `a` is the wrapper of it, `compiled_for(x)` or `Compiled(x)` of a value known
# only by its trait (traits §7.6, §16)
function _wrapped_trait(ir, @nospecialize(a))
    a isa Core.SSAValue || return nothing
    stmt = ir.stmts[a.id][:stmt]
    (Meta.isexpr(stmt, :call) && length(stmt.args) == 2) || return nothing
    _is_wrapping(CC.singleton_type(CC.argextype(stmt.args[1], ir))) || return nothing
    X = CC.widenconst(CC.argextype(stmt.args[2], ir))
    return _is_trait_arg(X) ? X : nothing
end
_is_wrapping(@nospecialize(f)) = f === compiled_for || f === Compiled

# the declared members of a trait that a wrapper of a value known by it can hold: concrete, and neither a box nor a
# wrapper (the wrapper of either holds its object)
_wrappable_members(@nospecialize(X)) =
    Any[M for M in members_of(X) if M isa DataType && isconcretetype(M) && !(M <: Dynamic) && !(M <: Compiled)]

# The wrapper of a value known only by its trait (traits §16): the wrapping itself, at each declared member, and a
# call given such a wrapper, its callee at each declared member's wrapper. True where the statement is either, with
# its targets listed.
function _wrapper_targets!(extra, queue, ir, stmt, @nospecialize(f))
    args = (stmt::Expr).args
    if _is_wrapping(f) && length(args) == 2
        X = CC.widenconst(CC.argextype(args[2], ir))
        _is_trait_arg(X) || return false
        ms = _wrappable_members(X)
        isempty(ms) && return false
        for M in ms
            T = Tuple{Core.Typeof(f), M}
            T in extra || (push!(extra, T); push!(queue, T))
        end
        return true
    end
    f === nothing && return false
    choices = Vector{Any}[]
    wrapped = false
    for a in args[2:end]
        X = _wrapped_trait(ir, a)
        if X === nothing
            t = CC.widenconst(CC.argextype(a, ir))
            ft_abstract(t) && return false
            push!(choices, Any[t])
        else
            ms = _wrappable_members(X)
            isempty(ms) && return false
            push!(choices, Any[Compiled{M} for M in ms])
            wrapped = true
        end
    end
    wrapped || return false
    for ts in Iterators.product(choices...)
        T = Tuple{Core.Typeof(f), ts...}
        T in extra || (push!(extra, T); push!(queue, T))
    end
    return true
end

# a function passed at a `Callable{A, S}` argument: one target at its signature (traits §16)
function _callable_targets!(extra, queue, @nospecialize(info), ir, stmt)
    info isa CC.ConstCallInfo && (info = info.call)
    (info isa CC.MethodMatchInfo || info isa CC.UnionSplitInfo) || return
    argtypes = Any[CC.widenconst(CC.argextype(a, ir)) for a in stmt.args]
    for k in 1:CC.nsplit(info), mm in CC.getsplit(info, k).matches
        sig = Base.unwrap_unionall((mm::Core.MethodMatch).method.sig)
        sig isa DataType || continue
        for (i, d) in enumerate(sig.parameters)
            (i <= length(argtypes) && d isa Type && !(d isa TypeVar)) || continue
            dd = Base.unwrap_unionall(d)
            (dd isa DataType && dd.name === Base.unwrap_unionall(Core.Callable).name) || continue
            F = argtypes[i]
            (isconcretetype(F) && !(F <: Dynamic)) || continue
            A = dd.parameters[1]
            (A isa Type && A <: Tuple && !Base.has_free_typevars(A)) || continue
            T = Tuple{F, A.parameters...}
            T in extra || (push!(extra, T); push!(queue, T))
        end
    end
end

# an operation on a value known only by its trait: a target at each declared member (traits §16)
function _operation_targets!(extra, queue, @nospecialize(info), ir, stmt, @nospecialize(f))
    (info isa CC.DeclaredResultInfo || info isa CC.SplitCallInfo) || return
    f === nothing && return
    argtypes = Any[CC.widenconst(CC.argextype(a, ir)) for a in (stmt::Expr).args[2:end]]
    k = findfirst(_is_trait_arg, argtypes)
    k === nothing && return
    X = argtypes[k]
    for M in members_of(X)
        M isa DataType && isconcretetype(M) || continue
        ts = copy(argtypes)
        ts[k] = M
        T = Tuple{Core.Typeof(f), ts...}
        T in extra || (push!(extra, T); push!(queue, T))
    end
end

# what a call statement is: :none (a builtin or a declared operation), :resolved (inferred, with its
# callees), or the kind of run-time site
function _site_kind(@nospecialize(info), @nospecialize(f), @nospecialize(ft))
    (info isa CC.DeclaredResultInfo || info isa CC.SplitCallInfo) && return :none
    if f isa Core.Builtin
        if f === Core._apply_iterate
            return info isa CC.NoCallInfo ? :splat : :resolved
        elseif f === Core._call_latest || f === Core.invoke_in_world
            return :latest
        elseif f === Core.invoke
            return info isa CC.InvokeCallInfo ? :resolved : :dispatch
        end
        return :none
    end
    f === nothing && !(ft <: Core.Builtin) && return :callee
    info isa CC.NoCallInfo && return :dispatch
    return :resolved
end

# the signatures a resolved call's callees are inferred at
function _callee_sigs(@nospecialize(info))
    out = Any[]
    if info isa CC.ApplyCallInfo
        info = info.call
    end
    if info isa CC.InvokeCallInfo
        push!(out, CC.specialize_method(info.match).specTypes)
        return out
    end
    (info isa CC.MethodMatchInfo || info isa CC.UnionSplitInfo || info isa CC.ConstCallInfo) || return out
    for k in 1:CC.nsplit(info)
        r = CC.getsplit(info, k)
        for m in r.matches
            push!(out, CC.specialize_method(m::Core.MethodMatch).specTypes)
        end
    end
    return out
end

# a type as its own module names it (`Holder`, not `Main.M.Holder`)
_tstr(@nospecialize(T)) = sprint(show, T; context = :module => _home(T))
function _home(@nospecialize(T))
    S = Base.unwrap_unionall(T)
    S isa DataType || return Main
    m = Base.moduleroot(S.name.module)
    return m === Core || m === Base ? Main : S.name.module
end

function _field_cause(@nospecialize(O), name::Symbol, @nospecialize(T))
    if _is_trait_arg(O)
        return "field `$name` of `$(_tstr(O))` is declared " * _tstr(T)
    elseif O isa DataType && isconcretetype(O) && hasfield(O, name)
        return "field `$name` of `$(_tstr(O))` is declared " * _tstr(fieldtype(O, name))
    end
    return "field `$name` of a value of type " * _tstr(O)
end

const _KIND_HINT = Dict(
    :dispatch => "give the values concrete types (a typed field or container, a function barrier), or type them by a trait that declares the result",
    :callee   => "pass the function as a `Callable{A, S}`, or store it with a concrete type",
    :splat    => "pass a tuple, or the elements",
    :latest   => "a call in the latest world (`invokelatest`) is never fully typed",
    :build    => "a closed build cannot compile this call",
    :nomethod => "no method takes the call here: define the method, give the values the types it takes, or bound them by a trait whose contract has it",
    :instance => "pass the package's function values of a declared type (rule 6): a concrete type, a trait, or a union of a few",
)

# Rule 18 (the design of fully typed packages; traits §14.3): a program that puts a type that is no declared type (rule 6)
# for a variable of a fully typed package's method answers for the calls at it, named at the program's line. Given a
# refusal's statement, walks up its callers to the first frame of the program's own code; where the frame just below it
# is a method of a module in a fully typed mode, outside the program, whose instance binds a variable or an untyped
# argument to such a type, returns the program's frame's file and line, the call and the cause; else nothing.
function _rule18_site(ci, idx::Int, parents, program::Module)
    V = CC.TrimVerifier
    below = nothing
    walked = IdSet{Any}()
    while !(ci in walked)
        push!(walked, ci)
        m = CC.get_ci_mi(ci).def
        if m isa Method && _within_module(m.module, program)
            below === nothing && return nothing            # the statement is the program's own
            bmi = CC.get_ci_mi(below)
            bm = bmi.def
            (bm isa Method && !_within_module(bm.module, program) && CC.method_fully_typed(bm) != 0) || return nothing
            what = _undeclared_binding(bmi)
            what === nothing && return nothing
            fs = V.verify_create_stackframes(ci, idx, _NO_PARENTS)
            isempty(fs) && return nothing
            f = fs[1]
            return (Symbol(f.file), Int(f.line), _callform(bmi.specTypes),
                    string("the program puts ", what, " of ", _written_method(bm), " (", bm.module, "), no declared type ",
                           "(rule 6): the program answers for the calls at it (rule 18)"))
        end
        up = get(parents, ci, nothing)
        up === nothing && return nothing
        below = ci
        ci, idx = up
    end
    return nothing
end
# the first variable or untyped argument an instance binds to a type that is no declared type: "`Any` for `T`"
function _undeclared_binding(mi::Core.MethodInstance)
    m = mi.def::Method
    sig = m.sig
    vars = TypeVar[]
    while sig isa UnionAll
        push!(vars, sig.var); sig = sig.body
    end
    for (k, v) in enumerate(vars)
        k <= length(mi.sparam_vals) || break
        x = mi.sparam_vals[k]
        x isa Type || continue
        is_declared_type(x) || return string("`", x, "` for `", v.name, "`")
    end
    ps = (sig::DataType).parameters
    st = Base.unwrap_unionall(mi.specTypes)
    st isa DataType || return nothing
    for k in 2:min(length(ps), length(st.parameters))
        ps[k] === Any || continue
        x = st.parameters[k]
        (x isa Type && !(x isa Core.TypeofVararg)) || continue
        is_declared_type(x) || return string("`", x, "` for its argument ", k - 1)
    end
    return nothing
end

function Base.show(io::IO, ::MIME"text/plain", r::FullyTypedReport)
    if isfullytyped(r)
        print(io, "fully typed: ", _callform(r.sig), r.package ? " (a package's check)" : "")
    else
        print(io, "not fully typed: ", _callform(r.sig), r.package ? " (a package's check)" : "")
        isempty(r.sites) || print(io, "\n  ", _refused_count(r), ":")
        _show_causes(io, r)
        _show_nomethods(io, r.nomethods, " no method at the types known, and can only raise `MethodError` (refused):")
        _show_raising(io, r)
        _show_counts(io, r)
        _show_evaluates(io, r)
        return nothing
    end
    _show_evaluates(io, r)
    _show_nomethods(io, r.nomethods_reported, " no method at the types known, in code in `@warn_not_fully_typed` (reported):")
    if !isempty(r.nomethods_elsewhere)
        m = length(r.nomethods_elsewhere)
        print(io, "\n  ", m, m == 1 ? " call has" : " calls have", " no method at the types known in code of no mode that is not ",
              "the program's, and raise", m == 1 ? "s" : "", " `MethodError` as in a session (counted; `nomethods_elsewhere` lists them): ")
        print(io, join(("$(o) $(c)" for (o, c) in nomethod_counts(r)), ", "))
    end
    if !isempty(r.asserted)
        m = length(r.asserted)
        print(io, "\n  ", m, m == 1 ? " result of a member by use is" : " results of members by use are", " asserted within an ",
              "operation's declared result, which the build cannot show (where one returns outside it, the binary raises ",
              "`TypeError` and a session returns the value; compiler §7.6):")
        for a in first(r.asserted, 6)
            print(io, "\n  ", a)
        end
        m > 6 && print(io, "\n  … ", m - 6, " more")
    end
    if !isempty(r.session_sites)
        n = length(r.session_sites)
        print(io, "\n  ", n, n == 1 ? " call a build resolves is" : " calls a build resolves are",
              " dispatched when it runs in a session (not fully typed in a session):")
        for s in first(r.session_sites, 6)
            print(io, "\n  ", s.file, ":", s.line, "  ", s.call)
        end
        n > 6 && print(io, "\n  … ", n - 6, " more")
    end
    if !isempty(r.pirates)
        print(io, "\n  settled at a pirate's method (a later change by the pirate ends the code; strict mode refuses ",
              "a pirate defined after the code):")
        for s in first(r.pirates, 6)
            print(io, "\n  ", s.file, ":", s.line, "  ", s.call, "\n      ", s.cause[1])
        end
        length(r.pirates) > 6 && print(io, "\n  … ", length(r.pirates) - 6, " more")
    end
    if !isempty(r.result_cause)
        print(io, "\n  the result is ", _tstr(r.result), ": ", join(r.result_cause, " ← "))
    end
    r.complete || print(io, "\n  (the record's query stops after $(_QUERY_BOUND) records, and at a recursion whose types grow: $(r.unread) more not read: the verdict is the build's check, whole; the sites and causes above may be cut)")
end
# The refused calls by their causes (traits §14): each value that is not known, once, with the calls refused because of it
function _show_causes(io::IO, r::FullyTypedReport)
    m = length(r.causes)
    for c in first(r.causes, _CAUSES_SHOWN)
        c = c::RefusalCause
        print(io, "\n\n  ", _short_path(c.file), ":", c.line, "  `", c.what, "` ", c.why)
        for f in c.repair
            print(io, "\n      → ", f)
        end
        k = length(c.calls)
        s = r.sites[c.calls[1]]
        c.kind === :other && k == 1 && continue
        print(io, "\n      ", k, k == 1 ? " call is" : " calls are", " refused because of it", k == 1 ? ": " : ", as ", "`", _short_call(s.call), "`")
    end
    m > _CAUSES_SHOWN && print(io, "\n\n  … ", m - _CAUSES_SHOWN, " more causes (`report.causes`)")
    return nothing
end
const _CAUSES_SHOWN = 8
function _refused_count(r::FullyTypedReport)
    n, m = length(r.sites), length(r.causes)
    return string("a build refuses ", n, n == 1 ? " call" : " calls", " it cannot resolve", n == 1 ? "" : string(", for ", m, m == 1 ? " cause" : " causes"))
end
# the report's own call, as a user writes it
function _report_call(r::FullyTypedReport)
    ps = (Base.unwrap_unionall(r.sig)::DataType).parameters
    f = ps[1]
    name = f isa DataType && isdefined(f, :instance) ? string(f.instance) : "f"
    return string("fully_typed(", name, ", (", join((_type_text(p) for p in ps[2:end]), ", "), length(ps) == 2 ? ",))" : "))")
end
_short_path(f::Symbol) = (s = String(f); isabspath(s) && startswith(s, homedir()) ? string("~", s[ncodeunits(homedir())+1:end]) : s)
_short_call(s::String) = (t = replace(s, r"\s+" => " "); length(t) > 100 ? string(first(t, 97), "…") : t)
# what else a refused report holds, a line each
function _show_counts(io::IO, r::FullyTypedReport)
    parts = String[]
    isempty(r.nomethods_reported) || push!(parts, "$(length(r.nomethods_reported)) without a method in code in `@warn_not_fully_typed` (`nomethods_reported`)")
    isempty(r.nomethods_elsewhere) || push!(parts, "$(length(r.nomethods_elsewhere)) without a method in other code (`nomethods_elsewhere`)")
    isempty(r.asserted) || push!(parts, "$(length(r.asserted)) results asserted (`asserted`)")
    isempty(r.session_sites) || push!(parts, "$(length(r.session_sites)) dispatched in a session only (`session_sites`)")
    isempty(r.pirates) || push!(parts, "$(length(r.pirates)) at a pirate's method (`pirates`)")
    if isempty(r.sites) && isempty(r.nomethods)
        isempty(parts) || print(io, "\n\n  not refused: ", join(parts, ", "))
        return nothing
    end
    print(io, "\n\n  each refused call: `", _report_call(r), ".sites`")
    isempty(parts) || print(io, "; not refused: ", join(parts, ", "))
    return nothing
end
# a refused call on one line, as the full list prints it
Base.show(io::IO, s::RuntimeSite) = print(io, s.file, ":", s.line, "  ", replace(s.call, r"\s+" => " "), isempty(s.cause) ? "" : string("  ← ", join(s.cause, " ← ")))
Base.show(io::IO, s::NoMethodSite) = print(io, s.file, ":", s.line, "  ", replace(s.call, r"\s+" => " "), isempty(s.cause) ? "" : string("  ← ", join(s.cause, " ← ")))
function _show_nomethods(io::IO, xs::Vector{NoMethodSite}, what::String)
    m = length(xs)
    m > 0 || return
    print(io, "\n  ", m, m == 1 ? " call has" : " calls have", what)
    for s in first(xs, 12)
        print(io, "\n  ", s.file, ":", s.line, "  ", s.call)
        for (k, c) in enumerate(s.cause)
            print(io, "\n      ", k == 1 ? "" : "← ", c)
        end
        isempty(s.stakeholders) || print(io, "\n      (the owners of the call's function and argument types: ",
                                          join(string.(s.stakeholders), ", "), ")")
        print(io, "\n      (", _KIND_HINT[:nomethod], ")")
    end
    m > 12 && print(io, "\n  … ", m - 12, " more")
end
Base.show(io::IO, r::FullyTypedReport) =
    print(io, isfullytyped(r) ? "FullyTypedReport(fully typed" : "FullyTypedReport($(length(r.sites)) run-time sites, $(length(r.nomethods)) no method refused",
          isempty(r.raising) ? "" : ", $(length(r.raising)) can only raise",
          isempty(r.nomethods_reported) ? "" : ", $(length(r.nomethods_reported)) reported",
          isempty(r.nomethods_elsewhere) ? "" : ", $(length(r.nomethods_elsewhere)) counted elsewhere", ")")

"""
    NotFullyTypedError

Raised under `@enforce_fully_typed` by code that has a call it cannot resolve when compiled, in it or
in what it calls (traits §14).
"""
struct NotFullyTypedError <: Exception
    sig::Any
    report::Union{Nothing,FullyTypedReport}
end
function Base.showerror(io::IO, e::NotFullyTypedError)
    print(io, "NotFullyTypedError: ")
    e.report === nothing ? print(io, "not fully typed: ", _callform(e.sig)) : show(io, MIME"text/plain"(), e.report)
end

"""
    AbstractTypeError

Raised by a method under `@enforce_concrete_only result` at a signature whose result is not concrete
(traits §14).
"""
struct AbstractTypeError <: Exception
    sig::Any
    result::Any
    report::Union{Nothing,FullyTypedReport}
end
function Base.showerror(io::IO, e::AbstractTypeError)
    print(io, "AbstractTypeError: ", e.sig, " returns a value of the abstract type ", _tstr(e.result))
    if e.report !== nothing && !isempty(e.report.result_cause)
        print(io, "\n  ", join(e.report.result_cause, "\n  ← "))
    end
end

function _ft_error(mi::Core.MethodInstance)
    r = try
        fully_typed_by_type(mi.specTypes)
    catch
        nothing
    end
    # (a "no method" reported in `@warn_not_fully_typed` code warns, in either mode: rule 15)
    return r !== nothing && _resolved(r) && isempty(r.nomethods_reported) ? nothing : NotFullyTypedError(mi.specTypes, r)
end

# **An entry its package's check passed, at declared types, does not stop a program:** what the compiler still leaves to run
# time there is no fault of the call's. It warns once, names whose fault it is, and the call runs; a build refuses it. (The
# raise stays for a method's own mode, at a type that is no declared type, which the program answers for, traits §14, and
# wherever the bounds check is not in use: only its verdict is a claim about each instance.) The warning's text, or nothing.
const _FT_PASSED = IdDict{Core.MethodInstance,Bool}()
function _passed_by_check(mi::Core.MethodInstance, r::Union{Nothing,FullyTypedReport})
    @static if _BOUNDS_COMPILED
        m = mi.def::Method
        (Bounds.use_bounds() && m.facts & 0x0c == 0) || return nothing
        P = _package_root(m.module)
        Bounds.take_kept!()
        (Bounds.discharged(m) && _undeclared_binding(mi) === nothing) || return nothing
        others = Module[]
        _type_owners!(others, mi.specTypes)
        # (a trait's member, too, whose method leaves the call)
        r === nothing || foreach(x -> x.code isa Core.MethodInstance && _type_owners!(others, x.code.specTypes), r.sites)
        filter!(Q -> Q !== P && !(Bounds.is_julias(Q)) && !Bounds.passed(Q), others)
        head = string("`", _callform(mi.specTypes), "` is an entry that the check of ", nameof(P), " passed, at types it is declared for, ",
                      "and the compiler leaves a call in it to run time. The call runs; a build refuses it. ")
        return isempty(others) ? string(head, "This is a fault of the check, not of the call (please report it):") :
            string(head, "The fault is not the call's: ", join(nameof.(others), ", "), ", whose types it runs at, ", length(others) == 1 ? "has" : "have", " no check that passed:")
    end
    return nothing
end
# (the runtime asks at each run of code in this mode: the answer is kept, and said once)
function _warned_instead(mi::Core.MethodInstance, err::NotFullyTypedError)
    haskey(_FT_PASSED, mi) && return _FT_PASSED[mi]
    why = _passed_by_check(mi, err.report)
    _FT_PASSED[mi] = why !== nothing
    why === nothing || @warn string(why, "\n", sprint(showerror, err))
    return why !== nothing
end
# the packages whose types a type names
function _type_owners!(out::Vector{Module}, @nospecialize(t), depth::Int = 0)
    depth > 8 && return out
    t isa Union && return _type_owners!(_type_owners!(out, t.a, depth + 1), t.b, depth + 1)
    t isa UnionAll && return _type_owners!(out, t.body, depth + 1)
    t isa Core.TypeofVararg && return isdefined(t, :T) ? _type_owners!(out, t.T, depth + 1) : out
    t isa DataType || return out
    P = _package_root(t.name.module)
    any(x -> x === P, out) || push!(out, P)
    foreach(q -> _type_owners!(out, q, depth + 1), t.parameters)
    return out
end

# the compiler's check calls this with svec(mi, level, warned, kind, rt) (compiler §2.7)
const _FT_ERRORS = IdDict{Core.MethodInstance,Any}()
function _fully_typed_hook(site::Core.SimpleVector)
    mi = site[1]::Core.MethodInstance
    level = site[2]::Int
    # the compiled code found a call it leaves to run time. The fault is the closed build's refusal
    # (traits §14): where the build's check resolves every call (by the members), there is none. The check is the
    # library's tool over any code: a run-time site, compiled where it first runs (W-167)
    err = get(_FT_ERRORS, mi, false)
    if err === false
        err = _runtime_site(_ft_error, mi)
        _FT_ERRORS[mi] = err
    end
    err === nothing && return nothing
    if level == 2 && (err.report === nothing || !isfullytyped(err.report))
        _runtime_site(_warned_instead, mi, err)::Bool || throw(err)
        return nothing
    end
    _runtime_site(_warn_report, err)
    return nothing
end
_warn_report(err::NotFullyTypedError) = (@warn "@warn_not_fully_typed: " * sprint(showerror, err); nothing)

"""
    @enforce_fully_typed f(…) = …
    @enforce_fully_typed @trait_module

Fully typed mode with errors (traits §14): the method (or every method of the module) is compiled by
facts; where its code at a signature has a call it cannot resolve when compiled, in it or in what it
calls, the code raises `NotFullyTypedError`. The result's type is no fault: a type is a fault where it
is used (`@enforce_concrete_only result` asks for a concrete result). Fully typed code pays nothing.
With the bounds check in use, an entry of a module whose check passed, called at types it is declared
for, warns once and runs: the call the compiler leaves there is no fault of the caller's. A build
refuses it.
"""
macro enforce_fully_typed(ex)
    esc(_fully_typed_mode(__module__, ex, :enforce))
end

"""
    @warn_not_fully_typed f(…) = …
    @warn_not_fully_typed @trait_module

Fully typed mode with warnings (traits §14): as `@enforce_fully_typed`, but the code warns at its
first run at a signature, with `fully_typed`'s report, and runs.
"""
macro warn_not_fully_typed(ex)
    esc(_fully_typed_mode(__module__, ex, :warn))
end

function _fully_typed_mode(mod::Module, ex, level::Symbol)
    if Meta.isexpr(ex, :macrocall) && _macro_name(ex.args[1]) === Symbol("@trait_module")
        return Expr(:macrocall, ex.args..., Expr(:(=), :fully_typed, QuoteNode(level)))
    end
    def = Meta.isexpr(ex, :macrocall) ? macroexpand(mod, ex) : ex
    _is_definition(def) || error("@$(level === :enforce ? "enforce_fully_typed" : "warn_not_fully_typed") " *
                                 "applies to a method's definition or to @trait_module")
    return Base.pushmeta!(def, level === :enforce ? :fully_typed_enforce : :fully_typed_warn)
end

_macro_name(@nospecialize(h)) = h isa Symbol ? h : h isa GlobalRef ? h.name :
    (Meta.isexpr(h, :.) && h.args[end] isa QuoteNode) ? h.args[end].value : h

function _is_definition(@nospecialize(ex))
    Meta.isexpr(ex, :function) && return true
    Meta.isexpr(ex, :(=)) || return false
    lhs = ex.args[1]
    while Meta.isexpr(lhs, :where) || Meta.isexpr(lhs, :(::))
        lhs = lhs.args[1]
    end
    return Meta.isexpr(lhs, :call)
end

# ---------------------------------------------------------------------------------------------
# Concrete parts (traits §14): a membership's or a call's named parts are concrete.

"""
Whether `v` is concrete in the sense of traits §14: a concrete type whose parameters are concrete in
the same sense, or a `Union` of at most four such types; a value that is not a type; a `Dynamic{X}`;
a trait as a parameter's value.
"""
function is_concrete_part(@nospecialize(v))
    v isa Type || return true
    if v isa Union
        ts = Base.uniontypes(v)
        return length(ts) <= 4 && all(is_concrete_part, ts)
    end
    v isa DataType || return false
    _is_trait_arg(v) && return true
    v <: Dynamic && return true
    isconcretetype(v) || return false
    for p in v.parameters
        p isa TypeVar && return false
        Base.isvarargtype(p) && return false
        is_concrete_part(p) || return false
    end
    return true
end

"Whether `T` is concrete (§14), as a constant where the call is compiled."
@generated _concrete_known(::Type{T}) where {T} = is_concrete_part(T)

const _CONCRETE_WARNED = Set{Any}()

@noinline function _concrete_fail(level::Symbol, @nospecialize(f), n::Symbol, @nospecialize(T), what::String)
    tag = level === :enforce ? "@enforce_concrete_only" : "@warn_on_abstract"
    msg = "`$f`: $what is $T, which is not concrete (`$tag $n`)"
    level === :enforce && throw(TraitUseError(msg))
    key = (f, n, T)
    key in _CONCRETE_WARNED && return nothing
    push!(_CONCRETE_WARNED, key)
    _runtime_site(() -> @warn msg * "; the code for it dispatches when it runs where it uses that type")
    return nothing
end

# the method's result at the signature: the type inference gives it, known where the call is compiled
@inline _concrete_result(level::Symbol, @nospecialize(f), ::Type{T}) where {T} =
    _concrete_known(T) ? nothing : _result_fail(level, f, T)
@noinline function _result_fail(level::Symbol, @nospecialize(f), @nospecialize(T))
    level === :enforce && throw(AbstractTypeError(f, T, nothing))
    key = (f, :result, T)
    key in _CONCRETE_WARNED && return nothing
    push!(_CONCRETE_WARNED, key)
    _runtime_site(() -> @warn "`$f` returns a value of the type $T, which is not concrete (`@warn_on_abstract result`)")
    return nothing
end

# a `where` variable a trait fixes, at the call: decided where the call is compiled
@inline _concrete_param(level::Symbol, @nospecialize(f), n::Symbol, ::Type{T}) where {T} =
    _concrete_known(T) ? nothing : _concrete_fail(level, f, n, T, "`$n`")
@inline _concrete_param(level::Symbol, @nospecialize(f), n::Symbol, @nospecialize(v)) = nothing
# a trait argument's Self: its value's type where the instance is compiled for it; a `Dynamic` is not checked
@inline _concrete_self(level::Symbol, @nospecialize(f), n::Symbol, ::Dynamic) = nothing
@inline _concrete_self(level::Symbol, @nospecialize(f), n::Symbol, x::T) where {T} =
    _concrete_known(T) ? nothing : _concrete_fail(level, f, n, T, "the argument `$n`'s type")

"""
    @enforce_concrete_only names… f(…) = …
    @warn_on_abstract names… f(…) = …

Before a method: a call where a named part is not concrete (traits §14) raises `TraitUseError`, or
warns once per method and type. The names are the method's `where` variables and its trait arguments,
each standing for its `Self`. Without names, all of them. Before `@trait_module`: every trait the module declares
after it asks for concrete parts, as a trait's declaration without names does, unless it names its own; methods ask
one by one. `result` names the method's result: a
signature at which inference gives it a type that is not concrete raises `AbstractTypeError`. In a trait's body, the same macros name the
trait's parameters and `Self`, checked at each membership.
"""
macro enforce_concrete_only(args...)
    esc(_concrete_method(__module__, args, :enforce))
end
"
    @warn_on_abstract names… f(…) = …

As `@enforce_concrete_only`, with a warning once per method and type instead of an error (traits §14).
"
macro warn_on_abstract(args...)
    esc(_concrete_method(__module__, args, :warn))
end

# the modules that declared concreteness before `@trait_module` (traits §14): read where each of their traits is
# declared, at its expansion
const _MODULE_CONCRETE = IdDict{Module,Symbol}()
_module_concrete!(mod::Module, level::Symbol) = (_MODULE_CONCRETE[mod] = level; nothing)

function _concrete_method(mod::Module, args, level::Symbol)
    isempty(args) && error("@enforce_concrete_only and @warn_on_abstract go before a method, before @trait_module, or in a trait's body")
    # `@enforce_concrete_only @trait_module`: the module's traits ask for concrete parts, as each trait's
    # `@enforce_concrete_only` without names does (traits §14); a method asks for them before it
    if length(args) == 1 && Meta.isexpr(args[1], :macrocall) && _macro_name(args[1].args[1]) === Symbol("@trait_module")
        return Expr(:block, args[1], :($(GlobalRef(@__MODULE__, :_module_concrete!))($mod, $(QuoteNode(level)))))
    end
    def = args[end]
    def = Meta.isexpr(def, :macrocall) ? macroexpand(mod, def) : def
    _is_definition(def) || error("@enforce_concrete_only and @warn_on_abstract go before a method's definition, or in a trait's body")
    names = Symbol[a for a in args[1:end-1]]
    sig = def.args[1]
    wherevars = Symbol[]
    while Meta.isexpr(sig, :where)
        for w in sig.args[2:end]
            push!(wherevars, w isa Symbol ? w : (w.args[1])::Symbol)
        end
        sig = sig.args[1]
    end
    Meta.isexpr(sig, :(::)) && (sig = sig.args[1])
    call = sig::Expr
    fname = call.args[1]
    argnames = Symbol[]
    for a in call.args[2:end]
        Meta.isexpr(a, :parameters) && continue
        a = Meta.isexpr(a, :kw) ? a.args[1] : a
        Meta.isexpr(a, :(::)) && length(a.args) == 2 && a.args[1] isa Symbol && push!(argnames, a.args[1])
    end
    isempty(names) && (names = vcat(wherevars, argnames))
    lib = GlobalRef(@__MODULE__, :_concrete_param)
    libself = GlobalRef(@__MODULE__, :_concrete_self)
    checks = Any[]
    for n in names
        if n in wherevars
            push!(checks, :($lib($(QuoteNode(level)), $(QuoteNode(fname)), $(QuoteNode(n)), $n)))
        elseif n in argnames
            push!(checks, :($libself($(QuoteNode(level)), $(QuoteNode(fname)), $(QuoteNode(n)), $n)))
        elseif n === :result
            continue
        else
            error("@enforce_concrete_only: $n is neither a `where` variable, an argument of $fname, nor `result`")
        end
    end
    body = def.args[2]
    if :result in names && !(:result in wherevars) && !(:result in argnames)
        # the body as a function of its own: its inferred result is the method's at this signature
        inner = gensym(:body)
        rt = GlobalRef(Base, :_return_type)
        libres = GlobalRef(@__MODULE__, :_concrete_result)
        body = Expr(:block,
            :(local $inner = () -> $body),
            :($libres($(QuoteNode(level)), $(QuoteNode(fname)), $rt($inner, Tuple{}))),
            :($inner()))
    end
    def.args[2] = Expr(:block, checks..., body)
    return def
end

"""
    VerifyReport

What `verify_main` found: every target the program can reach (signatures), and the calls a trimmed
binary cannot resolve (run-time sites).
"""
struct VerifyReport
    entry::Any
    targets::Vector{Any}
    entrypoints::Vector{Any}    # the targets that no call in the code names: a build is told these;
                                # a signature, or a method instance
    holes::Vector{RuntimeSite}
    complete::Bool              # false where the walk stopped at its bound
    pirates::Vector{RuntimeSite} # the lint (facts §11.3): calls that select a pirate's method defined before the code
end
function Base.show(io::IO, ::MIME"text/plain", r::VerifyReport)
    print(io, "verify_main: ", _callform(r.entry), "\n  ", length(r.targets), " targets, ", length(r.entrypoints), " of them entry points, ", length(r.holes), " run-time sites")
    for h in first(r.holes, 12)
        print(io, "\n  ", h.file, ":", h.line, "  ", h.call, "\n      ", first(h.cause))
    end
    isempty(r.pirates) || print(io, "\n  ", length(r.pirates), " call", length(r.pirates) == 1 ? "" : "s", " at a pirate's method:")
    for p in first(r.pirates, 12)
        print(io, "\n  ", p.file, ":", p.line, "  ", p.call, "\n      ", first(p.cause))
    end
    r.complete || print(io, "\n  (the walk stopped at its bound, after $(length(r.targets)) signatures: the list is not complete)")
end

"""
    verify_main(main, argtypes; entrypoints = true, bound = 100_000) -> VerifyReport

Every target a program reaches from `main` at `argtypes`, for `juliac --trim` (traits §16): the calls
its code resolves, a function passed at a `Callable` at its signature, every declared member as a
target of an operation on a value known by its trait; and the calls left to run time. With
`entrypoints = true`, the targets are signatures a build can compile. The report's `entrypoints` are
the targets that no call in the code names (the members', the wrappers' and the `Callable`s'): the
signatures to give the build as entry points; `add_entrypoints(report)` gives them to a build. The walk stops after `bound` signatures; the report's
`complete` is then false. The report's `pirates` are the calls whose method is a pirate's (facts §11.3's lint).
"""
function verify_main(@nospecialize(main), @nospecialize(argtypes::Tuple); entrypoints::Bool = true,
                     bound::Int = _VERIFY_BOUND, world::Union{Nothing,UInt} = nothing)
    _build_base()
    world === nothing && (world = Base.get_world_counter())
    sig = Base.signature_type(main, argtypes)
    w = _verify_walk(sig, world; bound)
    # an instance compiled at a set (a `Dynamic` argument) is a target too
    targets = entrypoints ? Any[T for T in w.seen if T isa DataType && !Base.has_free_typevars(T)] : Any[w.seen...]
    # the holes and the pirates are the build's own check's, the holes' root causes the record's (traits §14)
    q = _record_sites(sig, world)
    got = _build_sites(sig, world, q)
    return VerifyReport(sig, targets, Any[T for T in w.extra if T isa Core.MethodInstance || T in w.seen],
                        got === nothing ? q.sites : got[1], w.complete, got === nothing ? RuntimeSite[] : got[6])
end

"""
    add_entrypoints(report::VerifyReport)

Give a `juliac --trim` build the report's entry points (traits §16). Outside a build it does nothing.
"""
function add_entrypoints(r::VerifyReport)
    ccall(:jl_generating_output, Cint, ()) != 0 || return nothing
    for T in r.entrypoints
        Base.Experimental.entrypoint(T)    # a signature, or the instance at a member (a `MethodInstance`)
    end
    return nothing
end
