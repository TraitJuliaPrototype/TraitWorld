# The bounds check (the architecture moves, move 2; the design `writeup/plans/2026-12-19-fta2-bounds-check.md`): a
# package's method checked by one typing pass of its body at its check signature, with the stand-ins made opaque by the
# transfer functions (form A, E-645). A clean-room engine beside the present check, behind a switch: `check_bounds(M)`,
# and at a module's end where `bounds_engine!(true)` or `JULIA_TW_ENGINE=bounds`.
#
# The pass reads only the module's own code. Its rules at a call:
# - an operation, or a declared function: typed by the contract or the declaration; the callee is never read;
# - the module's own function: read; at an open value, every method that may take the call for some type under the
#   bound, each at the stand-in narrowed to what its signature asks (the lookup under the bound);
# - another owner's undeclared function at concrete types: an obligation on that owner's code (signature and caller),
#   typed by Julia's own inference of the call, never read by the check;
# - another owner's undeclared function at an open value: rule 14's residual where it is Julia's or the library's (typed
#   at the bound by Julia's own inference: nothing is inferred at a stand-in), a fault where it is another package's;
# - a builtin: by a table; nothing is evaluated at a stand-in; a test's branch keeps its refinement at a stand-in.
# What the engine does not handle yet is refused, named "not yet: …", and counted: never accepted.

module Bounds

import ..TraitWorld
const TW = TraitWorld
const CC = Base.Compiler
using Base.Compiler: AbstractInterpreter, NativeInterpreter, AbsIntState, widenconst, Const, MethodMatches,
    MethodLookupResult

# ------------------------------------------------------------------------------------------------------ the output

"A fault of the check: its kind, what, the owner of the failing call's function, and its place."
struct BoundsFault
    kind::Symbol      # :nomethod, :dispatch, :builtin, :bymethods, :openvalue, :narrow, :result, :notyet, :branch
    what::Any         # a `Msg`: its parts, printed only where the report is read
    owner::Any
    file::Symbol
    line::Int
end
"A message kept as its parts (types are printed only where the report is read: printing them was 38 % of a check)."
struct Msg
    parts::Tuple
end
Msg(xs...) = Msg(xs)
Msg(s::AbstractString) = Msg((s,))     # (the struct's own constructor would take one part as the tuple, and convert it)
Base.string(m::Msg) = string(m.parts...)
Base.print(io::IO, m::Msg) = foreach(x -> print(io, x), m.parts)
Base.:(==)(a::Msg, b::Msg) = a.parts == b.parts
"An obligation on another owner's code: the call's signature, at concrete types, and the method that makes it."
struct Obligation
    sig::Any
    caller::Method
end
"A row of the record: a call in the module's own code, what settled it (`kind`), its signature."
struct CallRow
    method::Method
    pc::Int
    kind::Symbol      # :operation, :declared, :own, :own_split, :barrier, :obligation, :residual, :fault, :notyet
    sig::Any
end
"The verdict of one method at its check signature."
struct BoundsVerdict
    method::Method
    sig::Any
    verdict::Symbol           # :pass, :refused, :notyet
    faults::Vector{BoundsFault}
    residuals::Vector{BoundsFault}
    obligations::Vector{Obligation}
    record::Vector{CallRow}
    rt::Any
end
"`check_bounds(M)`: the verdict of each entry, and of each method of the module reached through a function barrier."
struct BoundsReport
    mod::Module
    verdicts::Vector{BoundsVerdict}
    seconds::Float64
end
passes(r::BoundsReport) = all(v -> v.verdict === :pass, r.verdicts)

# ------------------------------------------------------------------------------------------------------ the state

# What the pass noted in one frame (a method instance): kept across checks in the same world (the verdict cache)
mutable struct FrameNotes
    faults::Vector{BoundsFault}
    residuals::Vector{BoundsFault}
    obligations::Vector{Obligation}
    record::Vector{CallRow}
    callees::Vector{Any}      # the module's own method instances it reaches, and the barrier's (method, signature)
end
FrameNotes() = FrameNotes(BoundsFault[], BoundsFault[], Obligation[], CallRow[], Any[])

mutable struct State
    root::Module
    world::UInt
    bound::IdDict{Any,Any}          # stand-in => its bound
    memo::IdDict{Any,Bool}          # a type => whether it holds a stand-in
    gmemo::IdDict{Any,Any}          # a call's type => the lookup under the bound (keyed by the type's identity)
    notes::IdDict{Any,FrameNotes}   # a method instance => what its frame noted
    barrier::Vector{Any}            # (method, signature) to check at its own check signature
    sv::Any
end

# The verdict cache: per world, the frames' notes and the entries' verdicts (method, signature) => verdict
const CACHE = Dict{UInt,Any}()
const OWNER = Dict{UInt,Any}()
function cache_of(world::UInt)
    get!(CACHE, world) do
        (notes = IdDict{Any,FrameNotes}(), verdicts = Dict{Tuple{Method,Any},BoundsVerdict}(),
         bound = IdDict{Any,Any}(), gmemo = IdDict{Any,Any}(), rt = Dict{Any,Any}())
    end
end

isstandin(st::State, @nospecialize(T)) = haskey(st.bound, T)
function holds_standin(st::State, @nospecialize(T), depth::Int = 0)
    depth > 12 && return false
    T isa TypeVar && return holds_standin(st, T.ub, depth + 1)
    T isa Type || return false
    haskey(st.bound, T) && return true
    r = get(st.memo, T, nothing)
    r === nothing || return r
    r = if T isa Union
        holds_standin(st, T.a, depth + 1) || holds_standin(st, T.b, depth + 1)
    elseif T isa UnionAll
        holds_standin(st, T.var.ub, depth + 1) || holds_standin(st, T.body, depth + 1)
    elseif T isa Core.TypeofVararg
        isdefined(T, :T) && holds_standin(st, T.T, depth + 1)
    elseif T isa DataType
        any(p -> holds_standin(st, p, depth + 1), T.parameters)
    else
        false
    end
    st.memo[T] = r
    return r
end
function holds_standin_lat(st::State, @nospecialize(a))
    a isa Core.TypeofVararg && return holds_standin(st, a)
    a isa Const && return (a.val isa Type && holds_standin(st, a.val)) || holds_standin(st, typeof(a.val))
    return holds_standin(st, widenconst(a))
end
standin_value(st::State, @nospecialize(a)) =
    a isa Core.TypeofVararg ? nothing : (t = widenconst(a); isstandin(st, t) ? t : nothing)
standin_typeobj(st::State, @nospecialize(a)) =
    a isa Const ? (a.val isa Type && holds_standin(st, a.val) ? a.val : nothing) :
    (a isa Core.TypeofVararg ? nothing :
     (t = widenconst(a); t isa DataType && t.name === Type.body.name && holds_standin(st, t.parameters[1]) ? t : nothing))

function within(m, root::Module)
    m isa Module || return false
    while true
        m === root && return true
        p = parentmodule(m)
        p === m && return false
        m = p
    end
end
function frame_method(sv)
    mi = CC.frame_instance(sv)
    return mi.def isa Method ? mi.def : nothing
end
own_frame(st::State, sv) = (m = frame_method(sv); m !== nothing && within(m.module, st.root))
function fn_module(@nospecialize(ft))
    ft isa DataType || return nothing
    if ft.name === Type.body.name
        X = ft.parameters[1]
        X isa TypeVar && return nothing
        X = Base.unwrap_unionall(X)
        return X isa DataType ? X.name.module : nothing
    end
    return ft.name.module
end
is_julias(m) = m isa Module && (within(m, Base) || within(m, Core) || within(m, TW) || _is_stdlib(m))
_is_stdlib(m::Module) = (r = Base.moduleroot(m); p = pathof(r); p !== nothing && startswith(p, Sys.STDLIB))

# a set's value, the wrapper, or the box: a value the program's build branches over the members at (the function barrier)
function known_by_set(st::State, @nospecialize(a))
    a isa Core.TypeofVararg && return false
    t = widenconst(a)
    holds_standin(st, t) && return false
    return ccall(:jl_has_open_set, Cint, (Any,), t) != 0
end

function place(sv)
    m = frame_method(sv)
    file, line = m === nothing ? (:unknown, 0) : (m.file, Int(m.line))
    try
        lin = Base.IRShow.buildLineInfoNode(sv.src.debuginfo, nothing, sv.currpc)
        isempty(lin) || ((file, line) = (lin[1].file, Int(lin[1].line)))
    catch
    end
    return file, line
end
function frame_notes(st::State, sv)
    mi = CC.frame_instance(sv)
    return get!(FrameNotes, st.notes, mi)
end
function fault!(st::State, sv, kind::Symbol, @nospecialize(owner), what; residual::Bool = false)
    sv === nothing && return nothing
    own_frame(st, sv) || return nothing         # (another owner's code is never read)
    n = frame_notes(st, sv)
    file, line = place(sv)
    f = BoundsFault(kind, what isa Msg ? what : Msg(what), owner, Symbol(file), line)
    v = residual ? n.residuals : n.faults
    any(x -> x.kind === f.kind && x.what == f.what && x.line == f.line, v) || push!(v, f)
    return nothing
end
function row!(st::State, sv, kind::Symbol, @nospecialize(sig))
    (sv === nothing || !own_frame(st, sv)) && return nothing
    m = frame_method(sv)
    push!(frame_notes(st, sv).record, CallRow(m, sv.currpc, kind, sig))
    return nothing
end

# ------------------------------------------------------------------------------------------------------ the interpreter

struct BoundsMT <: CC.MethodTableView
    inner::CC.MethodTableView
    st::State
end
struct BoundsInterp <: AbstractInterpreter
    native::NativeInterpreter
    st::State
    mt::BoundsMT
    owner::Any
end
CC.InferenceParams(i::BoundsInterp) = CC.InferenceParams(i.native)
CC.OptimizationParams(i::BoundsInterp) = CC.OptimizationParams(i.native)
CC.get_inference_world(i::BoundsInterp) = CC.get_inference_world(i.native)
CC.get_inference_cache(i::BoundsInterp) = CC.get_inference_cache(i.native)
CC.cache_owner(i::BoundsInterp) = i.owner
CC.method_table(i::BoundsInterp) = i.mt
CC.may_optimize(::BoundsInterp) = false
CC.may_compress(::BoundsInterp) = false
CC.may_discard_trees(::BoundsInterp) = false
CC.code_policy(i::BoundsInterp) = CC.code_policy(i.native)
CC.closed_root(i::BoundsInterp) = CC.closed_root(i.native)
CC.closed_modular(i::BoundsInterp) = CC.closed_modular(i.native)
CC.reads_declarations(i::BoundsInterp, sv::AbsIntState) = CC.reads_declarations(i.native, sv)
CC.closed_package_check(i::BoundsInterp) = CC.closed_package_check(i.native)
CC.closed_build(i::BoundsInterp) = CC.closed_build(i.native)
CC.closed_process(i::BoundsInterp) = CC.closed_process(i.native)
CC.closed_package(i::BoundsInterp) = CC.closed_package(i.native)
CC.closed_program(i::BoundsInterp) = CC.closed_program(i.native)
CC.closed_modular_result(i::BoundsInterp, @nospecialize(atype), @nospecialize(rt), sv::AbsIntState) =
    CC.closed_modular_result(i.native, atype, rt, sv)
CC.isoverlayed(t::BoundsMT) = CC.isoverlayed(t.inner)
CC.findsup(@nospecialize(sig::Type), t::BoundsMT) = CC.findsup(sig, t.inner)

# Julia's lookup, kept across worlds as Julia keeps its own code: keyed by the signature's identity (egal, as Julia's
# type caches are), valid from the world it was made in until the method table invalidates it. Its validity is an
# instance of the check's own (a `CodeInstance` under the owner `LOOKUP_OWNER`, in no cache) with the lookup's edges:
# the signature at the method table (a method added that may take the call, or a membership replayed, ends it) and each
# matched method's instance (a method deleted ends it); its `max_world` is what Julia's invalidation sets.
# (A lookup with an ambiguity starts with the marker `AMBIGUOUS`: no case settles it.)
const AMBIGUOUS = :ambiguous
const LOOKUP_OWNER = :bounds_check_lookup
const LOOKUPS = Dict{Tuple{Int,Bool},IdDict{Any,Tuple{Any,UInt,Core.CodeInstance}}}()
_anchor() = nothing
const ANCHOR = Ref{Any}(nothing)
anchor_mi() = (a = ANCHOR[]; a === nothing ? (ANCHOR[] = CC.specialize_method(only(methods(_anchor)), Tuple{typeof(_anchor)}, Core.svec())) : a)::Core.MethodInstance
function validity(@nospecialize(sig), ms, world::UInt)
    ci = Core.CodeInstance(anchor_mi(), LOOKUP_OWNER, Any, Any, nothing, nothing, Int32(0), world, typemax(UInt),
                           UInt32(0), nothing, nothing, Core.svec())
    ccall(:jl_method_table_add_backedge, Cvoid, (Any, Any), sig, ci)
    if ms isa Vector
        for mm in ms
            mm isa Core.MethodMatch || continue
            ccall(:jl_method_instance_add_backedge, Cvoid, (Any, Any, Any), CC.specialize_method(mm), nothing, ci)
        end
    end
    return ci
end
valid_in(ci::Core.CodeInstance, w0::UInt, world::UInt) = w0 <= world <= (@atomic :acquire ci.max_world)
function lookup(@nospecialize(sig), lim::Int, world::UInt; couldmode::Bool = false)
    tab = get!(() -> IdDict{Any,Tuple{Any,UInt,Core.CodeInstance}}(), LOOKUPS, (lim, couldmode))
    hit = get(tab, sig, nothing)
    hit !== nothing && valid_in(hit[3], hit[2], world) && return hit[1]
    lo = Ref{UInt}(typemin(UInt)); hi = Ref{UInt}(typemax(UInt))
    amb = Ref{Int32}(0)
    ms = could(() -> Base._methods_by_ftype(sig, nothing, lim, world, true, lo, hi, amb), couldmode)
    amb[] != 0 && ms isa Vector && (ms = Any[AMBIGUOUS; ms])
    # (a lookup made in an older world than the latest is not kept: methods added since are not in its edges' reach)
    world == Base.get_world_counter() && (tab[sig] = (ms, world, validity(sig, ms, world)))
    return ms
end
lookup_valid_from(@nospecialize(sig), lim::Int, couldmode::Bool = false) =
    (h = get(get(LOOKUPS, (lim, couldmode), Dict()), sig, nothing); h === nothing ? nothing : h)

could(f, on::Bool) = on ? (old = ccall(:jl_set_membership_could, Cint, (Cint,), 1);
                          try f() finally ccall(:jl_set_membership_could, Cint, (Cint,), old) end) : f()
has_open(@nospecialize(T)) = ccall(:jl_has_open_set, Cint, (Any,), T) != 0

# ------------------------------------------------------------------------- transfer function 1: the lookup under the bound

# each stand-in replaced by one type variable under its bound, the same variable at each of its places
function generalize(st::State, @nospecialize(T))
    vars = IdDict{Any,TypeVar}()
    out = _gen(st, T, vars, 0)
    for (_, v) in vars
        out = UnionAll(v, out)
    end
    return out, vars
end
function _gen(st::State, @nospecialize(T), vars, depth)
    depth > 12 && return T
    T isa Type && isstandin(st, T) && return get!(() -> TypeVar(Symbol("_S", length(vars) + 1), st.bound[T]), vars, T)
    holds_standin(st, T) || return T
    if T isa Union
        return Union{_gen(st, T.a, vars, depth + 1), _gen(st, T.b, vars, depth + 1)}
    elseif T isa Core.TypeofVararg
        return isdefined(T, :N) ? Vararg{_gen(st, T.T, vars, depth + 1), T.N} : Vararg{_gen(st, T.T, vars, depth + 1)}
    elseif T isa DataType
        ps = Any[_gen(st, p, vars, depth + 1) for p in T.parameters]
        return try T.name.wrapper{ps...} catch; T end
    end
    return T
end
# the methods that may take a call for some type under the bound (`nothing`: too many)
# (the generalized type per call type, kept: a stand-in's bound is its own; the lookup is kept as `lookup` keeps it)
const GENERALIZED = IdDict{Any,Tuple{Any,Any,Bool}}()
function under_bound(st::State, @nospecialize(sig))
    gen, vars, cm = get!(GENERALIZED, sig) do
        gen, vars = generalize(st, sig)
        (gen, vars, any(v -> has_open(v.ub), values(vars)))
    end
    return (gen, vars, lookup(gen, 60, st.world; couldmode = cm))
end
covers_bound(ms) = ms isa Vector && any(mm -> mm isa Core.MethodMatch && mm.fully_covers, ms)
ambiguous(ms) = ms isa Vector && !isempty(ms) && ms[1] === AMBIGUOUS
matches(ms) = ms isa Vector ? Any[x for x in ms if x isa Core.MethodMatch] : ms

# one stand-in per abstract type narrowed to (a fresh one per narrowing would make the pass at a recursive call never end)
const FRESH = IdDict{Any,Int}()
function fresh_under!(st::State, @nospecialize(S))
    T = TW.opaque_under(S, get!(TW._fresh_number, FRESH, S))
    T === nothing && return nothing
    st.bound[T] = S
    return T
end
# one arm of the split at the module's own function: the call's stand-ins narrowed to what the method asks (kept per
# generalized call and method: a function of the two, the stand-ins of a narrowing being one per type)
const NARROWED = IdDict{Any,Tuple{Any,String}}()
function narrowed_spec(st::State, @nospecialize(gen), vars, m::Method)
    ti = typeintersect(gen, m.sig)
    ti === Union{} && return nothing, ""
    back = Dict{Symbol,Any}(v.name => S for (S, v) in vars)
    subst = Pair{TypeVar,Any}[]
    while ti isa UnionAll
        v = ti.var
        S = get(back, v.name, nothing)
        val = if S !== nothing && (v.ub === st.bound[S] || v.ub === Any)
            S
        elseif isconcretetype(v.ub)
            v.ub
        elseif v.ub isa DataType && isabstracttype(v.ub) && !Base.has_free_typevars(v.ub) && v.ub !== Any
            fresh_under!(st, v.ub)
        else
            nothing
        end
        val === nothing && return nothing, string("narrowing to ", v.ub)
        push!(subst, v => val)
        ti = ti.body
    end
    out = ti
    for (v, val) in subst
        out = try (UnionAll(v, out)){val} catch; return nothing, "narrowing" end
    end
    return out, ""
end
mkmatch(@nospecialize(spec), m::Method, covers::Bool) =
    Core.MethodMatch(spec, (ccall(:jl_type_intersection_with_env, Any, (Any, Any), spec, m.sig)::Core.SimpleVector)[2], m, covers)

function CC.findall(@nospecialize(sig::Type), t::BoundsMT; limit::Int = -1)
    st = t.st
    sv = st.sv
    (sv === nothing || !own_frame(st, sv)) && return CC.findall(sig, t.inner; limit)
    u = Base.unwrap_unionall(sig)
    (u isa DataType && length(u.parameters) >= 1) || return CC.findall(sig, t.inner; limit)
    ft = u.parameters[1]
    fm = fn_module(ft)
    own = within(fm, st.root) || ft === typeof(Core.kwcall)
    if !holds_standin(st, sig)
        # the module's own function: its methods are final in the package's check, so every method that may take the
        # call is read (the module's own code), at any number of them
        own || return CC.findall(sig, t.inner; limit)
        res = CC.findall(sig, t.inner; limit)
        res === nothing || return res
        return CC.findall(sig, t.inner; limit = 60)
    end
    if !own
        # another owner's function at an open value that the compiler did not settle by a contract or a declaration: it is
        # never read at a stand-in
        within(fm, TW) && !within(fm, TW.BaseTraits) && return CC.findall(sig, t.inner; limit)
        # (a box's forwarder at an open value: the library's machinery, read as the compiler's rules are, as at a
        # concrete box in `abstract_call_gf_by_type`; the kept forms' method of an operation, which forwards it
        # (lowering §2), is that machinery whichever module defines the trait)
        lm = matches(lookup(sig, 4, st.world))
        lm isa Vector && !isempty(lm) &&
            all(mm -> (x = (mm::Core.MethodMatch).method; within(x.module, TW) || is_forwarder(x) ||
                       (takes_box(x.sig) && TW._is_operation_fn(ft))), lm) &&
            return CC.findall(sig, t.inner; limit)
        fault!(st, sv, :openvalue, fm, Msg("outside every declared signature of ", ft, ": ", sig))
        return MethodLookupResult(Any[], CC.WorldRange(), false, nothing)
    end
    # the module's own function at an open value: every method under the bound, each arm narrowed
    TRACE[] && trace(:lookup, sig)
    res = CC.findall(sig, t.inner; limit)
    gen, vars, G = under_bound(st, sig)
    if !(G isa Vector)
        fault!(st, sv, :notyet, fm, Msg("not yet: more than 60 methods under the bound at ", sig))
        return res
    end
    covers_bound(G) || fault!(st, sv, :nomethod, fm, Msg("no method for some type under the bound: ", sig))
    ambiguous(G) && fault!(st, sv, :dispatch, fm, Msg("an ambiguity for some type under the bound: ", sig))
    ms = Any[]
    for mm in matches(G)
        mm = mm::Core.MethodMatch
        m = mm.method
        isdefined(m, :generator) && fault!(st, sv, :notyet, m.module, Msg("not yet: a generated function at an open value, ", m.name))
        spec, why = sig <: m.sig ? (sig, "") : get!(() -> narrowed_spec(st, gen, vars, m), NARROWED, (gen, m))
        if spec === nothing
            isempty(why) || fault!(st, sv, :notyet, fm, Msg("not yet: ", why, " (", m.name, ")"))
            continue
        end
        # dispatch at the arm's types must choose this method: an ambiguity, or another method, is a fault
        if spec !== sig
            chk = lookup(spec, 4, st.world)
            (chk isa Vector && !ambiguous(chk) && length(chk) == 1 && (chk[1]::Core.MethodMatch).method === m) ||
                fault!(st, sv, :dispatch, fm, Msg("at ", spec, " dispatch does not choose ", m.sig, " (an ambiguity or another method)"))
        end
        push!(ms, mkmatch(spec, m, mm.fully_covers))
    end
    length(G) > 1 && row!(st, sv, :own_split, sig)
    isempty(ms) && return res
    return MethodLookupResult(ms, res === nothing ? CC.WorldRange() : res.valid_worlds, false, nothing)
end

# ------------------------------------------------------------------------- the stop at every other owner's function

# a function, a closure or a type with constructors of the module, at any depth: a trait as a value has none
function carries_code(st::State, @nospecialize(t))
    if t isa DataType && t.name === Type.body.name
        X = t.parameters[1]
        X isa Type && TW._istrait_type(X) && return false
    end
    return CC.carries_module_code(t, st.root)
end

# a lookup the code resolves: at each split of its unions (at most 4), one method that covers it (the record's rules 4, 5)
function settled(st::State, @nospecialize(sig))
    u = Base.unwrap_unionall(sig)
    u isa DataType || return false
    n = 1
    for p in u.parameters
        p isa Union && (n *= length(Base.uniontypes(p)))
    end
    splits = n == 1 ? Any[sig] : n <= 4 ? Any[Tuple{x...} for x in Iterators.product((p isa Union ? Base.uniontypes(p) : Any[p] for p in u.parameters)...)] : Any[sig]
    for s in splits
        ms = lookup(s, 2, st.world)
        (ms isa Vector && !ambiguous(ms) && length(ms) == 1 && (ms[1]::Core.MethodMatch).fully_covers) || return false
    end
    return true
end

# whether some method takes the call: a call no method takes raises at every value (a fault in the module's own code,
# traits §14.1), and Julia types it as `Union{}`, which no later rule sees. (A call some methods take for some of its
# values is the record's rule on calls left to dispatch, not this one.)
function some_method(st::State, @nospecialize(atype))
    ms = matches(lookup(atype, 60, st.world))
    return !(ms isa Vector && isempty(ms))
end

# Julia's own result of a call it infers (plain, in the session's cache): the check never reads the callee. Typed as Julia
# types the call: where more methods may take it than Julia's limit for the call (`max_methods`, the function's or the
# module's override, else the interpreter's), Julia's answer is `Any` and no method is inferred; else each method at the
# call's types, its result read from Julia's code cache where it is there. Kept as the lookup it rests on is kept.
# (the result and the code instances it was read from, with the lookup's validity: kept while each is valid)
const JRT = IdDict{Any,Tuple{Any,UInt,Any,Vector{Core.CodeInstance}}}()
function julia_rt(st::State, @nospecialize(sig), maxm::Int)
    w = st.world
    ms = matches(lookup(sig, 60, w))
    (ms isa Vector && length(ms) > maxm) && return Any
    hit = get(JRT, sig, nothing)
    if hit !== nothing && (hit[3] === nothing ? hit[2] == w : valid_in(hit[3]::Core.CodeInstance, hit[2], w)) &&
       all(ci -> valid_in(ci, (@atomic :acquire ci.min_world), w), hit[4])
        return hit[1]
    end
    cis = Core.CodeInstance[]
    r, cached = _julia_rt(st, sig, cis)
    lk = lookup_valid_from(sig, 60)
    # kept across worlds while the lookup it rests on is valid and every result was Julia's cached code; else for
    # this world
    JRT[sig] = cached && lk !== nothing && valid_in(lk[3], lk[2], w) ? (r, lk[2], lk[3], cis) : (r, w, nothing, cis)
    return r
end
function _julia_rt(st::State, @nospecialize(sig), cis::Vector{Core.CodeInstance})
    ms = matches(lookup(sig, 60, st.world))
    ms isa Vector || return Any, false
    isempty(ms) && return Union{}, true
    nat = NativeInterpreter(st.world)
    rt = Union{}
    cached = true
    for mm in ms
        mi = CC.specialize_method(mm::Core.MethodMatch)
        # Julia's code cache first (its own result where it inferred the method), else Julia's inference of it
        ci = CC.infers_other_policy(nat, mi) ? nothing :
             (try CC.typeinf_ext(nat, mi, CC.SOURCE_MODE_NOT_REQUIRED) catch; nothing end)
        if ci isa Core.CodeInstance
            push!(cis, ci)
            r = ci.rettype
        else
            cached = false
            r = try CC.typeinf_type(nat, mi) catch; nothing end
        end
        r === nothing && return Any, false
        rt = CC.tmerge(rt, r)
    end
    return rt, cached
end
done(@nospecialize(rt)) = CC.Future(CC.CallMeta(rt, Any, CC.Effects(), CC.NoCallInfo()))

const NOT_YET_FNS = Any[Base.broadcasted, Base.materialize, Base.Broadcast.instantiate, Base.invokelatest,
                        Core._call_latest, Base.Threads.threading_run]
const BY_METHODS_FNS = Any[applicable, hasmethod, Base.which, methods, Core._hasmethod]
const RESIDUALS = IdDict{Module,Int}()
const PASSED = IdDict{Module,Bool}()        # a module whose bounds check passed      # a module checked by this engine, with its residuals' number

isfn(@nospecialize(ft), fns) = ft isa DataType && isdefined(ft, :instance) && any(x -> x === ft.instance, fns)
has_contract_fn(@nospecialize(ft)) = TW._is_operation_fn(ft) ||
    (tn = CC.declared_typename(ft); tn !== nothing && isdefined(tn, :declared))
const DYNAMIC = (Base.unwrap_unionall(Core.Dynamic)::DataType).name
function at_box(@nospecialize(sig))
    u = Base.unwrap_unionall(sig)
    u isa DataType || return false
    ps = u.parameters
    for i in 2:length(ps)
        q = Base.unwrap_unionall(ps[i])
        q isa DataType && q.name === DYNAMIC && return true
    end
    return false
end
# whether a method's signature takes a box at a place (a method defined at a trait's kept forms, `Union{Compiled{…},
# Dynamic{…}}` included): there an argument is a box at run time
function takes_box(@nospecialize(sig))
    u = Base.unwrap_unionall(sig)
    u isa DataType || return false
    D = DYNAMIC
    for p in u.parameters[2:end]
        for q in Base.uniontypes(Base.unwrap_unionall(p))
            q = Base.unwrap_unionall(q)
            q isa DataType && q.name === D && return true
        end
    end
    return false
end
# a call the library's machinery takes: every method Julia's lookup finds is the library's, a box's forwarder, or at a box
library_call(ms) = ms isa Vector && !isempty(ms) &&
    all(mm -> (x = (mm::Core.MethodMatch).method; within(x.module, TW) || at_box(x.sig) || is_forwarder(x)), ms)
# whether a method is a forwarder a definition made (its source read once: a property of the method, kept per method)
const FORWARDER = IdDict{Method,Bool}()
is_forwarder(m::Method) = get!(() -> TW._is_forwarder(m), FORWARDER, m)
is_box(@nospecialize(a)) = !(a isa Core.TypeofVararg) && (t = widenconst(a); t isa DataType && t.name === DYNAMIC)

function CC.abstract_call_gf_by_type(interp::BoundsInterp, @nospecialize(func), arginfo::CC.ArgInfo, si::CC.StmtInfo,
                                     @nospecialize(atype), sv::AbsIntState, max_methods::Int; kws...)
    st = interp.st
    st.sv = sv
    dflt() = (st.sv = sv; @invoke CC.abstract_call_gf_by_type(interp::AbstractInterpreter, func, arginfo, si, atype, sv,
                                                             max_methods; kws...))
    argtypes = arginfo.argtypes
    u = Base.unwrap_unionall(atype)
    (u isa DataType && !isempty(u.parameters)) || return dflt()
    ft = u.parameters[1]
    # a keyword call: classified by the function it calls
    kft = ft === typeof(Core.kwcall) && length(u.parameters) >= 3 ? u.parameters[3] : ft
    fm = fn_module(kft)
    open = holds_standin(st, atype)
    TRACE[] && trace(:call, (CC.frame_instance(sv).def, atype))
    # the module's own function: read (its lookup under the bound in `findall`); the library's machinery (the box's API,
    # the trait's functions) is read as the compiler's own rules are
    if within(fm, st.root)
        row!(st, sv, :own, atype)
        # at concrete types a call no method takes raises; at an open value the lookup under the bound asks (`findall`)
        # (a set's value other than its box is one a program's build branches over the members at: not asked here)
        open || any(a -> !(a isa Core.TypeofVararg) && known_by_set(st, a) && !is_box(a), argtypes[2:end]) ||
            some_method(st, atype) || fault!(st, sv, :nomethod, fm, Msg("no method takes the call: ", atype))
        return dflt()
    end
    if within(fm, TW) && !within(fm, TW.BaseTraits)
        row!(st, sv, :library, atype)
        return dflt()
    end
    # a test by methods at an open value
    if open && isfn(kft, BY_METHODS_FNS)
        fault!(st, sv, :bymethods, fm, Msg("a test by methods, ", kft, ", at an open value"))
        return done(Bool)
    end
    # an operation's call at a value typed by its set is typed by the contract (the box forwards it, lowering §2; a
    # stand-in under the trait is a member): asked before the box's forwarder, which is never read for it
    traitish = open || any(a -> is_box(a) || known_by_set(st, a), argtypes[2:end])
    isop = traitish && (try CC.declared_operation_result(interp, argtypes, atype, sv) catch; nothing end) !== nothing
    # a call the library's machinery takes (a box's forwarder that is no operation's call here): read, as the
    # compiler's rules are
    lm = isop ? nothing : matches(lookup(atype, 4, st.world))
    if library_call(lm)
        row!(st, sv, :library, atype)
        return dflt()
    end
    # a function with a contract or declarations, at an open value or a value known by its trait: the compiler's own
    # typing (the contract's or the declaration's result; never the callee); a call it does not settle reaches `findall`
    # (a declared function's call at an open value outside every declared signature: the declarations state nothing of
    # it, so it is the function's undeclared call, below: rule 14's residual where the function is Julia's, a fault
    # where it is another package's)
    declared_here = isop || (has_contract_fn(kft) &&
        (!open || (try CC.declared_call_result(interp, atype, sv, argtypes) catch; nothing end) !== nothing))
    TRACE[] && trace(:class, (atype, open, traitish, isop, declared_here))
    if traitish && declared_here
        if any(a -> !(a isa Core.TypeofVararg) && carries_code(st, widenconst(a)), argtypes[2:end])
            fault!(st, sv, :notyet, fm, Msg("not yet: a declared function given the module's code (a Callable bound): ", atype))
            return done(Any)
        end
        # (an operation's contract has a method at every member, by the membership's check; a declared signature only
        # where a method covers it, traits §6.5)
        if open && !isop
            _, _, G = under_bound(st, atype)
            G isa Vector && !covers_bound(G) &&
                fault!(st, sv, :nomethod, fm, Msg("a declared call no method takes for some type under the bound: ", atype))
        end
        # in a method defined at a trait's kept forms, an argument is a box at run time: there the contract's result
        # holds only where the box forwards the operation (lowering §2); a box whose trait has no kept forms forwards
        # nothing (`ConvertsTo{T}`, T-198), and no method takes the call there. (Elsewhere a box is the check's own
        # stand-in for a member, which the contract covers.)
        fmeth = frame_method(sv)
        if !open && fmeth !== nothing && takes_box(fmeth.sig) && any(a -> is_box(a), argtypes[2:end]) && !some_method(st, atype)
            fault!(st, sv, :nomethod, fm, Msg("no method takes the call at the box: ", atype))
            row!(st, sv, :fault, atype)
            return done(Union{})
        end
        row!(st, sv, :declared, atype)
        return dflt()
    end
    # a declared function at concrete types: its declaration where trusted, met with Julia's own result; never the callee
    tn = CC.declared_typename(kft)
    drt = (!open && tn !== nothing && isdefined(tn, :declared) && CC.declared_entries_trusted(tn)) ?
          (try CC.declared_function_result(ft, atype) catch; nothing end) : nothing
    if drt !== nothing
        if any(a -> !(a isa Core.TypeofVararg) && carries_code(st, widenconst(a)), argtypes[2:end])
            fault!(st, sv, :notyet, fm, Msg("not yet: a declared function given the module's code (a Callable bound): ", atype))
            return done(Any)
        end
        if fm isa Module && !is_julias(fm) && get(RESIDUALS, Base.moduleroot(fm), 0) > 0
            fault!(st, sv, :notyet, fm, Msg("not yet: a declared function whose package rests on Julia's code (its residuals carried up): ", atype))
        end
        ms = lookup(atype, 8, st.world)
        ms isa Vector && !covers_bound(ms) &&
            fault!(st, sv, :nomethod, fm, Msg("a declared call no method takes: ", atype))
        if !isconcretetype(drt) && Base.isdispatchtuple(atype)
            m = typeintersect(drt, julia_rt(st, atype, max_methods))
            m === Union{} || (drt = m)
        end
        row!(st, sv, :declared, atype)
        return done(drt)
    end
    # another owner's undeclared function
    if open && isfn(kft, NOT_YET_FNS)
        fault!(st, sv, :notyet, fm, Msg("not yet: ", kft, " at an open value"))
        row!(st, sv, :notyet, atype)
        return done(Any)
    end
    if open
        _, _, G = under_bound(st, atype)
        if G isa Vector
            for mm in matches(G)
                isdefined((mm::Core.MethodMatch).method, :generator) &&
                    fault!(st, sv, :notyet, fm, Msg("not yet: a generated function at an open value, ", mm.method.name))
            end
        end
        if !is_julias(fm)
            fault!(st, sv, :openvalue, fm, Msg("another package's undeclared function at an open value: ", atype))
            row!(st, sv, :fault, atype)
            return done(Any)
        end
        if G isa Vector && !isempty(G) && !covers_bound(G)
            fault!(st, sv, :nomethod, fm, Msg("no method for some type under the bound: ", atype))
        elseif G isa Vector && isempty(G)
            fault!(st, sv, :nomethod, fm, Msg("no method under the bound: ", atype))
        end
        fault!(st, sv, :residual, fm, Msg("rests on ", fm, "'s undeclared ", kft, " at ", atype); residual = true)
        row!(st, sv, :residual, atype)
        gen, _, _ = under_bound(st, atype)
        rt = julia_rt(st, gen, max_methods)
        # Julia's result at the bound states nothing in the variable's terms: the code after it is typed at the bound
        isconcretetype(rt) || rt === Union{} ||
            fault!(st, sv, :notyet, fm, Msg("not yet: Julia's undeclared ", kft, " at an open value, its result at the bound ", rt, " (no declaration states it in the variable's terms)"))
        return done(rt)
    end
    # concrete types: an obligation on the owner's code; a function of the module passed to it is not yet followed
    if any(a -> !(a isa Core.TypeofVararg) && carries_code(st, widenconst(a)), argtypes[2:end])
        fault!(st, sv, :notyet, fm, Msg("not yet: another owner's undeclared function given the module's code: ", atype))
        row!(st, sv, :notyet, atype)
        return done(Any)
    end
    ms = matches(lookup(atype, 8, st.world))
    if ms isa Vector && isempty(ms)
        fault!(st, sv, :nomethod, fm, Msg("no method: ", atype))
        return done(Union{})
    end
    if !settled(st, atype) && !any(p -> known_by_set(st, p) || is_box(p), u.parameters[2:end])
        fault!(st, sv, :dispatch, fm, Msg("left to dispatch: ", atype))
    end
    # (a call at a function value of unknown type has no owner: left to dispatch, above)
    if fm isa Module && !is_julias(fm) && !get(PASSED, Base.moduleroot(fm), false)
        fault!(st, sv, :notyet, fm, Msg("not yet: an obligation on another package's code that no check discharged: ", atype))
    end
    own_frame(st, sv) && push!(frame_notes(st, sv).obligations, Obligation(atype, frame_method(sv)))
    row!(st, sv, :obligation, atype)
    return done(julia_rt(st, atype, max_methods))
end

# a branch needs a `Bool` (traits §14.1): in the module's own code, a condition typed by anything wider is a fault
function branch_needs_bool!(me::CC.InferenceState, st::State)
    own_frame(st, me) || return nothing
    for (pc, x) in enumerate(me.src.code)
        x isa Core.GotoIfNot || continue
        c = x.cond
        T = c isa Core.SSAValue ? me.ssavaluetypes[c.id] : nothing
        (T === nothing || T isa CC.NotFound) && continue
        T = widenconst(T)
        (T === nothing || T === Union{} || T <: Bool) && continue
        n = get!(FrameNotes, st.notes, CC.frame_instance(me))
        m = frame_method(me)
        any(f -> f.kind === :branch && f.what == string(pc), n.faults) ||
            push!(n.faults, BoundsFault(:branch, Msg("a branch needs a Bool: its condition is ", T, " (statement ", pc, ")"), Core, m.file, Int(m.line)))
    end
    return nothing
end
const _MI = Core.MethodInstance
function CC.finishinfer!(me::CC.InferenceState, interp::BoundsInterp, cycleid::Int, opt_cache::IdDict{_MI,Core.CodeInstance})
    TRACE[] && trace(:frame, CC.frame_instance(me).specTypes)
    branch_needs_bool!(me, interp.st)
    return @invoke CC.finishinfer!(me::CC.InferenceState, interp::AbstractInterpreter, cycleid::Int, opt_cache::IdDict{_MI,Core.CodeInstance})
end
function CC.finishinfer!(me::CC.InferenceState, interp::BoundsInterp, cycleid::Int, opt_cache::IdDict{_MI,Core.CodeInstance},
                         cycle_results::IdDict{_MI,CC.InferenceResult})
    TRACE[] && trace(:frame, CC.frame_instance(me).specTypes)
    branch_needs_bool!(me, interp.st)
    return @invoke CC.finishinfer!(me::CC.InferenceState, interp::AbstractInterpreter, cycleid::Int,
                                   opt_cache::IdDict{_MI,Core.CodeInstance}, cycle_results::IdDict{_MI,CC.InferenceResult})
end

# (The frame a lookup is made for, `st.sv`, is set by every transfer function of Julia's that reaches the method table:
# the generic function's call, `applicable`, `hasmethod`, `invoke`; `audit_mt.sh` in experiments' `ne2` lists them.)

# a test by methods at an open value is a fault (traits §14.1): `applicable` is typed by Julia before the table of
# builtins, by its own lookup at the stand-in, which finds no method there and folds the branch
function CC.abstract_applicable(interp::BoundsInterp, argtypes::Vector{Any}, sv::AbsIntState)
    st = interp.st
    st.sv = sv
    if any(a -> holds_standin_lat(st, a), argtypes)
        fault!(st, sv, :bymethods, Core, Msg("a test by methods, ", applicable, ", at an open value"))
        row!(st, sv, :fault, CC.argtypes_to_type(argtypes))
        return done(Bool)
    end
    return @invoke CC.abstract_applicable(interp::AbstractInterpreter, argtypes, sv)
end

function CC._hasmethod_tfunc(interp::BoundsInterp, argtypes::Vector{Any}, sv::AbsIntState)
    st = interp.st
    st.sv = sv
    if any(a -> holds_standin_lat(st, a), argtypes)
        fault!(st, sv, :bymethods, Core, Msg("a test by methods, hasmethod, at an open value"))
        return CC.CallMeta(Bool, Any, CC.Effects(), CC.NoCallInfo())
    end
    return @invoke CC._hasmethod_tfunc(interp::AbstractInterpreter, argtypes, sv)
end

# `invoke` at an open value: not yet
function CC.abstract_invoke(interp::BoundsInterp, arginfo::CC.ArgInfo, si::CC.StmtInfo, sv::AbsIntState)
    st = interp.st
    st.sv = sv
    if any(a -> holds_standin_lat(st, a), arginfo.argtypes)
        fault!(st, sv, :notyet, nothing, "not yet: invoke at an open value")
        return done(Any)
    end
    return @invoke CC.abstract_invoke(interp::AbstractInterpreter, arginfo, si, sv)
end

# ------------------------------------------------------------------------- transfer function 2: the table of builtins

const FIELD_BUILTINS = Any[getfield, setfield!, isdefined, nfields, Core.sizeof, swapfield!, modifyfield!, replacefield!,
                           Core.setfieldonce!, Core.fieldtype]
const BY_METHODS = Any[Core._hasmethod, applicable]

function CC.builtin_tfunction(interp::BoundsInterp, @nospecialize(f), argtypes::Vector{Any}, sv::Union{AbsIntState,Nothing})
    st = interp.st
    if sv !== nothing && any(a -> holds_standin_lat(st, a), argtypes)
        r = builtin_table(interp, st, f, argtypes, sv)
        r === nothing || return r
    end
    return @invoke CC.builtin_tfunction(interp::AbstractInterpreter, f, argtypes, sv)
end
function builtin_table(interp, st::State, @nospecialize(f), argtypes::Vector{Any}, sv)
    if any(x -> x === f, FIELD_BUILTINS) && !isempty(argtypes)
        obj = argtypes[1]
        if standin_value(st, obj) !== nothing
            fault!(st, sv, :builtin, Core, Msg(f, " at the stand-in ", widenconst(obj), ": its fields and layout are its own"))
            return Any
        elseif standin_typeobj(st, obj) !== nothing
            # the stand-in's type object read: typed, never folded
            wide = Any[a isa Core.TypeofVararg ? a : widenconst(a) for a in argtypes]
            return @invoke CC.builtin_tfunction(interp::AbstractInterpreter, f, wide, sv)
        end
        return nothing
    elseif any(x -> x === f, BY_METHODS)
        fault!(st, sv, :bymethods, Core, Msg("a test by methods, ", f, ", at an open value"))
        return Bool
    elseif f === isa && length(argtypes) == 2
        return test_answer(st, argtypes[1], argtypes[2])
    elseif f === (===) && length(argtypes) == 2
        a, b = argtypes
        a isa Const && b isa Const && return nothing
        ga = gen_of(st, a); gb = gen_of(st, b)
        (ga !== nothing && gb !== nothing && typeintersect(ga, gb) === Union{}) && return Const(false)
        return Bool
    elseif f === (<:) && length(argtypes) == 2
        return Bool
    elseif f isa Core.IntrinsicFunction
        any(a -> standin_value(st, a) !== nothing, argtypes) &&
            fault!(st, sv, :builtin, Core, Msg(f, " at the stand-in"))
        return nothing
    end
    return nothing
end
function gen_of(st::State, @nospecialize(a))
    a isa Core.TypeofVararg && return nothing
    a isa Const && return Core.Typeof(a.val)
    t = widenconst(a)
    holds_standin(st, t) || return t
    return first(generalize(st, t))
end
function test_answer(st::State, @nospecialize(x), @nospecialize(T))
    T isa Const || return Bool
    T = T.val
    (T isa Type && !holds_standin(st, T)) || return Bool
    g = gen_of(st, x)
    g === nothing && return Bool
    g <: T && return Const(true)
    typeintersect(g, T) === Union{} && return Const(false)
    return Bool
end

# a test's branch at a stand-in: the type the bound meets the tested type at
function CC.abstract_call_builtin(interp::BoundsInterp, f::Core.Builtin, arginfo::CC.ArgInfo, sv::AbsIntState)
    st = interp.st
    (; fargs, argtypes) = arginfo
    if (f === isa || f === (===)) && length(argtypes) == 3 && fargs isa Vector{Any}
        S = standin_value(st, argtypes[2])
        if S !== nothing
            slot = CC.ssa_def_slot(fargs[2], sv)
            if slot isa Core.SlotNumber
                c = argtypes[3]
                T = f === isa ? (c isa Const ? c.val : nothing) :
                    (c isa Const && Base.issingletontype(typeof(c.val)) ? typeof(c.val) : nothing)
                if T isa Type && !holds_standin(st, T)
                    rt = f === isa ? test_answer(st, argtypes[2], c) : Bool
                    rt isa Const && return rt
                    I = typeintersect(st.bound[S], T)
                    I === Union{} && return Const(false)
                    then = isconcretetype(I) ? I :
                           (I isa DataType && isabstracttype(I) && !Base.has_free_typevars(I)) ? fresh_under!(st, I) : nothing
                    if then === nothing
                        fault!(st, sv, :notyet, Core, Msg("not yet: narrowing to ", I))
                        return Bool
                    end
                    return CC.Conditional(slot, then, S)
                end
            end
        end
    end
    return @invoke CC.abstract_call_builtin(interp::AbstractInterpreter, f, arginfo, sv)
end

# ------------------------------------------------------------------------- transfer function 3: no evaluation at a stand-in

function CC.concrete_eval_eligible(interp::BoundsInterp, @nospecialize(f), result::CC.MethodCallResult,
                                   arginfo::CC.ArgInfo, sv::AbsIntState)
    any(a -> holds_standin_lat(interp.st, a), arginfo.argtypes) && return :none
    return @invoke CC.concrete_eval_eligible(interp::AbstractInterpreter, f, result, arginfo, sv)
end

# ------------------------------------------------------------------------- transfer function 4: a refinement at a stand-in

# Julia keeps a branch's refinement only where the tested type is below the slot's type (`conditional_change`); a
# concrete stand-in has nothing below it. During a bounds check, a refinement of a stand-in to a type under its bound is
# kept. (Julia's transfer function for the interpreter, `conditional_change(interp, 𝕃ᵢ, …)`: its default is the lattice's
# rule, unchanged; this method adds the stand-in's case for the check's interpreter only.)
function narrow_ok(st::State, @nospecialize(oldtyp), @nospecialize(newtyp))
    (oldtyp isa Type && newtyp isa Type && isstandin(st, oldtyp)) || return false
    return newtyp <: st.bound[oldtyp]
end
function CC.conditional_change(interp::BoundsInterp, 𝕃ᵢ::CC.AbstractLattice, currstate::CC.VarTable,
                               condt::CC.Conditional, then_or_else::Bool)
    c = @invoke CC.conditional_change(interp::AbstractInterpreter, 𝕃ᵢ, currstate, condt, then_or_else)
    c === nothing || return c
    vtype = currstate[condt.slot]
    oldtyp = vtype.typ
    newtyp = then_or_else ? condt.thentype : condt.elsetype
    narrow_ok(interp.st, CC.ignorelimited(oldtyp), CC.ignorelimited(newtyp)) || return nothing
    if oldtyp isa CC.LimitedAccuracy
        newtyp = CC.tmerge(𝕃ᵢ, newtyp, CC.LimitedAccuracy(Union{}, oldtyp.causes))
    end
    newundef = condt.isdefined ? !then_or_else : vtype.undef
    return CC.StateUpdate(Core.SlotNumber(condt.slot), CC.VarState(newtyp, newundef), true)
end

# ------------------------------------------------------------------------------------------------------ the driver

function register!(st::State, vars)
    for v in vars
        S = v.standin
        (S isa DataType && TW.is_standin(S)) || continue
        st.bound[S] = v.kind === :open ? Any : v.bound isa Type ? v.bound : Any
    end
end
function register_all!(st::State, @nospecialize(T), d::Int = 0)
    d > 10 && return
    if T isa DataType
        TW.is_standin(T) && !haskey(st.bound, T) &&
            (st.bound[T] = (u = get(TW._UNDER_OF, T, nothing); u === nothing ? Any : u[1]))
        foreach(p -> register_all!(st, p, d + 1), T.parameters)
    elseif T isa Union
        register_all!(st, T.a, d + 1); register_all!(st, T.b, d + 1)
    end
end

# The places of a check signature typed by a trait with an open parameter (`_open_places`, a function of the argument
# types alone), kept per argument type: the seeds are made only where there is a place
const PLACES = IdDict{Any,Bool}()
function place_seeds(@nospecialize(sig))
    ps = (sig::DataType).parameters
    for i in 2:length(ps)
        p = ps[i]
        v = get(PLACES, p, nothing)
        v === nothing && (v = PLACES[p] = !isempty(TW._open_places(Tuple{Nothing,p})))
        v && return TW._place_seeds(sig, 2)
    end
    return Tuple{Any,Any}[], TW.StandInVar[]
end

# What the frames an entry reaches noted: the entry's frame, then each frame of the check's owner its code's edges reach
# (a frame inferred for an earlier entry is read from Julia's cache under the owner, with what it noted then)
function push_edges!(work::Vector{Any}, edges)
    for e in edges
        e isa Core.CodeInstance ? push!(work, CC.get_ci_mi(e)) : e isa Core.MethodInstance ? push!(work, e) : nothing
    end
end
function owned_ci(mi::Core.MethodInstance, owner)
    ci = isdefined(mi, :cache) ? mi.cache : nothing
    while ci !== nothing
        ci.owner === owner && return ci
        ci = isdefined(ci, :next) ? ci.next : nothing
    end
    return nothing
end
function reach_notes(st::State, mi, fr, owner)
    out = FrameNotes()
    seen = IdSet{Any}()
    work = Any[mi]
    fr isa CC.InferenceState && push_edges!(work, fr.edges)
    while !isempty(work)
        x = pop!(work)
        x in seen && continue
        push!(seen, x)
        nt = get(st.notes, x, nothing)
        if nt !== nothing
            append!(out.faults, nt.faults); append!(out.residuals, nt.residuals)
            append!(out.obligations, nt.obligations); append!(out.record, nt.record)
        end
        x === mi && continue
        ci = x isa Core.MethodInstance ? owned_ci(x, owner) : nothing
        ci === nothing || push_edges!(work, ci.edges)
    end
    return out
end

# the frames an entry reaches through the module's own calls and barriers, and what they noted
function collect_notes(st::State, roots::Vector{Any})
    seen = IdSet{Any}(); out = FrameNotes()
    work = copy(roots)
    while !isempty(work)
        k = pop!(work)
        k in seen && continue
        push!(seen, k)
        k isa Tuple && (push!(out.callees, k[2]); continue)
        n = get(st.notes, k, nothing)
        n === nothing && continue
        append!(out.faults, n.faults); append!(out.residuals, n.residuals)
        append!(out.obligations, n.obligations); append!(out.record, n.record)
        append!(work, n.callees)
    end
    return out
end

"""
    check_bounds(M::Module; world) -> BoundsReport

The bounds check of the module's entries (traits §14.3's entries, at their check signatures, traits §14.1), and of each of
its methods a barrier reaches. A verdict per method: `:pass`, `:refused`, or `:notyet` (refused: only constructs the
engine does not handle yet). Verdicts are kept per world.
"""
function check_bounds(M::Module; ms::Vector{Method} = TW.package_entries(M), root::Module = TW._package_root(M))
    t0 = time()
    world = Base.get_world_counter()
    C = cache_of(world)
    st = State(root, world, C.bound, IdDict{Any,Bool}(), C.gmemo, C.notes, Any[], nothing)
    base = TW._build_base()
    out = BoundsVerdict[]
    queue = Any[m for m in ms]
    checked = IdSet{Method}()
    active = CC.CLOSED_ACTIVE[]
    mq = ccall(:jl_set_membership_query_world, UInt, (UInt,), world)
    try
        while !isempty(queue)
            m = popfirst!(queue)::Method
            m in checked && continue
            push!(checked, m)
            cs = TW._served_check_signature(m, TW.check_signature(m))
            sig = cs.sig
            if sig === nothing
                push!(out, BoundsVerdict(m, nothing, :notyet,
                    [BoundsFault(:notyet, Msg("not yet: a check signature (", join(cs.unhandled, "; "), ")"), m.module, m.file, Int(m.line))],
                    BoundsFault[], Obligation[], CallRow[], nothing))
                continue
            end
            hit = get(C.verdicts, (m, sig), nothing)
            if hit !== nothing
                push!(out, hit); continue
            end
            seeds, pvars = place_seeds(sig)
            register!(st, cs.vars); register!(st, pvars); register_all!(st, sig)
            assumed = Any[Mx => X for (X, Mx) in seeds]
            cc = CC.ClosedCheck(base; package = true, hook = nothing, assumed, unopt = false, modular = true, root)
            CC.CLOSED_ACTIVE[] = cc
            for a in assumed
                CC.note_used_type!(a.first, a.second)
            end
            # one owner per world: the module's own frames are kept across entries, as Julia keeps its code; what each
            # frame noted is kept with it (the world's notes), and an entry's verdict is read from the frames it reaches
            st.notes = C.notes
            owner = get!(() -> Ref(world), OWNER, world)
            native = NativeInterpreter(world; inf_params = CC.InferenceParams(; force_enable_inference = true), closed = cc)
            # (Julia's lookups, kept per world as an inference session keeps them: one cached method table for every
            # entry of the world, whose mode, the package check's with the build's replacements of Base, is the same)
            mtv = get!(() -> CC.method_table(native), MTS, world)
            interp = BoundsInterp(native, st, BoundsMT(mtv, st), owner)
            env = ccall(:jl_type_intersection_with_env, Any, (Any, Any), sig, m.sig)::Core.SimpleVector
            mi = CC.specialize_method(m, sig, env[2]::Core.SimpleVector)
            PROGRESS[] && (println(stderr, "[bounds] ", m.name, " at ", m.file, ":", m.line, " (", round(time() - t0; digits = 1), " s)"); flush(stderr))
            nb = length(st.barrier)
            # (the entry's own frame: its notes start empty, as the frame is inferred again)
            haskey(st.notes, mi) && delete!(st.notes, mi)
            fr = nothing
            rt = try
                fr = CC.typeinf_frame(interp, mi, false)
                fr === nothing ? Any : widenconst(fr.result.result)
            catch e
                push!(get!(FrameNotes, st.notes, mi).faults,
                      BoundsFault(:notyet, Msg("not yet: the pass raised ", first(sprint(showerror, e), 200)), m.module, m.file, Int(m.line)))
                Any
            end
            # what the frames the entry reaches noted, through the code's edges
            n = reach_notes(st, mi, fr, owner)
            # rule 10: the result within the declaration
            drt = try CC.declared_function_result(Base.unwrap_unionall(sig).parameters[1], sig) catch; nothing end
            if drt !== nothing && rt !== Union{} && !(rt <: drt)
                push!(n.faults, BoundsFault(:result, Msg("returns ", rt, ", outside the declared ", drt), m.module, m.file, Int(m.line)))
            end
            v = BoundsVerdict(m, sig, verdict_of(n.faults), unique(n.faults), unique(n.residuals), n.obligations, n.record, rt)
            C.verdicts[(m, sig)] = v
            BARRIERS[v] = Method[x for x in n.callees]
            push!(out, v)
        end
    finally
        CC.CLOSED_ACTIVE[] = active
        ccall(:jl_set_membership_query_world, UInt, (UInt,), mq)
    end
    # a method reached through a barrier answers for the methods that reach it
    byk = Dict{Method,BoundsVerdict}(v.method => v for v in out)
    out2 = BoundsVerdict[]
    for v in out
        fs = copy(v.faults)
        seen = IdSet{Method}(); work = copy(get(BARRIERS, v, Method[]))
        while !isempty(work)
            bm = pop!(work)
            (bm in seen || bm === v.method) && continue
            push!(seen, bm)
            bv = get(byk, bm, nothing)
            bv === nothing && continue
            for f in bv.faults
                push!(fs, BoundsFault(f.kind, Msg(f.what, " (in ", bm.name, ", reached through a barrier)"), f.owner, f.file, f.line))
            end
            append!(work, get(BARRIERS, bv, Method[]))
        end
        push!(out2, BoundsVerdict(v.method, v.sig, verdict_of(fs), fs, v.residuals, v.obligations, v.record, v.rt))
    end
    RESIDUALS[Base.moduleroot(M)] = sum(v -> length(v.residuals), out2; init = 0)
    PASSED[Base.moduleroot(M)] = all(v -> v.verdict === :pass, out2)
    return BoundsReport(M, out2, time() - t0)
end
const BARRIERS = IdDict{BoundsVerdict,Vector{Method}}()
const MTS = Dict{UInt,Any}()
"The verdict cache emptied, and the check's code with it (a fresh owner)."
reset!() = (empty!(CACHE); empty!(OWNER); empty!(BARRIERS); empty!(MTS); nothing)
# an entry that meets a construct the engine does not handle yet is not decided: its other faults may follow from it
verdict_of(fs) = isempty(fs) ? :pass : any(f -> f.kind === :notyet, fs) ? :notyet : :refused

# the module's own method instances under the check's owner reached from `mi`, through the code's edges
function link_callees!(st::State, mi, owner)
    seen = IdSet{Any}()
    work = Any[mi]
    while !isempty(work)
        x = pop!(work)
        x in seen && continue
        push!(seen, x)
        ci = isdefined(x, :cache) ? x.cache : nothing
        while ci !== nothing
            if ci.owner === owner
                n = get!(FrameNotes, st.notes, x)
                for e in ci.edges
                    c = e isa Core.CodeInstance ? CC.get_ci_mi(e) : e
                    c isa Core.MethodInstance || continue
                    c.def isa Method && within(c.def.module, st.root) || continue
                    any(y -> y === c, n.callees) || push!(n.callees, c)
                    push!(work, c)
                end
            end
            ci = isdefined(ci, :next) ? ci.next : nothing
        end
    end
end

# The switch at a module's end: `bounds_engine!(true)` or `JULIA_TW_ENGINE=bounds`
const ENGINE = Ref(false)
const PROGRESS = Ref(get(ENV, "FTA2_PROGRESS", "") == "1")
# a line per frame and per lookup under the bound (the first 400 of each, then every 1000th): where a pass does not end
const TRACE = Ref(get(ENV, "FTA2_TRACE", "") == "1")
const TRACE_N = Dict{Symbol,Int}()
function trace(kind::Symbol, @nospecialize(x))
    n = TRACE_N[kind] = get(TRACE_N, kind, 0) + 1
    (n <= 400 || n % 1000 == 0) && (println(stderr, "[", kind, " ", n, "] ", first(string(x), 400)); flush(stderr))
    return nothing
end
bounds_engine!(on::Bool) = (ENGINE[] = on; nothing)
use_bounds() = ENGINE[] || get(ENV, "JULIA_TW_ENGINE", "") == "bounds"

struct BoundsCheckError <: Exception
    report::BoundsReport
end
function Base.showerror(io::IO, e::BoundsCheckError)
    r = e.report
    print(io, "BoundsCheckError: the bounds check of ", r.mod, " refused ", count(v -> v.verdict !== :pass, r.verdicts),
          " of ", length(r.verdicts), " methods")
    for v in r.verdicts, f in v.faults
        print(io, "\n  ", v.method.name, ": ", f.kind, ": ", f.what, " (", f.file, ":", f.line, ")")
    end
end
# The check leaves nothing in the world (traits §14.1), as the present check does (`_outside_the_image`,
# `_drop_standin_code!`): while a package's image is written, the check's code is not recorded for the image, and at the
# check's end every code instance under the check's owners is ended and taken out of its instance's cache, with any code
# at a stand-in a reading left (one walk over the methods for both). The verdict cache reads its frames from those code
# instances, so it goes with them.
function drop_code!()
    owners = IdSet{Any}(values(OWNER))
    world = Base.get_world_counter()
    n = 0
    Base.visit(Core.methodtable) do m
        m isa Method || return
        for mi in Base.specializations(m)
            (mi isa Core.MethodInstance && isdefined(mi, :cache)) || continue
            ci = mi.cache
            drop = nothing
            standin = CC.has_standin(mi.specTypes)
            while ci isa Core.CodeInstance
                if ci.owner in owners || (standin && !(ci.owner isa CC.ClosedCheck))
                    drop === nothing && (drop = Core.CodeInstance[])
                    push!(drop, ci)
                end
                ci = isdefined(ci, :next) ? ci.next : nothing
            end
            drop === nothing && continue
            for c in drop
                CC.closed_end_code!(c, world); CC.closed_unlink_code!(c); n += 1
            end
        end
    end
    reset!()
    return n
end

# (a measurement's knob, X-5: where `JULIA_TW_PACKAGE_CHECK` is set, a line with the check's time and Julia's compile time
# in it, as the present check prints; `JULIA_TW_TRACE_COMPILE=1` prints each method Julia compiles during the check, with
# its time, as `@trace_compile` does)
function check_at_end(M::Module, mode::Int)
    knob = haskey(ENV, "JULIA_TW_PACKAGE_CHECK")
    trace = get(ENV, "JULIA_TW_TRACE_COMPILE", "") == "1"
    knob && Base.cumulative_compile_timing(true)
    c0 = knob ? Base.cumulative_compile_time_ns() : (UInt64(0), UInt64(0))
    t0 = time()
    trace && ccall(:jl_force_trace_compile_timing_enable, Cvoid, ())
    r = try
        TW._outside_the_image(() -> check_bounds(M))
    finally
        trace && ccall(:jl_force_trace_compile_timing_disable, Cvoid, ())
    end
    t1 = time()
    ccall(:jl_generating_output, Cint, ()) == 0 || drop_code!()
    if knob
        c1 = Base.cumulative_compile_time_ns()
        Base.cumulative_compile_timing(false)
        println(stderr, "[package check] (bounds) ", M, ": ", length(r.verdicts), " methods in ", round(t1 - t0; digits = 2),
                " s, of which compiling ", round((c1[1] - c0[1]) / 1e9; digits = 2), " s (recompiling ",
                round((c1[2] - c0[2]) / 1e9; digits = 2), " s); the drop ", round(time() - t1; digits = 2), " s")
    end
    passes(r) && return nothing
    mode == 2 && throw(BoundsCheckError(r))
    @warn sprint(showerror, BoundsCheckError(r))
    return nothing
end

end # module Bounds

using .Bounds: check_bounds, bounds_engine!, BoundsReport, BoundsVerdict, BoundsCheckError
export check_bounds, bounds_engine!, BoundsReport, BoundsCheckError
