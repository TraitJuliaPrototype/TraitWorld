# The bounds check (the architecture moves, move 2; the design `writeup/plans/2026-12-19-fta2-bounds-check.md`): a
# package's method checked by one typing pass of its body at its check signature, with the stand-ins made opaque by the
# transfer functions (form A, E-645). It is the one check of a fully typed module: at its end, at a later edit, and where it is asked for
# (`check_bounds(M)`, `check_fully_typed(M)`).
#
# The pass reads only the module's own code. Its rules at a call:
# - an operation, or a declared function: typed by the contract or the declaration; the callee is never read;
# - the module's own function: read; at an open value, every method that may take the call for some type under the
#   bound, each arm at the stand-ins substituted by what its signature asks (a concrete type, or a fresh stand-in per
#   variable under an abstract type); at an argument neither open nor concrete, settled (one covering method per split);
# - another owner's undeclared function at concrete types: an obligation on that owner's code (signature and caller),
#   typed by Julia's own inference of the call at what the caller knows, its types and its constants (`julia_known`),
#   never read by the check; where Julia types it `Union{}`, the raise rule
#   (a `MethodError` a fault, a raise on purpose none);
# - another owner's undeclared function at an open value: rule 14's residual where it is Julia's or the library's (typed
#   at the bound by Julia's own inference: nothing is inferred at a stand-in), a fault where it is another package's;
# - a builtin at an argument that holds a stand-in: by a table only (default deny: uniform at every type, a type test
#   answered at the generalization, or refused); nothing is evaluated at a stand-in; a test's branch narrows a stand-in.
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
starts(m::Msg, s::String) = startswith(first(m.parts), s)
starts(m::String, s::String) = startswith(m, s)
says(m::Msg, s::String) = any(p -> p isa Msg ? says(p, s) : p === s, m.parts)
says(m::String, s::String) = m === s
"An obligation on another owner's code: the call's signature, at concrete types, and the method that makes it."
struct Obligation
    sig::Any
    caller::Method
end
"A row of the record: a call in the module's own code, what settled it (`kind`), its signature."
struct CallRow
    method::Method
    pc::Int
    kind::Symbol      # :operation, :declared, :own, :own_split, :library, :obligation, :store, :residual, :fault, :notyet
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
    read::Vector{Method}      # the module's own methods whose frames the entry's pass read (an obligation's discharge)
    rests::Vector{Any}        # what it rests on, for a kept verdict: its frames, by their instances (each frame's `reads`),
                              # and what was asked for it outside a frame (`Ask`)
end
"`check_bounds(M)`: the verdict of each entry (a method behind a function barrier is read at the box in its caller's pass)."
struct BoundsReport
    mod::Module
    verdicts::Vector{BoundsVerdict}
    seconds::Float64
    surface::Vector{Any}        # at a module's end, the faults of its surface (rules 5, 6, 8 and 12: `surface_faults`)
end
passes(r::BoundsReport) = isempty(r.surface) && all(v -> v.verdict === :pass, r.verdicts)

# ------------------------------------------------------------------------------------------------------ the state

# What the pass noted in one frame (a method instance, or its inference at constants: `frame_key`): kept across checks in the
# same world (the verdict cache)
mutable struct FrameNotes
    faults::Vector{BoundsFault}
    residuals::Vector{BoundsFault}
    obligations::Vector{Obligation}
    record::Vector{CallRow}
    reads::Vector{Any}              # what the frame's typing read: Julia's edges of each inference of it (a `svec`), what the
                                    # engine asked of its own (`Ask`), a memo's reads (a `Vector{Any}`)
    consts::Vector{Tuple{Int,CC.InferenceResult}}   # the inferences at constants its calls rest on, by statement
    linked::Vector{Any}             # the code its verdict rests on that its own edges do not name (`link!`)
    lacks::Vector{Tuple{Any,Bool}}  # in Julia's code read: the calls that some type under the bound has no method for, and whether none has (`lack!`)
    beyond::Vector{Tuple{Any,Bool}} # those of the code its calls run, and whether each run of the frame with the call ends there (`note_lacks!`)
end
FrameNotes() = FrameNotes(BoundsFault[], BoundsFault[], Obligation[], CallRow[], Any[], Tuple{Int,CC.InferenceResult}[], Any[], Tuple{Any,Bool}[], Tuple{Any,Bool}[])
# A question whose answer a verdict rests on, and which Julia's edges do not hold: the engine's own lookups (`:lookup`: the
# signature, the mode), results of Julia's it asked for (`:julia`: the call; `:known`: at its constants), tests of types that name an open set
# (`:subtype`, `:meet`: the two types), what it asked of another package's check (`:passed`, `:checked`, `:discharged`, `:residuals`),
# and the types an operation's method is read at (`:signature`); in a kept verdict also Julia's code (`:code`),
# a global (`:global`) and the method an `invoke` runs (`:invoke`). `answer_of` answers each.
struct Ask
    kind::Symbol
    a::Any
    b::Any
end
Ask(kind::Symbol, @nospecialize(a)) = Ask(kind, a, nothing)

# The tables of one world (the review of the new engine, B): every table that holds a stand-in or reads one is kept per
# world, with the verdicts, so that nothing a check in one world made is read in another
struct WorldTables
    verdicts::Dict{Tuple{Method,Any},BoundsVerdict}     # (method, signature) => its verdict
    bound::IdDict{Any,Any}                              # stand-in => its bound
    gmemo::IdDict{Any,Any}
    generalized::IdDict{Any,Tuple{Any,Any,Bool}}        # a call's type => its generalization and the lookup's mode
    narrowed::IdDict{Any,Tuple{Any,Any,Vector{Any}}} # (call type, method) => the arms, or why it is not yet; its reads
    fresh::Dict{Tuple{Any,Any},Any}                     # (a variable's stand-in, the type it is narrowed to) => the fresh stand-in
    places::IdDict{Any,Bool}                            # an argument type => whether it has a place of an open parameter
    reads::IdDict{Any,Vector{Any}}                      # a frame => what its calls' information names past Julia's edges
    placed::IdSet{Any}                                  # the fresh stand-ins a settled own call read its abstract places at
    known::IdDict{Any,Vector{Any}}                      # another owner's call => its results at what a caller knows (`KnownRow`)
    given::IdDict{Any,Tuple{Vector{Any},Vector{Any}}}   # a type => the code it gives a call (`given_code`); its reads
    entries::IdDict{Any,IdSet{Any}}                     # the checked package's root => its entries (`read_here`)
    ahead::IdDict{Any,Any}                              # a call on another owner's code => whether it builds (`Answer`)
    arms::IdSet{Any}                                    # Julia's methods read at types that hold no stand-in (`read_call`)
    members::IdDict{Any,Vector{Tuple{Any,Method}}}      # a type => the traits it is a member of (`memberships`)
    lacking::IdDict{Any,Bool}                           # a call's generalization => whether some type there has no method (`lacks_at`)
    stated::IdDict{Any,Nothing}                         # and those whose code, read, calls nothing that some type has no method for
end
WorldTables() = WorldTables(Dict{Tuple{Method,Any},BoundsVerdict}(), IdDict{Any,Any}(),
                            IdDict{Any,Any}(), IdDict{Any,Tuple{Any,Any,Bool}}(), IdDict{Any,Tuple{Any,Any,Vector{Any}}}(),
                            Dict{Tuple{Any,Any},Any}(), IdDict{Any,Bool}(), IdDict{Any,Vector{Any}}(), IdSet{Any}(), IdDict{Any,Vector{Any}}(),
                            IdDict{Any,Tuple{Vector{Any},Vector{Any}}}(), IdDict{Any,IdSet{Any}}(), IdDict{Any,Any}(), IdSet{Any}(), IdDict{Any,Vector{Tuple{Any,Method}}}(), IdDict{Any,Bool}(), IdDict{Any,Nothing}())

mutable struct State
    root::Module
    world::UInt
    bound::IdDict{Any,Any}          # stand-in => its bound
    memo::IdDict{Any,Bool}          # a type => whether it holds a stand-in
    gmemo::IdDict{Any,Any}          # a call's type => the lookup under the bound (keyed by the type's identity)
    notes::IdDict{Any,FrameNotes}   # a frame (`frame_key`) => what it noted
    tabs::WorldTables               # the world's tables
    sv::Any
    marks::IdDict{Any,Dict{Int,Symbol}}   # a frame => its statements typed by a rule of the engine, by the rule (the tripwire)
    allow_inner::Bool               # a declared call or the library's machinery: Julia's lookup at the call (`findall`)
    claim::Any                      # the frame whose statement's outermost call has not reached the entry yet
    claim_pc::Int
    marking::Bool                   # the rule in progress answers a statement's outermost call (its marks count)
    table_hits::Int                 # the table of builtins' answers (a builtin's call answered by the table)
    views::IdDict{Any,Dict{Int,Vector{Any}}}  # a frame => the types the entry read at each statement it marked `:nostandin`
    tmemo::IdDict{Any,Bool}         # the tripwire's own memo: a type => whether its walk found a stand-in
    pass::Vector{Any}               # the frames the entry's pass inferred (`finishinfer!`), for the verdict
    cands::Vector{Any}              # the frames an operation's split in the pass names (its candidates' edges)
    sink::Union{Nothing,Vector{Any}}  # where the reads go: a memo's own list while it is made; else the frame's (`st.sv`)
    loose::Vector{Any}              # the reads of the entry made for no frame
    mod::Module                     # the module checked
    ms::IdSet{Any}                  # the entries this check reads
    limited::IdSet{Any}             # the frames whose call in progress is of types that grow, read at wider ones
    invoked::Any                    # the one method an `invoke` of the module's own function runs, while it is looked up
    reading::Any                    # the type of Julia's function whose call is read under the bound (`read_call`), or `nothing`
    clean::IdSet{Any}               # the frames that note no fault, nor any they reach (`first_fault`)
    whole::IdSet{Any}               # and whose calls all have methods (`lacks_of`)
    nested::IdSet{Any}              # the module's methods another owner's code runs, read now (`read_own!`)
    interp::Any                     # the entry's interpreter
    kinds::IdDict{Method,Symbol}    # a method => whose code it is (`kind_of`)
    unsaid::Bool                    # the next call is asked without `by_items`, which could not say it (rows.jl)
end
State(root, world, bound, memo, gmemo, notes, tabs, sv) =
    State(root, world, bound, memo, gmemo, notes, tabs, sv, IdDict{Any,Dict{Int,Symbol}}(), false, nothing, 0, false, 0,
          IdDict{Any,Dict{Int,Vector{Any}}}(), IdDict{Any,Bool}(), Any[], Any[], nothing, Any[], root, IdSet{Any}(), IdSet{Any}(), nothing, nothing, IdSet{Any}(), IdSet{Any}(), IdSet{Any}(), nothing, IdDict{Method,Symbol}(), false)

# What a verdict rests on is noted where it is asked, never read off the kinds of calls: each of the engine's own
# questions goes through one of these (`ask_lookup`, `ask_below`, `ask_meet`, `julia_rtx`, `julia_known`, `raise_kind`, `asked!`), and each frame it
# infers leaves Julia's edges (`note_edges!`). (`st.sv`: the frame a question is asked for.)
reads_of(st::State) = st.sink !== nothing ? st.sink::Vector{Any} : st.sv === nothing ? st.loose : frame_notes(st, st.sv).reads
asked!(st::State, kind::Symbol, @nospecialize(a), @nospecialize(b) = nothing) = (push!(reads_of(st), Ask(kind, a, b)); nothing)
# which of a function's declared signatures, or of its contract's, hold a call: each argument's membership in what the
# signature states of it (an argument at a stand-in, its generalization's)
function ask_declared!(st::State, @nospecialize(ft), @nospecialize(atype))
    es = Any[]
    ps = (Base.unwrap_unionall(atype)::DataType).parameters
    for i in 2:length(ps)
        p = ps[i]
        p isa Core.TypeofVararg && break
        X = CC.standin_set(CC.marked_self(p))
        CC.operation_entries!(es, ft, X === nothing ? p : X, 0)
    end
    sigs = Any[(e::Core.SimpleVector)[2] for e in es]
    tn = CC.declared_typename(ft)
    tn !== nothing && isdefined(tn, :declared) && append!(sigs, Any[(e::Core.SimpleVector)[1] for e in tn.declared::Core.SimpleVector])
    for S in sigs
        us = (Base.unwrap_unionall(S)::DataType).parameters
        for i in 2:min(length(ps), length(us))
            (us[i] isa Core.TypeofVararg || ps[i] isa Core.TypeofVararg) && break
            B = Base.rewrap_unionall(us[i], S)
            has_open(B) && ask_below(st, first(generalize(st, Base.rewrap_unionall(ps[i], atype))), B)
        end
    end
    return nothing
end
# a memo's value with what was read to make it, noted at each use: `f` returns the value
function noting(f, st::State)
    prev = st.sink
    R = st.sink = Any[]
    try return f(), R finally st.sink = prev end
end
ask_lookup(st::State, @nospecialize(sig), lim::Int; couldmode::Bool = false) =
    (asked!(st, :lookup, sig, couldmode); lookup(sig, lim, st.world; couldmode))
# a test of two types: a membership may change its answer where one of them names an open set (no edge of Julia's: the test
# is the engine's own)
function ask_below(st::State, @nospecialize(a), @nospecialize(b))
    a === b && return true
    (has_open(a) || has_open(b)) && asked!(st, :subtype, a, b)
    return a <: b
end
function ask_meet(st::State, @nospecialize(a), @nospecialize(b))
    (has_open(a) || has_open(b)) && asked!(st, :meet, a, b)
    return typeintersect(a, b)
end

# The verdict cache: per world, the frames' notes, the entries' verdicts and every table that holds a stand-in.
# The check's code (its cache owner) and its frames' notes are kept per world and per package checked (finding 345's
# reading): a frame's faults are noted where it is the checked package's own code (`own_frame`, by the root), so a frame
# another package's check inferred in the same world (several packages' edits checked at one method's definition,
# `check_edit`) holds no notes of this package's, and is inferred again under this package's owner.
const CACHE = Dict{UInt,WorldTables}()
const OWNER = Dict{Tuple{UInt,Module},Any}()
const NOTES = Dict{Tuple{UInt,Module},IdDict{Any,FrameNotes}}()
cache_of(world::UInt) = get!(WorldTables, CACHE, world)
notes_of(world::UInt, root::Module) = get!(IdDict{Any,FrameNotes}, NOTES, (world, root))
owner_of(world::UInt, root::Module) = get!(() -> Ref(world), OWNER, (world, root))

# a stand-in of the library's the world's tables do not hold yet (made by another check, or another world's): registered
# with its bound, so that no stand-in is ever read as a type of its own
function isstandin(st::State, @nospecialize(T))
    (T isa DataType && holding(T) == HELD) || return false        # (nearly none has one: the runtime's answer first)
    haskey(st.bound, T) && return true
    T.name === TW._OPAQUE_NAME && !(T.parameters[1] isa Int) && (st.bound[T] = Any; return true)
    TW.is_standin(T) || return false
    u = get(TW._UNDER_OF, T, nothing)
    st.bound[T] = u === nothing ? Any : u[1]
    return true
end
# the runtime's walk of a type: `NONE`, `HELD`, or `UNDECIDED` where the type has a parameter that is a value with objects in it
holding(@nospecialize(T)) = ccall(:jl_holds_standin, Cint, (Any, Cint), T, 0) % UInt8
# Whether a type, a lattice element or a constant holds a stand-in anywhere (the entry's predicate, default deny; open
# issue 339): read in full, a constant's fields and elements included, with no cut-off that answers "none". Three
# answers: `NONE` (read in full: no stand-in), `HELD`, `UNDECIDED` (a limit reached: a type or a value nested deeper than
# `CUT`, more than `BUDGET` objects in one constant, an object the predicate cannot read), read as "holds" by every rule;
# the memo keeps only what was read in full. `UNDECIDED_N` counts the undecided answers (0 on the corpus and the cores).
const NONE = 0x00
const HELD = 0x01
const UNDECIDED = 0x02
const CUT = 256
const BUDGET = 100_000
const UNDECIDED_N = Ref(0)
@inline _or(a::UInt8, b::UInt8) = a === HELD || b === HELD ? HELD : a === UNDECIDED || b === UNDECIDED ? UNDECIDED : NONE
undecided() = (UNDECIDED_N[] += 1; UNDECIDED)
holds_standin(st::State, @nospecialize(T)) = _holds_type(st, T, 0) !== NONE
function _holds_type(st::State, @nospecialize(T), depth::Int)
    r = holding(T)
    r === UNDECIDED || return r
    depth > CUT && return undecided()
    if T isa TypeVar
        r = _holds_type(st, T.ub, depth + 1)
        r === HELD && return r
        return _or(r, _holds_type(st, T.lb, depth + 1))
    elseif T isa Core.TypeofVararg
        r = isdefined(T, :T) ? _holds_type(st, T.T, depth + 1) : NONE
        r === HELD && return r
        return isdefined(T, :N) ? _or(r, _holds_type(st, T.N, depth + 1)) : r
    elseif !(T isa Type)
        # a type's parameter that is a value (a tuple of types, a symbol, a bits value): read as a constant
        return _holds_value(st, T, depth + 1)
    end
    # (two stand-ins joined by Julia's lattice, `Opaque` at no number: no type of its own, and not `Any` either)
    T isa DataType && T.name === TW._OPAQUE_NAME && return HELD
    isstandin(st, T) && return HELD
    m = get(st.memo, T, nothing)
    m === nothing || return m ? HELD : NONE
    r = NONE
    if T isa Union
        for x in Base.uniontypes(T)           # (a union's members side by side: no depth per member)
            r = _or(r, _holds_type(st, x, depth + 1))
            r === HELD && break
        end
    elseif T isa UnionAll
        r = _holds_type(st, T.var, depth + 1)
        r === HELD || (r = _or(r, _holds_type(st, T.body, depth + 1)))
    elseif T isa DataType
        for p in T.parameters
            r = _or(r, _holds_type(st, p, depth + 1))
            r === HELD && break
        end
    end
    r === UNDECIDED || (st.memo[T] = r === HELD)
    return r
end
# a lattice element: as a type, inside a constant, a `PartialStruct`'s fields, a branch's types, a `Type{…}`, a
# `UnionAll`'s body or bounds, a closure's environment; an element of a kind the predicate does not know: undecided
holds(st::State, @nospecialize(a)) = _holds_lat(st, a, 0) !== NONE
function _holds_lat(st::State, @nospecialize(a), d::Int)
    d > CUT && return undecided()
    (a isa Type || a isa TypeVar || a isa Core.TypeofVararg) && return _holds_type(st, a, d)
    a isa Const && return _holds_value(st, a.val, d + 1)
    if a isa CC.PartialStruct
        r = _holds_type(st, a.typ, d + 1)
        for f in a.fields
            r === HELD && return r
            r = _or(r, _holds_lat(st, f, d + 1))
        end
        return r
    end
    (a isa CC.Conditional || a isa CC.InterConditional) &&
        return _or(_holds_lat(st, a.thentype, d + 1), _holds_lat(st, a.elsetype, d + 1))
    a isa CC.LimitedAccuracy && return _holds_lat(st, a.typ, d + 1)
    a isa CC.PartialOpaque && return _or(_holds_type(st, a.typ, d + 1), _holds_lat(st, a.env, d + 1))
    a isa CC.PartialTypeVar && return _holds_type(st, a.tv, d + 1)
    (a isa CC.MustAlias || a isa CC.InterMustAlias) &&
        return _or(_holds_lat(st, a.fldtyp, d + 1), _holds_lat(st, a.vartyp, d + 1))
    return undecided()
end
# a constant: its type, and every object it reaches (a struct's fields, an array's or a `svec`'s elements, a tuple's), with
# no length cut-off; a cycle is read once. A bits value, a string, a symbol hold no type object; a module's bindings hold
# no stand-in (a stand-in is made with no binding); a type's name and a method were made before the check (their caches,
# which a check's code fills, are no value the code computes with). Any other object with no fields to read: undecided.
function holds_val(st::State, @nospecialize(v))
    return _holds_value(st, v, 0) !== NONE
end
_bare(@nospecialize(x)) = x isa Symbol || x isa String || x isa Module || x isa Core.TypeName || x isa Method ||
    x isa Core.MethodTable
function _holds_value(st::State, @nospecialize(v), depth::Int)
    (v isa Type || v isa TypeVar || v isa Core.TypeofVararg) && return _holds_type(st, v, depth)
    r = _holds_type(st, typeof(v), depth + 1)
    (r === HELD || isbits(v) || _bare(v)) && return r
    seen = IdSet{Any}()
    work = Any[v]
    n = 0
    while !isempty(work)
        x = pop!(work)
        (n += 1) > BUDGET && return undecided()
        if x isa Type || x isa TypeVar || x isa Core.TypeofVararg
            r = _or(r, _holds_type(st, x, depth + 1))
            r === HELD && return r
            continue
        end
        x === v || (r = _or(r, _holds_type(st, typeof(x), depth + 1)); r === HELD && return r)
        (isbits(x) || _bare(x)) && continue
        x in seen && continue
        push!(seen, x)
        if x isa Core.SimpleVector
            for i in 1:length(x)
                isassigned(x, i) && push!(work, x[i])
            end
        elseif x isa GenericMemory
            T = eltype(x)
            (isbitstype(T) || Base.isbitsunion(T)) && continue
            for i in 1:length(x)
                isassigned(x, i) && push!(work, x[i])
            end
        elseif x isa Array
            T = eltype(x)
            (isbitstype(T) || Base.isbitsunion(T)) && continue
            for i in eachindex(x)
                isassigned(x, i) && push!(work, x[i])
            end
        else
            nf = nfields(x)
            nf == 0 && return undecided()    # (an object with no fields to read and not bits: not read)
            for i in 1:nf
                isdefined(x, i) && push!(work, getfield(x, i))
            end
        end
    end
    return r
end
holds_standin_lat(st::State, @nospecialize(a)) = holds(st, a)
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
# (Julia's own code is read so where a module of Julia's is asked too, rule 10's judge at `LinearAlgebra`'s methods)
package_method(st::State, m::Method) = within(m.module, st.root) && !is_julias(m.module)
own_frame(st::State, sv) = kind_of(st, frame_method(sv)) === :own
# whose code a method is: the checked package's, Julia's (none of the library's), or another's
kind_of(st::State, m) = m isa Method ? get!(st.kinds, m) do
    within(m.module, st.root) && !is_kept_forwarding(m) ? :own : is_julias(m.module) && !within(m.module, TW) ? :julias : :other
end::Symbol : :none
# (the library's forwarding method of a box, which `@trait` puts in the module: its call at the member is the box's, by design)
is_kept_forwarding(m::Method) = TW._is_kept_forwarding(m)
# a frame the engine reads: the module's own, or another's read at a stand-in (the library's machinery):
# the engine's rules hold in each, and each notes its faults
engine_frame(st::State, sv) = own_frame(st, sv) || read_at_open(st, sv)
read_at_open(st::State, sv) = (mi = CC.frame_instance(sv); holds_standin(st, mi.specTypes) || mi in st.tabs.arms)
# the module's own code, or Julia's code read as if it were (`read_call`): what a call in it runs is asked in the same way
code_frame(st::State, sv) = own_frame(st, sv) || julia_frame(st, sv)
julia_frame(st::State, sv) = kind_of(st, frame_method(sv)) === :julias && read_at_open(st, sv)
# The tripwire's marks: the statement in progress typed by a rule of the engine (`rule`); `:nostandin` where the entry saw
# no stand-in among its types (Julia's answer, which reads none). A call's mark counts only where the rule answers the
# statement's outermost call (`st.marking`, set by the entry for the first call a statement's evaluation makes): a call
# made inside another's answer (an iteration of `_apply_iterate`, the call `return_type` infers) marks nothing, so that
# the outermost call's own answer is what the tripwire reads. An expression's rule marks its statement (`mark_stmt!`).
mark!(st::State, sv, rule::Symbol) = st.marking ? mark_stmt!(st, sv, rule) : nothing
function mark_stmt!(st::State, sv, rule::Symbol)
    sv isa CC.InferenceState || return nothing
    d = get!(() -> Dict{Int,Symbol}(), st.marks, sv)
    pc = sv.currpc
    (rule === :nostandin && haskey(d, pc)) || (d[pc] = rule)
    return nothing
end
# `:nostandin`, with the types the entry read (the tripwire reads them again with its own predicate, open issue 341)
function mark_none!(st::State, sv, ts::Vector{Any}; stmt::Bool = false)
    (stmt || st.marking) && sv isa CC.InferenceState || return nothing
    d = get!(() -> Dict{Int,Symbol}(), st.marks, sv)
    pc = sv.currpc
    haskey(d, pc) && return nothing
    d[pc] = :nostandin
    get!(() -> Dict{Int,Vector{Any}}(), st.views, sv)[pc] = copy(ts)
    return nothing
end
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
const JULIAS = IdDict{Module,Bool}()    # a module => whether it is Julia's, or the library's (its root's path is read once)
is_julias(m) = m isa Module && get!(() -> within(m, Base) || within(m, Core) || within(m, TW) || _is_stdlib(m), JULIAS, m)::Bool
_is_stdlib(m::Module) = (r = Base.moduleroot(m); p = pathof(r); p !== nothing && startswith(p, Sys.STDLIB))

# a set's value, the wrapper, or the box: a value the program's build branches over the members at (the function barrier)
function known_by_set(st::State, @nospecialize(a))
    a isa Core.TypeofVararg && return false
    t = widenconst(a)
    # (a type itself, `Type{X}`, is one value and no member of `X`)
    (holds_standin(st, t) || (t isa DataType && t.name === Type.body.name)) && return false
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
# A frame's notes: a method's inference at constants has its own, apart from its inference at the types and at other
# constants, so that what one caller's constants found is not another's, and an entry's own check ends none of them. A
# caller names the inference it used (`const_prop_call`: Julia's edge names the instance only).
frame_key(sv) = sv isa CC.InferenceState && sv.result.overridden_by_const !== nothing ? sv.result : CC.frame_instance(sv)
frame_notes(st::State, sv) = get!(FrameNotes, st.notes, frame_key(sv))
function fault!(st::State, sv, kind::Symbol, @nospecialize(owner), what; residual::Bool = false)
    sv === nothing && return nothing
    engine_frame(st, sv) || return nothing      # (another owner's code is never read at a stand-in)
    residual && julia_frame(st, sv) && return nothing       # (what Julia's code read rests on is said at the call of it)
    n = frame_notes(st, sv)
    file, line = place(sv)
    f = BoundsFault(kind, what isa Msg ? what : Msg(what), owner, Symbol(file), line)
    v = residual ? n.residuals : n.faults
    any(x -> x.kind === f.kind && x.what == f.what && x.line == f.line, v) || push!(v, f)
    return nothing
end
function row!(st::State, sv, kind::Symbol, @nospecialize(sig))
    (sv === nothing || !code_frame(st, sv)) && return nothing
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
# the result of a call of Julia's that no method of the session takes and a replacement of the build does, else `nothing`
# (`lookup` asks the session's methods alone)
function replaced_result(interp::BoundsInterp, st::State, @nospecialize(sig); alone::Bool = false)       # (`alone`: by a replacement, not by Julia's method)
    r = CC.findall(sig, interp.mt.inner; limit = 1)
    (r === nothing || length(r.matches) != 1 || !(r.matches[1]::Core.MethodMatch).fully_covers) && return nothing
    alone && !isdefined((r.matches[1]::Core.MethodMatch).method, :external_mt) && return nothing
    mi = CC.specialize_method(r.matches[1]::Core.MethodMatch)
    return Base.invoke_in_typeinf_world(CC.typeinf_type, NativeInterpreter(st.world), mi)
end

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
# A lookup's edge where its signature names an open set: an insertion looks for the edges it meets by the members there are
# now, and a type may join later (`Vector{H}` before `H` is a member). So the edge is at each open set as any type.
function sets_widened(@nospecialize(T))
    has_open(T) || return T
    T isa Union && return Union{Any[sets_widened(x) for x in Base.uniontypes(T)]...}
    T isa Core.TypeofVararg && return isdefined(T, :N) ? Vararg{sets_widened(T.T), T.N} : Vararg{sets_widened(T.T)}
    if T isa UnionAll
        v = TypeVar(T.var.name, sets_widened(T.var.ub))
        return UnionAll(v, sets_widened(T{v}))
    end
    T isa DataType || return T
    T.name === Tuple.name && return Tuple{Any[sets_widened(x) for x in T.parameters]...}
    return TW.istrait(T) ? Any : T
end
function validity(@nospecialize(sig), ms, world::UInt)
    sig = sets_widened(sig)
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

# each stand-in replaced by one type variable under its bound, the same variable at each of its places. The generalization
# never keeps a stand-in (open issue 339): a part it cannot rewrite (a value parameter that holds one, a variable's bound
# that holds one, a type past `CUT`) is replaced by a fresh variable under `Any`, which widens, never narrows.
mutable struct CutVar end    # (a key of its own per variable the generalization makes at a limit)
function generalize(st::State, @nospecialize(T))
    vars = IdDict{Any,TypeVar}()
    out = _gen(st, T, vars, 0)
    # (a variable's bound may name another, made before it: that one is bound outside)
    for v in sort!(collect(TypeVar, values(vars)); by = v -> parse(Int, SubString(string(v.name), 3)), rev = true)
        out = UnionAll(v, out)
    end
    return out, vars
end
# a stand-in's bound as the types under it have it: another stand-in in it is its variable
function bound_of(st::State, @nospecialize(S))
    B = st.bound[S]
    return holds_standin(st, B) ? first(generalize(st, B)) : B
end
_cutvar(vars) = (v = TypeVar(Symbol("_C", length(vars) + 1), Any); vars[CutVar()] = v; v)
function _gen(st::State, @nospecialize(T), vars, depth)
    if T isa Type && isstandin(st, T)
        haskey(vars, T) && return vars[T]
        B = _gen(st, st.bound[T], vars, depth + 1)
        return vars[T] = TypeVar(Symbol("_S", length(vars) + 1), B)
    end
    holds_standin(st, T) || return T
    depth > CUT && return _cutvar(vars)
    if T isa Union
        return Union{Any[_gen(st, x, vars, depth + 1) for x in Base.uniontypes(T)]...}
    elseif T isa Core.TypeofVararg
        isdefined(T, :N) && holds_standin(st, T.N) && return _cutvar(vars)
        return isdefined(T, :N) ? Vararg{_gen(st, T.T, vars, depth + 1), T.N} : Vararg{_gen(st, T.T, vars, depth + 1)}
    elseif T isa UnionAll
        holds_standin(st, T.var.lb) && return _cutvar(vars)
        # (`NamedTuple{(:n,), <:Tuple{Union{Nothing, S}}}`, a keyword's value: its variable under the bound generalized)
        if holds_standin(st, T.var.ub)
            w = TypeVar(T.var.name, _gen(st, T.var.ub, vars, depth + 1))
            return UnionAll(w, _gen(st, T{w}, vars, depth + 1))
        end
        return UnionAll(T.var, _gen(st, T.body, vars, depth + 1))
    elseif T isa DataType
        ps = Any[_gen(st, p, vars, depth + 1) for p in T.parameters]
        return try T.name.wrapper{ps...} catch; _cutvar(vars) end
    end
    return _cutvar(vars)
end
# the methods that may take a call for some type under the bound (`nothing`: too many)
# (the generalized type per call type, kept in the world's tables: a stand-in's bound is its own; the lookup is kept as
# `lookup` keeps it)
generalized(st::State, @nospecialize(sig)) = get!(st.tabs.generalized, sig) do
    gen, vars = generalize(st, sig)
    (gen, vars, any(v -> has_open(v.ub), values(vars)))
end
function under_bound(st::State, @nospecialize(sig))
    gen, vars, cm = generalized(st, sig)
    G = ask_lookup(st, gen, 60; couldmode = cm)
    # (a method that answers for itself is none of the call's; a plain module's, which nothing holds, is found here)
    if G isa Vector
        aside = Int[]
        for (i, x) in enumerate(G)
            x isa Core.MethodMatch && TW._module_mode(x.method.module) != 0 && answers_for_itself(st, sig, x.method, x.method.sig) && push!(aside, i)
        end
        isempty(aside) || (G = deleteat!(copy(G), aside))
    end
    return (gen, vars, G)
end
covers_bound(ms) = ms isa Vector && any(mm -> mm isa Core.MethodMatch && mm.fully_covers, ms)
ambiguous(ms) = ms isa Vector && !isempty(ms) && ms[1] === AMBIGUOUS
matches(ms) = ms isa Vector ? Any[x for x in ms if x isa Core.MethodMatch] : ms

# A place in another: one type at any depth. (A tuple of tuples is a type per depth: code compiled for each, and at a depth that `TW._at_standin`
# does not read a signature is taken for one at a stand-in, whose code `drop_code!` ends with its callers.)
struct Inside; of::Any; at::Any; end
# A variable's stand-in narrowed to a type `I` under its bound (a test's branch, an assertion, an arm of the split): `I`
# itself where concrete; a fresh stand-in under `I` where `I` is an abstract type, one per variable and type (one per
# narrowing would make the pass at a recursive call never end; one per type alone would make two variables one); else
# nothing (not yet). The fresh stand-in's bound is `I`, registered in the world's tables.
# An abstract type with variables (`AbstractVector`, `AbstractArray{T,1} where T`) is first made a type without them,
# each variable a fresh stand-in under its bound, kept with the narrowing; so is a struct's family (`Wrap{T} where T`). The
# number of a tuple's elements stays open, as an entry's does.
# (A fresh stand-in's number is its place's, in every world of the process: what a check asked at it holds for the next.)
const NUMBERS = Dict{Tuple{Any,Any},Int}()
fresh_number(key, @nospecialize(T)) = get!(() -> (n = TW._fresh_number(); LEVELS[n] = levels_of(key); n), NUMBERS, (key, T))
# **The stand-ins of a call's abstract places are named by the place and a level, not by the call** (finding 1090): the level is the least that no
# stand-in of the call has, in its types or in their bounds. So they are other types than any the call gives beside them, which is all that
# the code called can tell; and a recursion that passes one of them on, `f(b, n.next)` in `f(a, b)`, comes to a call it is in. Named by the call,
# whose types hold the last one, each turn had one of its own, and the inference ended only where a stored answer stood on its way.
# A stand-in narrowed, or made inside another's type, has the levels of the ones it is made from: two variables narrowed stay two.
struct CallPlace; level::Int; i::Int; end
const LEVELS = Dict{Int,BitSet}()            # a fresh stand-in's number => its levels
const LEVEL_LIMIT = 40                       # (past it each turn makes a type around the last: no answer)
levels_of(x::CallPlace) = BitSet(x.level)
levels_of(x::Inside) = levels_of(x.of)
levels_of(@nospecialize(T)) = (out = BitSet(); T isa Type && standins_levels!(out, T, 0); out)
function standins_levels!(out::BitSet, @nospecialize(T), d::Int)
    (d > CUT || Base.isvarargtype(T) && !isdefined(T, :T)) && return
    Base.isvarargtype(T) && return standins_levels!(out, T.T, d + 1)
    T isa Union && (standins_levels!(out, T.a, d + 1); return standins_levels!(out, T.b, d + 1))
    T isa UnionAll && (standins_levels!(out, T.var.ub, d + 1); return standins_levels!(out, T.body, d + 1))
    T isa DataType || return
    n = TW.standin_id(T)
    n == 0 || union!(out, get(LEVELS, n, BitSet()))
    foreach(p -> standins_levels!(out, p, d + 1), T.parameters)
end
# (`nothing`: past the limit)
function call_level(st::State, @nospecialize(atype))
    out, seen, work = BitSet(), IdSet{Any}(), Any[atype]
    while !isempty(work)
        x = pop!(work)
        standins_levels!(out, x, 0)
        Ss = IdSet{Any}(); trip_collect!(st, x, Ss)
        for S in Ss; S in seen || (push!(seen, S); haskey(st.bound, S) && push!(work, st.bound[S])); end
    end
    k = 1
    while k in out; k += 1; end
    return k > LEVEL_LIMIT ? nothing : k
end
function narrow_to!(st::State, @nospecialize(S), @nospecialize(I); family::Bool = true)
    I === Union{} && return Union{}
    isconcretetype(I) && return I
    haskey(st.bound, S) && st.bound[S] === I && return S
    # (under an intersection with its own bound no stand-in stands, traits T-200: the stand-in itself, which is wider)
    haskey(st.bound, S) && is_all(I) && ask_below(st, I, bound_of(st, S)) && return S
    isempty(counted(I)) || family || return nothing
    family || !(I isa UnionAll) || isabstracttype(Base.unwrap_unionall(I)) || return nothing
    return get!(st.tabs.fresh, (S, I)) do
        # (`f(x::Wrap) = f(x.x)` opens a type inside a type without end: from the fifth on, no answer)
        J, d = I, get(st.tabs.fresh, (S, :depth), 0)::Int
        d > 4 && J isa UnionAll && return nothing
        unsigned, n = false, 0
        while J isa UnionAll
            v = J.var; n += 1
            key = Inside(Inside(S, I), n)
            v in counted(J) && (J = J.body; continue)
            # (a variable written without the bound that the struct states, `Rec{U,C} where C`: it has that bound)
            stated = v.ub === Any ? TW._declared_bound(v, J.body) : nothing
            ub = stated === nothing ? v.ub : stated
            (v.lb === Union{} && !Base.has_free_typevars(ub)) || return nothing
            # (a function kept before its signature is known, `f::Callable`: at a signature of its own, as an entry's is)
            ub === Tuple && TW._istrait_type(I) && (unsigned = true)
            X = ub === Any ? TW.Opaque{fresh_number(key, ub)} :
                ub === Tuple && TW._istrait_type(I) ? TW.tuple_standin(fresh_number(key, ub)) : narrow_to!(st, key, ub)
            X === nothing && return nothing
            X isa DataType && TW.is_standin(X) && !haskey(st.bound, X) && (st.bound[X] = ub)
            st.tabs.fresh[(X, :depth)] = d + 1
            J = try J{X} catch; return nothing end
        end
        (J isa DataType && (J <: Tuple || !Base.has_free_typevars(J))) || return nothing
        unsigned && (st.tabs.fresh[(J, :unsigned)] = true)
        if J <: Tuple
            ps = Any[]
            for (i, p) in enumerate(J.parameters)
                va = p isa Core.TypeofVararg
                va && (p = isdefined(p, :T) ? p.T : Any)
                Base.has_free_typevars(p) && return nothing
                if p === Any || (p isa Type && !isconcretetype(p))
                    p = p === Any ? TW.Opaque{fresh_number(Inside(Inside(S, I), i), p)} : narrow_to!(st, Inside(Inside(S, I), i), p)
                    p === nothing && return nothing
                    p isa DataType && TW.is_standin(p) && (get!(st.bound, p, J.parameters[i] === p ? p : Any); st.tabs.fresh[(p, :depth)] = d + 1)
                end
                push!(ps, va ? Vararg{p} : p)
            end
            return Tuple{ps...}
        end
        # (a family of a struct, `Dual{T,V,N}`: the struct at its variables' fresh stand-ins)
        isconcretetype(J) && I isa UnionAll && return J
        isabstracttype(J) || return nothing
        T = TW.opaque_under(J, fresh_number(S, I))
        T === nothing || (st.bound[T] = J; st.tabs.fresh[(T, :depth)] = d)
        T
    end
end
# A struct's family met with the trait a value is known by: its variables are those its membership states, `Fam{T,P,F} where F` at a
# value of `Tr{T,P}` where `@implement Tr{T,P} Fam{T,P,F} where {T,P,F}` (Julia's intersection with an open set leaves them open)
function tied(st::State, @nospecialize(X), @nospecialize(I))
    F = Base.unwrap_unionall(I)
    (X isa DataType && TW._istrait_type(X) && !isempty(X.parameters) && !Base.has_free_typevars(X) && I isa UnionAll && F isa DataType &&
     !isabstracttype(F) && F.name !== Tuple.name && F.name !== Type.body.name) || return I
    ms = matches(ask_lookup(st, Base.rewrap_unionall(Tuple{typeof(Core.implements), Type{X}, Type{F}}, I), 8))
    (ms isa Vector && length(ms) == 1) || return I
    t = (ms[1]::Core.MethodMatch).spec_types
    q = (Base.unwrap_unionall(t)::DataType).parameters[3]
    J = q isa DataType && q.name === Type.body.name ? Base.rewrap_unionall(q.parameters[1], t) : I
    return J isa Type && ask_below(st, J, I) ? J : I
end
# the variables of a type that count its elements, or the type itself where its elements are any number (`Tuple`)
function counted(@nospecialize(I))
    I isa Union && return union(counted(I.a), counted(I.b))
    vs = Set{Any}()
    if I isa UnionAll
        ws = Set{TypeVar}(); TW._countvars!(ws, I); union!(vs, ws)
    end
    J = Base.unwrap_unionall(I)
    J isa DataType && J <: Tuple && any(p -> p isa Core.TypeofVararg, J.parameters) && push!(vs, J)
    return vs
end
const ALL_NAME = (Base.unwrap_unionall(Core.All)::DataType).name
is_all(@nospecialize(I)) = (J = Base.unwrap_unionall(I); J isa DataType && J.name === ALL_NAME)
# a type a fresh subtype can be made under: an abstract type, possibly with variables (else a tuple type, a union, a
# type of types: no stand-in stands under it)
representable(@nospecialize(I)) = (J = Base.unwrap_unionall(I); J isa DataType && isabstracttype(J))

# The type of a method at one place of its signature, its variables at their bounds (a place's own type, read alone)
function place_type(m::Method, i::Int)
    u = Base.unwrap_unionall(m.sig)::DataType
    ps = u.parameters
    i <= length(ps) || (ps[end] isa Core.TypeofVararg ? (return Base.rewrap_unionall(Base.unwrapva(ps[end]), m.sig)) : return Union{})
    p = ps[i]
    p isa Core.TypeofVararg && (p = Base.unwrapva(p))
    return Base.rewrap_unionall(p, m.sig)
end
# The variables of a method that the call's other arguments fix: `e::Entered{U}` at an `Entered{S}` fixes `U`, and so what
# `cb::Recorded{U}` takes at an open value beside it. (An invariant place of an argument that is no stand-in itself: `x::U` fixes none.)
function fixed_vars(st::State, ps, m::Method)
    u, t = Base.unwrap_unionall(m.sig)::DataType, m.sig
    out = Pair{TypeVar,Any}[]
    qs = u.parameters
    named = TypeVar[]
    for i in 2:min(length(ps), length(qs))
        (qs[i] isa Type && !isstandin(st, ps[i])) && _named_inside!(named, qs[i], false)
    end
    isempty(named) && return out
    call = Tuple{Any[i > 1 && isstandin(st, p) ? Any : p for (i, p) in enumerate(ps)]...}
    # (the question is asked at the types under the bounds: one that names a stand-in is no question of another session)
    ask_meet(st, holds_standin(st, call) ? first(generalize(st, call)) : call, m.sig) === Union{} && return out
    env = ccall(:jl_type_intersection_with_env, Any, (Any, Any), call, m.sig)::Core.SimpleVector
    env[1] === Union{} && return out
    for x in env[2]
        t isa UnionAll || break
        x isa Type && !Base.has_free_typevars(x) && t.var in named && push!(out, t.var => x)
        t = t.body
    end
    return out
end
function _named_inside!(out::Vector{TypeVar}, @nospecialize(q), inside::Bool, d::Int = 0)
    d > 8 && return
    q isa TypeVar && return (inside && !(q in out) && push!(out, q); nothing)
    q isa DataType || return
    foreach(p -> _named_inside!(out, p, inside || q.name !== Tuple.name, d + 1), q.parameters)
end
function place_type(m::Method, i::Int, fixed::Vector{Pair{TypeVar,Any}})
    T = place_type(m, i)
    isempty(fixed) && return T
    u = Base.unwrap_unionall(m.sig)::DataType
    p = i <= length(u.parameters) ? u.parameters[i] : u.parameters[end]
    p isa Core.TypeofVararg && return T
    return Base.rewrap_unionall(at_vars(p, fixed), m.sig)
end
# (a type replaced by some type under `bound`, one for each place it has)
struct EachOne
    bound::Any
    vars::Vector{TypeVar}
end
one_of!(x::EachOne) = (v = TypeVar(:T, x.bound); push!(x.vars, v); v)
# the type `T` with each stand-in replaced as `sub` says, at any depth
# (no cut-off that keeps a stand-in: past `CUT`, or a part it cannot rewrite, it raises, and the arm is not yet)
function substitute(@nospecialize(T), sub::IdDict{Any,Any}, depth::Int = 0)
    depth > CUT && error("a type past the substitution's limit")
    T isa Type && haskey(sub, T) && return (x = sub[T]; x isa EachOne ? one_of!(x) : x)
    if T isa Union
        return Union{Any[substitute(x, sub, depth + 1) for x in Base.uniontypes(T)]...}
    elseif T isa UnionAll
        return UnionAll(T.var, substitute(T.body, sub, depth + 1))
    elseif T isa Core.TypeofVararg
        return isdefined(T, :N) ? Vararg{substitute(T.T, sub, depth + 1), T.N} : Vararg{substitute(T.T, sub, depth + 1)}
    elseif T isa DataType && !isempty(T.parameters)
        ps = Any[substitute(p, sub, depth + 1) for p in T.parameters]
        all(i -> ps[i] === T.parameters[i], eachindex(ps)) && return T
        return T.name.wrapper{ps...}
    elseif T isa Tuple
        return map(x -> substitute(x, sub, depth + 1), T)   # (a value parameter: a tuple of types)
    end
    (T isa Type || T isa TypeVar || isbits(T) || T isa Symbol) || error("a value parameter the substitution cannot read")
    return T
end

# One arm of the split at the module's own function, by substitution (the review of the new engine, A2): at each place of
# the call that is a stand-in `S`, the arm's type is the bound of `S` met with the method's type at the place, a concrete
# type as itself and an abstract one as a fresh stand-in under it (`narrow_to!`), the same for every place of `S`; a
# stand-in at a nested place stays where the method takes every type under its bound there, else the arm is not yet. The
# intersection's shape is never read: Julia simplifies a variable at one covariant place away. Kept in the world's tables.
function narrowed_arm(st::State, @nospecialize(sig), m::Method)
    key = (sig, m)
    hit = get(st.tabs.narrowed, key, nothing)
    if hit === nothing
        prev = st.sink
        R = st.sink = Any[]
        spec, why = try narrowed_spec(st, sig, m) finally st.sink = prev end
        hit = st.tabs.narrowed[key] = Tuple{Any,Any,Vector{Any}}((spec, why, R))
    end
    push!(reads_of(st), hit[3])
    return hit[1], hit[2]
end
# (a type in the variables of a lookup, each at its bound)
function open_vars(@nospecialize(T))
    T isa TypeVar && return open_vars(T.ub)
    while T isa Type && Base.has_free_typevars(T)
        T = UnionAll(first(TW._free_vars(T)), T)
    end
    return T
end
# **A method that names one variable at two places takes the call where the two types are one.** `same(::Tag{T}, ::Tag{T})`
# at `(Tag{S1}, Tag{S2})` runs where the stand-ins stand for the same type: its arm is read there, at one of them (under the
# narrower bound). So is a method that asks for one type where the call names a variable: `Dict{K, Any}` at
# `Dict{String, Union{Nothing, S}}` runs where `S` is `Any`. `sub`: what each stand-in is there. `nothing`: the method takes
# no type under the bounds; `false`: these rules do not say.
function one_type_each!(st::State, sub::IdDict{Any,Any}, ps, m::Method)
    vals = IdDict{Any,Any}()
    known = true
    for i in 2:length(ps)
        p, q = ps[i], place_type(m, i)
        r = same_type!(st, sub, vals, p, Base.unwrap_unionall(q), true)
        r === nothing && return nothing
        known &= r
    end
    return known
end
at_sub(sub::IdDict{Any,Any}, @nospecialize(t)) = isempty(sub) ? t : substitute(t, sub)
# the call's type `a` at a place `b` of the method, a type in the method's variables: `top`: `a` may be below it
function same_type!(st::State, sub::IdDict{Any,Any}, vals::IdDict{Any,Any}, @nospecialize(a), @nospecialize(b), top::Bool = false, d::Int = 0)
    d > 16 && return false
    a = at_sub(sub, a)
    if b isa TypeVar
        haskey(vals, b) && return same_type!(st, sub, vals, a, at_sub(sub, vals[b]), false, d + 1)
        (a isa Type && !Base.has_free_typevars(a)) || !(a isa Type || a isa TypeVar) || return false
        vals[b] = a
        return true
    end
    (a isa Type && b isa Type) || return a === b ? true : (a isa Type || b isa Type || a isa TypeVar) ? false : nothing
    a === b && return true
    if a isa DataType && b isa DataType && a.name === b.name && !isstandin(st, a) && !isstandin(st, b) && a.name !== Tuple.name
        length(a.parameters) == length(b.parameters) || return false
        known = true
        for (x, y) in zip(a.parameters, b.parameters)
            r = same_type!(st, sub, vals, x, y, false, d + 1)
            r === nothing && return nothing
            known &= r
        end
        return known
    end
    top && return !Base.has_free_typevars(b) && ask_below(st, a, b)
    (Base.has_free_typevars(a) || Base.has_free_typevars(b)) && return false
    isstandin(st, a) && return stands_for!(st, sub, a, b)
    isstandin(st, b) && return stands_for!(st, sub, b, a)
    # (a union that names a stand-in is the type where the stand-in is the rest of it)
    if a isa Union && !holds_standin(st, b)
        us = Base.uniontypes(a)
        Ss = Any[u for u in us if holds_standin(st, u)]
        (length(Ss) == 1 && isstandin(st, Ss[1])) || return false
        rest = Any[u for u in us if u !== Ss[1]]
        for u in rest; ask_below(st, u, b) || return nothing; end
        X = b isa Union ? Union{Any[u for u in Base.uniontypes(b) if !(u in rest)]...} : b
        return X === Union{} ? false : stands_for!(st, sub, Ss[1], X)
    end
    b isa Union && holds_standin(st, b) && return same_type!(st, sub, vals, b, a, false, d + 1)
    return a isa DataType && b isa DataType && a.name !== b.name ? nothing : a == b
end
function stands_for!(st::State, sub::IdDict{Any,Any}, @nospecialize(S), @nospecialize(X))
    if isstandin(st, X)
        if ask_below(st, bound_of(st, S), bound_of(st, X))
            S, X = X, S
        elseif !ask_below(st, bound_of(st, X), bound_of(st, S))
            return ask_meet(st, bound_of(st, S), bound_of(st, X)) === Union{} ? nothing : false
        end
    elseif holds_standin(st, X)
        return false
    elseif !ask_below(st, X, bound_of(st, S))
        return nothing
    end
    for k in collect(keys(sub)); sub[k] = substitute(sub[k], IdDict{Any,Any}(S => X)); end
    sub[S] = X
    return true
end
function narrowed_spec(st::State, @nospecialize(sig), m::Method)
    u = Base.unwrap_unionall(sig)
    u isa DataType || return nothing, "a call's type that is no tuple"
    ps = u.parameters
    met = IdDict{Any,Any}()             # stand-in => its bound met with every place's type
    exact = IdDict{Any,Any}()           # stand-in => the one type a place binds it to (an invariant place)
    fixed = fixed_vars(st, ps, m)
    # (the callee too, a constructor's type, `Tag{S}(x)`: a method of `Tag{Int}` runs where the stand-in is `Int`; Julia's code
    # is read at the type under the bound, not at each number it has a method for, but for the making of a box)
    for i in 1:length(ps)
        p = ps[i]
        p isa Core.TypeofVararg && return nothing, "a vararg call"
        i == 1 && !package_method(st, m) && !(p isa DataType && p.name === Type.body.name && is_box_type(p.parameters[1])) && continue
        if p isa Type && isstandin(st, p)
            I = ask_meet(st, haskey(met, p) ? met[p] : bound_of(st, p), place_type(m, i, fixed))
            met[p] = I
        elseif holds_standin(st, p)
            # a stand-in at a nested place: the method's type at the place met with the place's generalization; each
            # variable's value read from the intersection's environment (Julia's own binding of the variable, never
            # the intersection's shape): a type binds the variable to it, a variable narrows its bound
            g, vars = generalize(st, p)
            ask_below(st, g, place_type(m, i)) && continue
            may_belong(st, place_type(m, i), g) || return nothing, ""
            (has_open(g) || has_open(place_type(m, i))) && asked!(st, :meet, place_type(m, i), g)
            env = ccall(:jl_type_intersection_with_env, Any, (Any, Any), place_type(m, i), g)::Core.SimpleVector
            env[1] === Union{} && return nothing, ""
            # (a union meets `Type{<:S} where S` with an environment Julia leaves unset: it is read at the intersection)
            Base.unwrap_unionall(place_type(m, i)) isa Union && (env = ccall(:jl_type_intersection_with_env, Any, (Any, Any), env[1], g)::Core.SimpleVector)
            vs = TypeVar[]; t = g
            back = IdDict{Any,Any}(v => S for (S, v) in vars)
            while t isa UnionAll && haskey(back, t.var); push!(vs, t.var); t = t.body; end
            for (k, v) in enumerate(vs)
                S = back[v]
                S isa CutVar && return nothing, "narrowing at a place the generalization widened"
                val = k <= length(env[2]) ? env[2][k] : v
                if val isa TypeVar
                    val === v && continue
                    U = open_vars(val.ub)
                    B = get(() -> bound_of(st, S), met, S)
                    ask_below(st, B, U) || (met[S] = ask_meet(st, B, U))
                elseif val isa Type && !Base.has_free_typevars(val) && ask_below(st, val, bound_of(st, S))
                    haskey(exact, S) && exact[S] !== val && return nothing, ""
                    exact[S] = val
                else
                    return nothing, Msg("narrowing at a nested place, ", p, " to ", place_type(m, i))
                end
            end
        end
    end
    sub = IdDict{Any,Any}()
    alts = Any[]                        # (stand-in, its types) where the method takes it at each of a union: an arm each
    for (S, X) in exact
        haskey(met, S) && !ask_below(st, X, met[S]) && return nothing, ""
        sub[S] = X
    end
    for (S, I) in met
        haskey(exact, S) && continue
        I === Union{} && return nothing, ""         # (the method takes no type under the bound here: no arm)
        ask_below(st, bound_of(st, S), I) && continue                # the method takes every type under the bound: the stand-in itself
        # (Julia's code is read at an abstract type, not at each struct a method of it names: its reading would open a type for each)
        family = package_method(st, m)
        # (at an intersection, a value alone is read at its box, where each of the traits is known of it)
        J = family && is_all(I) && all(p -> p === S || !holds_type(p, S), ps) && !TW._same_type_trait(st.bound[S]) ? foldl((t, i) -> ask_meet(st, t, place_type(m, i, fixed)), (i for i in 2:length(ps) if ps[i] === S); init = st.bound[S]) : nothing
        v = is_all(J) && J isa DataType ? Core.Dynamic{J} : narrow_to!(st, S, tied(st, st.bound[S], I); family)
        if v === nothing && I isa Union
            vs = Any[narrow_to!(st, S, X; family) for X in Base.uniontypes(I)]
            if !any(isnothing, vs) && length(vs) * prod(a -> length(a[2]), alts; init = 1) <= READ_ARMS
                push!(alts, (S, vs))
                continue
            end
        end
        # (a method that takes the call at a type no stand-in stands under: its arm cannot be read, a fault)
        v === nothing && return nothing, representable(I) || I isa Union ? Msg("not yet: narrowing to ", I) :
                                         Msg("a method takes the call at ", I, ", a type no stand-in stands under: its arm cannot be read")
        sub[S] = v
    end
    if isempty(sub) && isempty(alts)
        # (each place alone takes every type under the bound, and yet the stand-ins are none of the method's: it asks for
        # one type at two places, or for one the generalization says nothing of)
        ask_meet(st, sig, m.sig) === Union{} || return Any[sig], ""
        r = one_type_each!(st, sub, ps, m)
        r === nothing && return nothing, ""
        (r && !isempty(sub)) || return Any[sig], ""
    end
    outs = Any[]
    for c in choices(Any[a[2] for a in alts])
        foreach((a, X) -> sub[a[1]] = X, alts, c)
        out = try substitute(sig, sub) catch; nothing end
        out === nothing && return nothing, "narrowing"
        push!(outs, out)
    end
    return outs, ""
end
# Whether some type of `G` (a type in the lookup's variables) may be a member of the trait `P` at its parameters: whether a
# membership may give it one, a membership by another trait's asked of that trait in turn. (`Vector{X}`, `X` of the
# floats, is no `Iterable{Int}`: Julia's intersection with an open set says only that it does not know.)
function may_belong(st::State, @nospecialize(P), @nospecialize(G), d::Int = 0)
    (P isa DataType && TW._istrait_type(P) && !isempty(P.parameters) && isempty(TW._signatures_of(P)) && d < 8) || return true
    ms = matches(ask_lookup(st, Base.rewrap_unionall(Tuple{typeof(Core.implements), Type{P}, Type{Base.unwrap_unionall(G)}}, G), 60))
    ms isa Vector || return true
    for mm in ms
        sig = (mm::Core.MethodMatch).method.sig
        ps = (Base.unwrap_unionall(sig)::DataType).parameters
        S = length(ps) == 3 && ps[3] isa DataType && ps[3].name === Type.body.name ? ps[3].parameters[1] : nothing
        S === nothing && return true
        named = TypeVar[]
        t, X = sig, ps[2]
        while t isa UnionAll; push!(named, t.var); t = t.body; end
        filter!(v -> Base.has_typevar(X, v), named)
        foreach(v -> X = UnionAll(v, X), reverse(named))
        e = ccall(:jl_type_intersection_with_env, Any, (Any, Any), Type{P}, X)::Core.SimpleVector
        length(e[2]) == length(named) || return true
        B = at_vars(S isa TypeVar ? S.ub : S, Pair{TypeVar,Any}[v => x for (v, x) in zip(named, e[2]) if !(x isa TypeVar)])
        Base.has_free_typevars(B) && (B = open_vars(B))
        if B isa DataType && TW._istrait_type(B)
            may_belong(st, B, G, d + 1) && return true
        else
            ask_meet(st, B, G) === Union{} || return true
        end
    end
    return false
end
mkmatch(@nospecialize(spec), m::Method, covers::Bool) =
    Core.MethodMatch(spec, (ccall(:jl_type_intersection_with_env, Any, (Any, Any), spec, m.sig)::Core.SimpleVector)[2], m, covers)

# (the variables of a method whose arm is read at a stand-in the method takes only in part: the lookup's own, each variable
# of the generalization its stand-in; `nothing` where they are not so)
function arm_match(st::State, @nospecialize(spec), m::Method, mm::Core.MethodMatch, vars)
    e = ccall(:jl_type_intersection_with_env, Any, (Any, Any), spec, m.sig)::Core.SimpleVector
    e[1] === Union{} || return Core.MethodMatch(spec, e[2], m, mm.fully_covers)
    # (a variable that a stand-in's bound names, `F` of `x::Tr{F}` at a stand-in under `Tr{S}`: read from the bound)
    at = IdDict{Any,Any}(S => st.bound[S] for S in keys(vars) if haskey(st.bound, S) && TW._istrait_type(st.bound[S]))
    b = isempty(at) ? spec : try substitute(spec, at) catch; spec end
    if b !== spec
        e = ccall(:jl_type_intersection_with_env, Any, (Any, Any), b, m.sig)::Core.SimpleVector
        e[1] === Union{} || any(x -> x isa TypeVar || (x isa Type && (Base.has_free_typevars(x) || x in values(at))), e[2]) ||
            return Core.MethodMatch(spec, e[2], m, mm.fully_covers)
    end
    back = IdDict{Any,Any}(v => S for (S, v) in vars)
    ps = Any[]
    for x in mm.sparams
        for (v, S) in back
            x === v && (x = S; break)
            x isa Type && Base.has_free_typevars(x) && (y = UnionAll(v, x); y isa UnionAll && y.var === v && (x = y{S}))
        end
        (x isa TypeVar || (x isa Type && Base.has_free_typevars(x))) && return nothing
        push!(ps, x)
    end
    return Core.MethodMatch(spec, Core.svec(ps...), m, mm.fully_covers)
end

function CC.findall(@nospecialize(sig::Type), t::BoundsMT; limit::Int = -1)
    st = t.st
    sv = st.sv
    (sv === nothing || !engine_frame(st, sv)) && return CC.findall(sig, t.inner; limit)
    cs = st.allow_inner || st.invoked !== nothing ? Any[sig] : at_counts(st, sig)
    length(cs) == 1 && return arms_of(st, sv, sig, t, limit)
    rs = Any[arms_of(st, sv, s, t, limit) for s in cs]
    any(isnothing, rs) && return nothing
    return MethodLookupResult(Any[m for r in rs for m in r.matches], reduce(CC.intersect, (r.valid_worlds for r in rs)), any(r -> r.ambig, rs), nothing)
end
function arms_of(st::State, sv, @nospecialize(sig), t::BoundsMT, limit::Int)
    u = Base.unwrap_unionall(sig)
    (u isa DataType && length(u.parameters) >= 1) || return CC.findall(sig, t.inner; limit)
    ft = u.parameters[1]
    # (a keyword call: the function it calls)
    kft = ft === typeof(Core.kwcall) && length(u.parameters) >= 3 ? u.parameters[3] : ft
    fm = fn_module(kft)
    read = st.reading !== nothing && kft === st.reading
    own = read || (within(fm, st.root) && !callee_unknown(st, kft))
    if !holds_standin(st, sig)
        # the module's own function: its methods are final in the package's check, so every method that may take the
        # call is read (the module's own code), at any number of them
        own || return CC.findall(sig, t.inner; limit)
        res = CC.findall(sig, t.inner; limit)
        res === nothing && (res = CC.findall(sig, t.inner; limit = 60))
        # a split of a call at an open value whose types hold no stand-in (`unbox` at `Union{String, Box{S}}`, split at
        # `String`): a split no method takes raises there, as at concrete types (a value known by its set excepted)
        if !read && res !== nothing && isempty(res.matches) &&
           !any(p -> p isa Type && (has_open(p) || (q = Base.unwrap_unionall(p); q isa DataType && q.name === DYNAMIC)), u.parameters[2:end])
            fault!(st, sv, :nomethod, fm, Msg("no method takes the call: ", sig))
        end
        read && res !== nothing && foreach(mm -> read_arm!(st, mm), res.matches)
        return res
    end
    if !own
        # another owner's function at an open value: reached only from a call the entry's rule classified as a declared
        # call or the library's machinery (a method at a box, the kept forms' method of an operation),
        # which Julia's lookup at the call answers as the compiler's rules are; any other call at an open value is never
        # looked up at a stand-in (default deny)
        # (but one of Julia's whose methods there are the module's own: read as the module's own function is, below)
        st.allow_inner && return CC.findall(sig, t.inner; limit)
        if !(ft === kft && is_julias(fm) && own_there(st, sig))
            fault!(st, sv, :openvalue, fm, Msg("another owner's function looked up at a stand-in outside the engine's rules: ", sig))
            return MethodLookupResult(Any[], CC.WorldRange(), false, nothing)
        end
    end
    # the module's own function at an open value: every method under the bound, each arm narrowed
    TRACE[] && trace(:lookup, sig)
    res = CC.findall(sig, t.inner; limit)
    gen, vars, G = under_bound(st, sig)
    st.invoked === nothing || (G = Any[mkmatch(gen, st.invoked::Method, ask_below(st, gen, (st.invoked::Method).sig))])
    if !(G isa Vector)
        fault!(st, sv, :notyet, fm, Msg("not yet: more than 60 methods under the bound at ", sig))
        return res
    end
    # (at another owner's function read, its caller's rule asked both)
    covers_bound(G) || read && st.invoked === nothing || fault!(st, sv, :nomethod, fm, Msg("no method for some type under the bound: ", sig, stated_by(sig)))
    ambiguous(G) && !read && fault!(st, sv, :dispatch, fm, Msg("an ambiguity for some type under the bound: ", sig))
    ms = Any[]
    for mm in matches(G)
        mm = mm::Core.MethodMatch
        m = mm.method
        isdefined(m, :generator) && fault!(st, sv, :generated, m.module, Msg("a generated function at an open value: its generator reads the type, ", m.name))
        specs, why = ask_below(st, gen, m.sig) ? (Any[sig], "") : narrowed_arm(st, sig, m)
        if specs === nothing
            why == "" || (starts(why, "a method takes") ? fault!(st, sv, :narrow, fm, Msg(why, " (", m.name, ")")) :
                          fault!(st, sv, :notyet, fm, Msg(starts(why, "not yet") ? "" : "not yet: ", why, " (", m.name, ")")))
            continue
        end
        for spec in specs
            # dispatch at the arm's types must choose this method: an ambiguity, or another method, is a fault
            # (an arm read at the stand-in itself, wider than what the method takes of it: `narrow_to!`)
            wide = ccall(:jl_type_intersection, Any, (Any, Any), spec, m.sig) === Union{}
            if spec !== sig && st.invoked === nothing && !wide
                chk = ask_lookup(st, spec, 4)
                one = chk isa Vector && !ambiguous(chk) && length(chk) == 1 ? (chk[1]::Core.MethodMatch).method : nothing
                # (at types that hold no stand-in, another method of the split takes the call: it is that method's arm)
                one !== nothing && one !== m && !holds_standin(st, spec) && any(x -> (x::Core.MethodMatch).method === one, matches(G)) && continue
                # (a place whose type is not one known type, `Fix2{typeof(isequal), <:Any}`: the method takes a part of it, and
                # the arm is that part. What takes the rest is another arm, or nothing covers the call)
                if one !== m
                    part = ask_meet(st, spec, m.sig)
                    if part isa DataType && part !== spec
                        chk = ask_lookup(st, part, 4)
                        chk isa Vector && !ambiguous(chk) && length(chk) == 1 && (chk[1]::Core.MethodMatch).method === m && ((spec, one) = (part, m))
                    end
                end
                one === m ||
                    fault!(st, sv, :dispatch, fm, Msg("at ", spec, " dispatch does not choose ", m.sig, " (an ambiguity or another method)"))
            end
            x = arm_match(st, spec, m, mm, vars)
            x === nothing ? fault!(st, sv, :notyet, fm, Msg("not yet: the variables of a method at ", spec, " (", m.name, ")")) : push!(ms, x)
        end
    end
    length(G) > 1 && row!(st, sv, :own_split, sig)
    read && foreach(mm -> read_arm!(st, mm), ms)
    isempty(ms) && return res
    # (each arm is read at the part of the call its method takes, and together they take all of it: to Julia's inference, which else asks
    # for a record of what a method leaves out and reads none, each covers its own)
    covers_bound(G) && (ms = Any[Core.MethodMatch(x.spec_types, x.sparams, x.method, true) for x in ms])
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

# **A call at an open number of arguments is a call at each number.** `f(xs...)` at `Vararg{T}`, `f(t)` at `Tuple{Vararg{T}}`: at each number that a method it may
# run tells from the next one, and at every number past those (`f()` and `f(x, rest...)` cover it together). The call's type where
# no method does, or where they name more than `COUNTS` arguments past the known ones.
const COUNTS = 8
function at_counts(st::State, @nospecialize(sig))
    u = Base.unwrap_unionall(sig)
    (u isa DataType && any_open_tuple(u)) || return Any[sig]      # (asked at every call: nearly none has one)
    ps = Any[u.parameters...]
    # the call's own arguments, and an argument that is a tuple of an open number of elements
    for i in length(ps):-1:0
        q = i == 0 ? u : ps[i]
        open_tuple(q) || continue
        cs = counts_apart(st, sig, Base.unwrap_unionall(q), m -> i == 0 ? m : i <= length(m.parameters) ? tuple_of(Base.unwrapva(m.parameters[i])) : nothing)
        length(cs) == 1 && continue
        out = Any[]       # (a loop: a closure that holds a type is a type of its own, compiled again for each)
        for c in cs
            qs = i == 0 ? c : Any[ps[1:i-1]; Base.rewrap_unionall(Tuple{c...}, q); ps[i+1:end]]
            append!(out, at_counts(st, Base.rewrap_unionall(Tuple{qs...}, sig)))
        end
        return out
    end
    return Any[sig]
end
open_tuple(@nospecialize(q)) = (u = Base.unwrap_unionall(q); u isa DataType && u.name === Tuple.name && !isempty(u.parameters) &&
    (v = u.parameters[end]; v isa Core.TypeofVararg && (!isdefined(v, :N) || v.N isa TypeVar)))
function any_open_tuple(u::DataType)
    open_tuple(u) && return true
    for p in u.parameters
        open_tuple(p) && return true
    end
    return false
end
tuple_of(@nospecialize(p)) = (p isa TypeVar && (p = p.ub); u = Base.unwrap_unionall(p); u isa DataType && u.name === Tuple.name ? u : nothing)
# the elements of the open tuple `u` at each number the methods of the call `sig` tell apart; `part(m)`: where a method's signature states them
function counts_apart(st::State, @nospecialize(sig), u::DataType, part)
    n = length(u.parameters) - 1
    ms = matches(holds_standin(st, sig) ? under_bound(st, sig)[3] : ask_lookup(st, sig, 60))
    ms isa Vector || return Any[u.parameters]
    c = n
    for mm in ms
        t = part(Base.unwrap_unionall((mm::Core.MethodMatch).method.sig)::DataType)
        t === nothing && continue
        k = length(t.parameters)
        c = max(c, k > 0 && t.parameters[end] isa Core.TypeofVararg ? k - 1 : k + 1)
    end
    (c <= n || c - n > COUNTS) && return Any[u.parameters]
    T = (u.parameters[end]::Core.TypeofVararg).T
    out = Any[]
    e = Any[u.parameters[1:n]...]
    for _ in 1:c-n
        push!(out, copy(e)); push!(e, T)
    end
    return push!(out, push!(e, Vararg{T}))
end
# a lookup the code resolves: at each split of its unions (at most 4), one method that covers it (the record's rules 4, 5)
function settled(st::State, @nospecialize(sig))
    cs = at_counts(st, sig)
    length(cs) == 1 || return all(s -> settled(st, s), cs)
    u = Base.unwrap_unionall(sig)
    u isa DataType || return false
    n = 1
    for p in u.parameters
        p isa Union && (n *= length(Base.uniontypes(p)))
    end
    splits = n == 1 ? Any[sig] : n <= 4 ? Any[Tuple{x...} for x in choices(Any[p isa Union ? Base.uniontypes(p) : Any[p] for p in u.parameters])] : Any[sig]
    for s in splits
        ms = ask_lookup(st, s, 2)
        (ms isa Vector && !ambiguous(ms) && length(ms) == 1 && (ms[1]::Core.MethodMatch).fully_covers) || return false
    end
    return true
end

# The splits of a call (finding 349): the types its arguments may have at run time, where unions name them finitely: a
# union's members; a tuple's elements' (a tuple's type at run time is its elements' types: `Tuple{Union{A, B}}` is
# `Tuple{A}` or `Tuple{B}`); a named tuple's (a keyword call's keywords are its arguments, `NamedTuple{K, <:Tuple{…}}` at
# each of its tuple's splits). Each split a call's type, rewrapped in the call's variables (at an open value, the
# generalization's). `nothing` where the call has one split; `:many` past `SPLIT_MAX`. A type of no stand-in, kept by its
# identity across worlds (it reads no method table).
const SPLIT_MAX = 64
# each choice of one of each list (`Iterators.product` has code of its own for each number of lists)
function choices(ls::Vector{Any})
    cs = Any[Any[]]
    for l in ls
        next = Any[]
        for x in convert(Vector{Any}, l)::Vector{Any}, c in cs
            push!(next, push!(copy(c::Vector{Any}), x))
        end
        cs = next
    end
    return cs
end
const SPLITS = IdDict{Any,Any}()
splits_of(@nospecialize(sig)) = get!(() -> _splits_of(sig), SPLITS, sig)
function _splits_of(@nospecialize(sig))
    u = Base.unwrap_unionall(sig)
    u isa DataType || return nothing
    ls = Any[]
    n = 1
    for p in u.parameters
        l = _leaves(p)
        l === nothing && return :many
        push!(ls, l)
        n *= length(l)
        n > SPLIT_MAX && return :many
    end
    n == 1 && return nothing
    return Any[Base.rewrap_unionall(Tuple{x...}, sig) for x in choices(ls)]
end
# the members of a type at its unions, a tuple's elements' and a named tuple's (`nothing`: more than `SPLIT_MAX`)
function _leaves(@nospecialize(p))
    if p isa Union
        out = Any[]
        for x in Base.uniontypes(p)
            l = _leaves(x)
            l === nothing && return nothing
            append!(out, l)
            length(out) > SPLIT_MAX && return nothing
        end
        return out
    elseif p isa DataType && p.name === Tuple.name && !isempty(p.parameters) && !any(x -> x isa Core.TypeofVararg, p.parameters)
        ls = Any[]
        n = 1
        for x in p.parameters
            l = _leaves(x)
            l === nothing && return nothing
            push!(ls, l)
            n *= length(l)
            n > SPLIT_MAX && return nothing
        end
        n == 1 && return Any[p]
        return Any[Tuple{x...} for x in choices(ls)]
    elseif p isa UnionAll && (b = p.body; b isa DataType && b.name === NT_NAME && b.parameters[2] === p.var &&
                              p.var.lb === Union{} && !(b.parameters[1] isa TypeVar))
        # (a keyword call's named tuple: `NamedTuple{K, T} where T <: Tuple{…}`, at each split of its tuple's bound)
        l = _leaves(p.var.ub)
        (l === nothing || length(l) == 1) && return l === nothing ? nothing : Any[p]
        return Any[NamedTuple{b.parameters[1], t} for t in l]
    end
    return Any[p]
end
const NT_NAME = (NamedTuple.body.body::DataType).name

# whether some method takes the call: a call no method takes raises at every value (a fault in the module's own code,
# traits §14.1), and Julia types it as `Union{}`, which no later rule sees. (A call some methods take for some of its
# values is the record's rule on calls left to dispatch, not this one.)
function some_method(st::State, @nospecialize(atype))
    ms = matches(ask_lookup(st, atype, 60))
    return !(ms isa Vector && isempty(ms))
end

# (where a box stands for an argument of an open type, the value is a member at run time: a trait whose box forwards nothing,
# `ConvertsTo{Float64}`, states its operation at the members alone)
function at_members(interp::BoundsInterp, st::State, @nospecialize(kft), @nospecialize(atype))
    ps = Any[is_box_type(p) ? p.parameters[1] : p for p in (Base.unwrap_unionall(atype)::DataType).parameters]
    any(p -> Base.has_free_typevars(p), ps) && return nothing
    ask_declared!(st, kft, Tuple{ps...})
    return try CC.declared_operation_result(interp, ps, Tuple{ps...}) catch; nothing end
end
# **Every part of a call's type is settled** (finding 674): each split of its unions by a contract that states it, or by a
# method that takes it at every type it stands for (at an open value, every type under the bound; at a box or a set's
# value, every member). A part neither settles is a call that raises there. `(the first such part, or nothing)`
function unsettled(interp::BoundsInterp, st::State, @nospecialize(atype))
    taken(st, atype) && return nothing
    ss = holds_standin(st, atype) ? _splits_of(atype) : splits_of(atype)
    ss === :many && return atype
    for s in (ss === nothing ? Any[atype] : ss)
        ss !== nothing && taken(st, s) && continue
        ask_declared!(st, (Base.unwrap_unionall(s)::DataType).parameters[1], s)
        stated = try CC.declared_operation_result(interp, Any[(Base.unwrap_unionall(s)::DataType).parameters...], s) catch; nothing end
        stated === nothing && return s
    end
    return nothing
end
function taken(st::State, @nospecialize(sig))
    gen, G = holds_standin(st, sig) ? (x = under_bound(st, sig); (x[1], x[3])) : (sig, ask_lookup(st, sig, 60))
    return !lacks_at(st, gen, G)
end
function settles!(interp::BoundsInterp, st::State, sv, @nospecialize(fm), @nospecialize(atype))
    s = unsettled(interp, st, atype)
    s === nothing && return true
    fault!(st, sv, :nomethod, fm, s === atype ? Msg("no method for some type of the call: ", atype, stated_by(atype)) :
        Msg("no method for a part of the call's type, ", s, ": ", atype, stated_by(s)))
    return false
end

# Julia's own result of a call it infers (plain, in the session's cache): the check never reads the callee. Typed as Julia
# types the call: where more methods may take it than Julia's limit for the call (`max_methods`, the function's or the
# module's override, else the interpreter's), Julia's answer is `Any` and no method is inferred; else each method at the
# call's types, its result read from Julia's code cache where it is there. Kept as the lookup it rests on is kept.
# (the result and the code instances it was read from, with the lookup's validity: kept while each is valid)
# (the result, Julia's exception type of the call, and the code instances they were read from, with the lookup's validity:
# kept while each is valid)
const JRT = IdDict{Any,Tuple{Any,Any,UInt,Any,Vector{Core.CodeInstance}}}()
julia_rt(st::State, @nospecialize(sig), maxm::Int) = widenconst(first(julia_rtx(st, sig, maxm)))
function julia_rtx(st::State, @nospecialize(sig), maxm::Int)
    w = st.world
    asked!(st, :julia, sig)
    ms = matches(ask_lookup(st, sig, 60))
    (ms isa Vector && length(ms) > maxm) && return (Any, Any)
    hit = get(JRT, sig, nothing)
    if hit !== nothing && (hit[4] === nothing ? hit[3] == w : valid_in(hit[4]::Core.CodeInstance, hit[3], w)) &&
       all(ci -> valid_in(ci, (@atomic :acquire ci.min_world), w), hit[5])
        return (hit[1], hit[2])
    end
    cis = Core.CodeInstance[]
    r, x, cached = _julia_rt(st, sig, cis)
    lk = lookup_valid_from(sig, 60)
    # kept across worlds while the lookup it rests on is valid and every result was Julia's cached code; else for
    # this world
    JRT[sig] = cached && lk !== nothing && valid_in(lk[3], lk[2], w) ? (r, x, lk[2], lk[3], cis) : (r, x, w, nothing, cis)
    return (r, x)
end
function _julia_rt(st::State, @nospecialize(sig), cis::Vector{Core.CodeInstance})
    ms = matches(lookup(sig, 60, st.world))
    ms isa Vector || return Any, Any, false
    isempty(ms) && return Union{}, MethodError, true
    nat = NativeInterpreter(st.world)
    rt = Union{}
    exct = Union{}
    cached = true
    for mm in ms
        mi = CC.specialize_method(mm::Core.MethodMatch)
        # Julia's code cache first (its own result where it inferred the method), else Julia's inference of it
        # (in the compiler's world, as the library's own calls of Julia's inference are: the library's load ends Julia's
        # inference code compiled at an abstract interpreter, which a call from the latest world compiles again, open
        # issue 322; E-659)
        ci = Base.invoke_in_typeinf_world(CC.infers_other_policy, nat, mi) ? nothing :
             (try Base.invoke_in_typeinf_world(CC.typeinf_ext, nat, mi, CC.SOURCE_MODE_NOT_REQUIRED) catch; nothing end)
        if ci isa Core.CodeInstance
            push!(cis, ci)
            r = CC.cached_return_type(ci)
            r = r isa Const && informs(r) ? r : ci.rettype      # (a constant every run of the call returns)
            x = ci.exctype
        else
            cached = false
            r = try Base.invoke_in_typeinf_world(CC.typeinf_type, nat, mi) catch; nothing end
            x = Any                                 # (no exception type read)
        end
        r === nothing && return Any, Any, false
        rt = CC.tmerge(CC.typeinf_lattice(nat), rt, r)
        exct = CC.tmerge(exct, x)
    end
    return rt, exct, cached
end
# What the caller knows of a call's arguments past their types: a constant (a field's name, an index), a tuple or a struct
# some of whose fields are known (`PartialStruct`: a keyword call's keywords). Another owner's call is typed at it, as Julia
# types the call: at the types alone `t.names` is the union of every field's type, and `r.n = "one"` returns, by its other
# fields. A constant is known at a point of a frame for every run that reaches the point; a frame inferred again at wider
# arguments makes the call again, at what it knows then.
# `nothing` where the types say all. A lattice element that is about the caller's slots (`Conditional`, `MustAlias`) means
# nothing in the callee: it is the value it has there (`x isa Float64` that no run fulfils is `false`), or its type.
informs(@nospecialize(a)) = a isa Core.PartialStruct || (a isa Const && !(a.val isa Type) && !Base.issingletontype(typeof(a.val)))
value_of(@nospecialize(a)) = a isa Core.TypeofVararg ? a : CC.widenslotwrapper(CC.ignorelimited(a))
as_known(@nospecialize(a)) = (a = value_of(a); a isa Core.TypeofVararg || informs(a) ? a : widenconst(a))
function known_args(st::State, argtypes::Vector{Any})
    out = Any[as_known(a) for a in argtypes]
    return any(informs, out) ? out : nothing
end
# the same at a generalization: an argument that holds a stand-in is its generalized type
function known_args(st::State, @nospecialize(gen), argtypes::Vector{Any})
    argtypes = Any[value_of(a) for a in argtypes]
    any(informs, argtypes) || return nothing
    ps = (Base.unwrap_unionall(gen)::DataType).parameters
    length(ps) == length(argtypes) || return nothing
    out = Any[informs(argtypes[i]) && !holds(st, argtypes[i]) ? argtypes[i] :
              ps[i] isa Core.TypeofVararg ? ps[i] : Base.rewrap_unionall(ps[i], gen) for i in eachindex(argtypes)]
    return any(informs, out) ? out : nothing
end
# the same at a split of the call: a known field stays known in the split's type. `Union{}`: no run takes the split (the
# field is known to be another member's). `nothing`: the split's types say all
function known_at(st::State, @nospecialize(s), known::Vector{Any})
    ps = (Base.unwrap_unionall(s)::DataType).parameters
    length(ps) == length(known) || return nothing
    out = Any[]
    for i in eachindex(known)
        T = ps[i]
        k = known[i]
        x = T isa Core.TypeofVararg ? T : informs(k) ? within_type(st, k, Base.rewrap_unionall(T, s)) : Base.rewrap_unionall(T, s)
        x === Union{} && return Union{}
        push!(out, x)
    end
    return any(informs, out) ? out : nothing
end
function within_type(st::State, @nospecialize(a), @nospecialize(T))
    ask_below(st, widenconst(a), T) && return a
    a isa Core.PartialStruct || return ask_meet(st, widenconst(a), T) === Union{} ? Union{} : T
    (T isa DataType && isconcretetype(T) && fieldcount(T) == length(a.fields)) || return T
    fs = Any[]
    for i in eachindex(a.fields)
        f = a.fields[i]
        x = f isa Core.TypeofVararg ? fieldtype(T, i) : within_type(st, f, fieldtype(T, i))
        x === Union{} && a.undefs[i] === false && return Union{}
        x === Union{} && return T
        push!(fs, x)
    end
    return any(informs, fs) ? Core.PartialStruct(T, copy(a.undefs), fs) : T
end
function same_known(@nospecialize(a), @nospecialize(b))
    a === b && return true
    (a isa Core.PartialStruct && b isa Core.PartialStruct) || return false
    return a.typ === b.typ && a.undefs == b.undefs && same_known(a.fields, b.fields)
end
same_known(a::Vector{Any}, b::Vector{Any}) = length(a) == length(b) && all(i -> same_known(a[i], b[i]), eachindex(a))

# Julia's own inference of each method that takes the call, at what the caller knows (the native interpreter's constant
# propagation, asked for, not left to its estimate of the gain): the result, the exception type, and the code instances
# that name what the inference rests on (`codeinst_as_edge`, as Julia keeps a constant result: its edges, which Julia ends
# with them). Kept for the world, in its tables, and across worlds while each of those stands (`KNOWN`): but not where one reaches a
# method that asserts its effects, which the inference may have evaluated: no edge says when that ends.
struct KnownRow
    known::Vector{Any}
    rt::Any
    exct::Any
    callees::Vector{Any}                    # a method's instance, or its inference to repeat (an `InferenceResult`), for `raise_kind`
    cis::Vector{Core.CodeInstance}
    sure::Bool                              # false: an inference failed, so that no edge says when it would not
end
const KNOWN = IdDict{Any,Vector{Tuple{KnownRow,Vector{Core.MethodInstance}}}}()
# (`invoked`: the method an `invoke` runs, which Julia's lookup may not find: typed so where nothing is known, too)
function known_row(st::State, @nospecialize(sig), known::Vector{Any}, ms::Vector{Any}, invoked::Union{Nothing,Method} = nothing)
    key = invoked === nothing ? sig : (sig, invoked)
    rows = get!(Vector{Any}, st.tabs.known, key)
    for k in rows
        same_known((k::KnownRow).known, known) && return k::KnownRow
    end
    mis = Core.MethodInstance[CC.specialize_method(mm::Core.MethodMatch) for mm in ms]
    kept = get!(Vector{Tuple{KnownRow,Vector{Core.MethodInstance}}}, KNOWN, key)
    for (k, at) in kept
        same_known(k.known, known) && at == mis && all(ci -> valid_in(ci, (@atomic :acquire ci.min_world), st.world), k.cis) || continue
        push!(rows, k)
        return k
    end
    rt = exct = Union{}
    cis = Core.CodeInstance[]
    callees = Any[]
    sure = true
    for mi in mis
        c = r = x = nothing
        try
            nat = known_interp(st, mi)
            c = isempty(known) ? nothing : known_callee(nat, mi, known)
            c === nothing && invoked !== nothing && (c = CC.InferenceResult(mi, CC.typeinf_lattice(nat)))
            fr = c === nothing ? nothing : known_frame(nat, c)
            if fr !== nothing
                r = as_known(CC.ignorelimited(fr.result.result)); x = widenconst(CC.ignorelimited(fr.result.exc_result))
                push!(cis, Base.invoke_in_typeinf_world(CC.codeinst_as_edge, nat, fr, nothing))
            elseif c !== nothing
                sure = false                # (no source)
            end
        catch
            sure = false
            r = nothing
        end
        if r === nothing                    # (nothing known reaches the method: its result at the types, a question of `julia_rtx`)
            r, x = invoked === nothing ? julia_rtx(st, mi.specTypes, typemax(Int)) : (Any, Any)
            c = mi
        end
        rt = CC.tmerge(CC.typeinf_lattice(NativeInterpreter(st.world)), rt, r)
        exct = CC.tmerge(exct, x)
        push!(callees, c)
    end
    k = KnownRow(copy(known), rt, exct, rt === Union{} ? callees : Any[], cis, sure)
    push!(rows, k)
    sure && length(cis) == length(mis) && !any(rests_on_assertion, cis) && push!(kept, (k, mis))
    return k
end
# (a method of another policy is inferred under its own, as its code is)
known_interp(st::State, mi::Core.MethodInstance) =
    (nat = NativeInterpreter(st.world); Base.invoke_in_typeinf_world(CC.interp_for_policy, nat, Base.invoke_in_typeinf_world(CC.mi_policy_facts, mi)::Bool))
function known_callee(nat::NativeInterpreter, mi::Core.MethodInstance, known::Vector{Any})
    L = CC.typeinf_lattice(nat)
    cached = CC.matching_cache_argtypes(L, mi)
    at = CC.matching_cache_argtypes(L, mi, CC.SimpleArgtypes(known), cached)
    at = CC.get_nospecializeinfer_argtypes(at, cached, mi.def::Method)
    over = BitVector(at[i] !== CC.argtype_by_index(cached, i) for i in eachindex(at))
    return any(over) ? CC.InferenceResult(mi, at, over) : nothing
end
# (in the compiler's world, as `_julia_rt`: open issue 322; the frame alone, not optimized, not cached)
function known_frame(nat::NativeInterpreter, c::CC.InferenceResult)
    c = CC.InferenceResult(c.linfo, copy(c.argtypes), c.overridden_by_const)
    fr = Base.invoke_in_typeinf_world(CC.InferenceState, c, :no, nat)
    fr === nothing && return nothing
    Base.invoke_in_typeinf_world(CC.typeinf, nat, fr)
    return CC.is_inferred(fr) ? fr : nothing
end
# Julia's result of a call at what the caller knows (`known`: `known_args`, or `nothing`), and what it was read from (a
# `KnownRow`, for the raise rule; `nothing`: the types). Both results hold at every run of the call, so each of the result
# and the exception type is the narrower one, that at the types where neither is. (The result may be known past its type
# too, a constant or a `PartialStruct`: a keyword call's named tuple is the result of a call of Julia's.)
function julia_known(st::State, @nospecialize(sig), known, maxm::Int, invoked::Union{Nothing,Method} = nothing)
    if invoked !== nothing
        k = known_row(st, sig, known === nothing ? Any[] : known, Any[mkmatch(sig, invoked, true)], invoked)
        asked!(st, :known, k)
        return k.rt, k.exct, k
    end
    rt, exct = julia_rtx(st, sig, maxm)
    # (a constant result is that of the runs that return: at what the caller knows, every run may raise)
    (known === nothing || (rt isa Const && exct === Union{})) && return rt, exct, nothing
    ms = matches(lookup(sig, 60, st.world))
    (ms isa Vector && !isempty(ms) && length(ms) <= maxm) || return rt, exct, nothing
    k = known_row(st, sig, known, ms)
    asked!(st, :known, k)
    ask_below(st, widenconst(k.rt), widenconst(rt)) || return rt, exct, nothing
    return rt isa Const && k.rt !== Union{} ? rt : k.rt, ask_below(st, k.exct, exct) ? k.exct : exct, k
end
done(@nospecialize(rt), @nospecialize(exct = Any)) = CC.Future(CC.CallMeta(rt, exct, CC.Effects(), CC.NoCallInfo()))

# The raise rule (open issue 340; the review of ne5, F2), the same in every branch of the call rule: another owner's call
# whose result Julia types `Union{}` (every run of it raises) is read by why it raises. A no-method raise (a call no method
# takes in the owner's code, a `convert` the lowering inserts among them) is a fault in the module's own code; a raise on
# purpose (`throw`, `rethrow`, `error`, an exception's constructor thrown) is no fault (rule 7). Julia's exception type of
# the call (`exct`) tells them apart where it names its exceptions: `MethodError` among them a fault, none a raise on
# purpose. Where it is wider (`Any`, `Exception`: a message built with `string`, a field found by a `Symbol`), the callee's
# raises are read from Julia's own inference of it (`raise_kind`), at what the call was typed at (`by`: a `KnownRow`, or
# `nothing`, the types): a raise on purpose in one branch says nothing of the branch the constants select. What that cannot
# classify is not yet.
function raise_rule!(st::State, sv, @nospecialize(fm), @nospecialize(atype), @nospecialize(sig), @nospecialize(exct), by;
                     split::Bool = false)
    julias_raise(st, sv, atype) && return nothing    # (a raise in Julia's code read is Julia's, but at what the code it was given answers)
    es = Base.uniontypes(exct)
    k = if any(E -> E isa Type && E !== Union{} && E <: MethodError, es)
        :method
    elseif any(E -> E isa Type && MethodError <: E, es)
        by === nothing ? raise_kind_of(st, sig) : _combine_raises(Symbol[raise_kind(st, c, 0) for c in by.callees])
    else
        :purpose
    end
    at = Msg(split ? Msg(" at its split ", sig) : "", by === nothing ? "" : named_constants(by.known), ": ", atype)
    if k === :method
        fault!(st, sv, :nomethod, fm, Msg("every run", split ? " of a split" : "", " raises a MethodError (no method takes a call inside it)", at))
    elseif k === :unknown
        fault!(st, sv, :notyet, fm, Msg("not yet: every run", split ? " of a split" : "", " raises, and neither Julia's exception type ", exct,
                                        " nor its inference of the callee tells a no-method raise from one on purpose", at))
    end
    return nothing
end
# (the constants a message names: the short ones, a field's name or an index)
function named_constants(known::Vector{Any})
    xs = String[repr(a.val) for a in known if a isa Const && a.val isa Union{Symbol,Bool,Int,Char}]
    return isempty(xs) ? "" : string(" at ", join(xs, ", "))
end
# The raise rule at each split of a call (finding 349): where Julia types another owner's call over a union, its result is
# Julia's over the union, which is `Union{}` only where every split raises. Each split's result is read as the obligation's
# (Julia's own inference of the call at the split's types), and a split Julia types `Union{}` is read by the raise rule as a
# call whose every run raises. The same at concrete types, at the library's function and at an open value (`sig`: the
# generalization; `known`: what the caller knows of the arguments). Past `SPLIT_MAX` splits: not yet. (The call's own
# result stays Julia's over the union.)
function split_raise_rule!(st::State, sv, @nospecialize(fm), @nospecialize(atype), @nospecialize(sig), max_methods::Int, known,
                           invoked::Union{Nothing,Method} = nothing)
    julias_raise(st, sv, atype) && return nothing
    ss = splits_of(sig)
    ss === nothing && return nothing
    if ss === :many
        fault!(st, sv, :notyet, fm, Msg("not yet: a call over more than ", SPLIT_MAX, " splits of its unions: ", atype))
        return nothing
    end
    SPLIT_N[] += 1
    for s in ss
        SPLIT_READ[] += 1
        k = known === nothing ? nothing : known_at(st, s, known)
        k === Union{} && continue
        r, x, by = julia_known(st, s, k, max_methods, invoked)
        r === Union{} && raise_rule!(st, sv, fm, atype, s, x, by; split = true)
    end
    return nothing
end
const SPLIT_N = Ref(0)          # (the calls read at their splits, and the splits read: counted for the stage's record)
const SPLIT_READ = Ref(0)
function raise_checked(interp::BoundsInterp, st::State, sv, call::CC.Future, @nospecialize(atype), @nospecialize(fm), by = nothing,
                       @nospecialize(sig = atype))
    return CC.Future{CC.CallMeta}(call, interp, sv) do call, interp, sv
        st.sv = sv
        call.rt === Union{} && raise_rule!(st, sv, fm, atype, sig, call.exct, by)
        return call
    end
end
# the same of a call Julia's own rule types in the check's frames (the library's function; a call whose every argument is a
# constant): the narrower of that rule's result and the call's at what the caller knows (that rule may evaluate the call,
# or propagate less)
function raise_checked_known(interp::BoundsInterp, st::State, sv, call::CC.Future, @nospecialize(atype), @nospecialize(fm),
                             max_methods::Int, known)
    # (where nothing is known past the types, Julia's result at them is asked for the raise rule only: that rule reads the
    # owner's code in the check's frames, where a declared result hides a call no method takes)
    return CC.Future{CC.CallMeta}(call, interp, sv) do call, interp, sv
        st.sv = sv
        rt, exct, by = julia_known(st, atype, known, max_methods)
        if rt === Union{} || call.rt === Union{}
            raise_rule!(st, sv, fm, atype, atype, rt === Union{} ? exct : call.exct, rt === Union{} ? by : nothing)
        end
        by === nothing && return call
        L = CC.typeinf_lattice(interp)
        (CC.:(⊑)(L, call.rt, rt) || !CC.:(⊑)(L, rt, call.rt)) && return call
        return CC.CallMeta(rt, exct, CC.Effects(), call.info)
    end
end
# Why every run of a call raises, read from Julia's own inference of each method that may take it (the native
# interpreter's frame: its statements' types and its calls' information). Each statement typed `Union{}` is a raise: a
# call no method takes, or that no method covers (`:method`); `throw`, `rethrow` (`:purpose`); a call each of whose methods
# raises at every run, read so in turn. Anything else (a builtin's own error, a foreign call, a depth past 8, a recursion)
# is `:unknown`. `:method` where any raise is one; `:purpose` where every raise is one. (A callee: an instance, read at its
# types, or an inference at constants, `InferenceResult`, repeated: the obligation's own, or one Julia's inference of a
# caller made.)
const RAISE = Dict{Tuple{Any,UInt},Tuple{Symbol,Vector{Any}}}()     # (an instance, the world) => its kind, and what it was read from
const PURPOSE_FNS = Any[throw, rethrow, Core.throw, Base.rethrow]
function raise_kind_of(st::State, @nospecialize(sig))
    ms = matches(ask_lookup(st, sig, 60))
    (ms isa Vector && !isempty(ms)) || return ms isa Vector ? :method : :unknown
    return _combine_raises(Symbol[raise_kind(st, CC.specialize_method(mm::Core.MethodMatch), 0) for mm in ms])
end
_combine_raises(ks) = any(==(:method), ks) ? :method : all(==(:purpose), ks) ? :purpose : :unknown
function raise_kind(st::State, @nospecialize(mi), depth::Int)
    depth > 8 && return :unknown
    key = (mi, st.world)
    hit = get(RAISE, key, nothing)
    if hit === nothing
        RAISE[key] = (:unknown, Any[])           # (a recursion reads as unknown)
        hit = RAISE[key] = noting(() -> _raise_kind(st, mi, depth), st)
    end
    push!(reads_of(st), hit[2])
    return hit[1]
end
function _raise_kind(st::State, @nospecialize(callee), depth::Int)
    mi = (callee isa CC.InferenceResult ? callee.linfo : callee)::Core.MethodInstance
    fr = try
        callee isa CC.InferenceResult ? known_frame(known_interp(st, mi), callee) :
            Base.invoke_in_typeinf_world(CC.typeinf_frame, NativeInterpreter(st.world), mi, false)
    catch
        nothing
    end
    fr isa CC.InferenceState || return :unknown
    push!(reads_of(st), mi, Core.svec(fr.edges...))
    ks = Symbol[]
    for pc in eachindex(fr.src.code)
        if fr.ssavaluetypes[pc] !== Union{}
            # a call Julia split, typed by its splits' join: a split no method takes or covers, or one Julia types
            # `Union{}` that raises a MethodError, raises one at every run of that split (finding 349's rule, the same
            # wherever a call is split); a split that raises otherwise leaves the statement's reading to the rest
            split_raise_kind(st, fr.stmt_info[pc], depth) === :method && (push!(ks, :method); break)
            continue
        end
        x = fr.src.code[pc]
        x isa Const && continue                  # (a statement never reached: Julia marks it so)
        x isa Expr && x.head === :(=) && (x = x.args[2])
        push!(ks, stmt_raise_kind(st, fr, pc, x, depth))
        ks[end] === :method && break
    end
    return isempty(ks) ? :unknown : _combine_raises(ks)
end
# what a call's inference at constants says of why a method of it raises: `:types` where Julia made none, or it returns;
# `:evaluated` where Julia ran the method at its constants, and it raised
function const_raise_kind(st::State, @nospecialize(info), mi::Core.MethodInstance, depth::Int)
    info isa CC.ConstCallInfo || return :types
    k = :types
    for r in info.results
        r === nothing && continue
        if r isa CC.ConcreteResult
            CC.get_ci_mi(r.edge) === mi && !isdefined(r, :result) && return :evaluated
            continue
        end
        r isa CC.ConstPropResult || return :unknown
        c = r.result
        (c.linfo === mi && c.result === Union{}) || continue
        es = Base.uniontypes(widenconst(CC.ignorelimited(c.exc_result)))
        any(E -> E !== Union{} && E <: MethodError, es) && return :method
        k = !any(E -> MethodError <: E, es) ? :purpose : c.overridden_by_const === nothing ? :unknown : raise_kind(st, c, depth + 1)
        k === :method && return k
    end
    return k
end
function split_raise_kind(st::State, @nospecialize(info), depth::Int)
    cinfo = info
    info isa CC.ConstCallInfo && (info = info.call)
    info isa CC.UnionSplitInfo || return :none
    cinfo === info || for i in info.split, mm in i.results.matches
        const_raise_kind(st, cinfo, CC.specialize_method(mm::Core.MethodMatch), depth) === :method && return :method
    end
    for i in info.split
        (isempty(i.results.matches) || !i.fullmatch) && return :method
        r, x = julia_rtx(st, i.atype, 60)
        r === Union{} || continue
        any(E -> E isa Type && E !== Union{} && E <: MethodError, Base.uniontypes(x)) && return :method
        any(E -> E isa Type && MethodError <: E, Base.uniontypes(x)) || continue
        _combine_raises(Symbol[raise_kind(st, CC.specialize_method(mm::Core.MethodMatch), depth + 1) for mm in i.results.matches]) === :method &&
            return :method
    end
    return :none
end
# a method of a statement's call that Julia ran at constants: its inference at them, or `nothing` where they are not read back
function evaluated_callee(st::State, fr::CC.InferenceState, x::Expr, mi::Core.MethodInstance)
    known = Any[]
    for a in x.args
        push!(known, a isa Core.SSAValue ? fr.ssavaluetypes[a.id] : a isa QuoteNode ? Const(a.value) :
            a isa GlobalRef ? (isdefinedglobal(a.mod, a.name) && isconst(a.mod, a.name) ? Const(getglobal(a.mod, a.name)) : Any) :
            !(a isa Core.SlotNumber) ? (a isa Expr ? Any : Const(a)) :
            a.id <= length(fr.result.argtypes) && !any(y -> y isa Expr && y.head === :(=) && y.args[1] == a, fr.src.code) ?
                fr.result.argtypes[a.id] : Any)
    end
    all(a -> a isa Const, known) || return nothing
    return known_callee(known_interp(st, mi), mi, known)
end
function stmt_raise_kind(st::State, fr::CC.InferenceState, pc::Int, @nospecialize(x), depth::Int)
    (x isa Expr && x.head === :call) || return :unknown
    g = x.args[1]
    # (the callee: a global, a constant, or a statement's value Julia typed as a constant)
    g isa Core.SSAValue && (t = fr.ssavaluetypes[g.id]; g = t isa Const ? QuoteNode(t.val) : g)
    f = g isa GlobalRef && isdefined(g.mod, g.name) ? getglobal(g.mod, g.name) : g isa QuoteNode ? g.value : g
    any(y -> y === f, PURPOSE_FNS) && return :purpose
    info = cinfo = fr.stmt_info[pc]
    info isa CC.ConstCallInfo && (info = info.call)
    mis = info isa CC.MethodMatchInfo ? CC.MethodMatchInfo[info] : info isa CC.UnionSplitInfo ? info.split : nothing
    mis === nothing && return :unknown
    ks = Symbol[]
    for i in mis
        r = i.results
        (isempty(r.matches) || !i.fullmatch) && return :method    # (no method takes it, or none covers it)
        for mm in r.matches
            mi = CC.specialize_method(mm::Core.MethodMatch)
            k = const_raise_kind(st, cinfo, mi, depth)
            k === :evaluated && (k = (c = evaluated_callee(st, fr, x, mi)) === nothing ? :unknown : raise_kind(st, c, depth + 1))
            push!(ks, k === :types ? raise_kind(st, mi, depth + 1) : k)
        end
    end
    return _combine_raises(ks)
end

const NOT_YET_FNS = Any[Base.broadcasted, Base.materialize, Base.Broadcast.instantiate, Base.invokelatest,
                        Core._call_latest, Base.Threads.threading_run]
const BY_METHODS_FNS = Any[applicable, hasmethod, Base.which, methods, Core._hasmethod]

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
# a call the library's machinery takes: every method Julia's lookup finds is the library's, or at a box
library_call(ms) = ms isa Vector && !isempty(ms) &&
    all(mm -> (x = (mm::Core.MethodMatch).method; within(x.module, TW) || at_box(x.sig)), ms)
is_box(@nospecialize(a)) = !(a isa Core.TypeofVararg) && is_box_type(widenconst(a))
is_box_type(@nospecialize(t)) = t isa DataType && t.name === DYNAMIC

# ------------------------------------------------------------------------- the entry: every call at a stand-in

# Default deny at the entry (the review of ne4, A1 to A4): every call whose types hold a stand-in anywhere (the callee,
# an argument, inside a constant, a `PartialStruct`, a `Type{…}`) is typed by the engine's own rules; Julia's native
# inference never answers there. The two entries of a call are `abstract_call_known` (a callee known as a constant) and
# `abstract_call_unknown` (any other callee); every call of Julia's inference, an iteration's of `_apply_iterate`
# among them, reaches one of them. A call whose types hold no stand-in is Julia's (it reads none), marked so.
# (the tripwire's controls, `FTA2_CONTROL=<names>`: `entry`, the entry routes no call to the engine's rules; `return_type`,
# Julia's `return_type` at a stand-in answered natively, as at ne4 (the review of ne4, A3); `library`, the library's
# function at an open value read by Julia's lookup at the stand-in, as at ne4 (A1). The tripwire must then find them.)
const CONTROL = Ref{Any}(nothing)   # (read from the process's environment at its first call, not the image's)
control(x::Symbol) = (c = CONTROL[]; c === nothing && (c = CONTROL[] = Symbol.(split(get(ENV, "FTA2_CONTROL", ""), ','))); x in c)
entry_off() = control(:entry)
function CC.abstract_call_known(interp::BoundsInterp, @nospecialize(f), arginfo::CC.ArgInfo, si::CC.StmtInfo,
                                sv::AbsIntState, max_methods::Int)
    st = interp.st
    entry_off() && return @invoke CC.abstract_call_known(interp::AbstractInterpreter, f, arginfo, si, sv, max_methods)
    outer = claim!(st, sv)
    prev = st.marking
    st.marking = outer
    try
        if f === Core.finalizer && length(arginfo.argtypes) == 3
            mark!(st, sv, :finalizer)
            st.marking = false
            return finalizer_call(interp, arginfo, sv, max_methods)
        end
        # (a builtin that runs code not known where it is typed; every other builtin runs none, or makes its call through
        # the entry: `_apply_iterate`, `invoke`, `invokelatest`, `modifyfield!` and the like)
        if any(x -> x === f, UNKNOWN_FNS) || f isa Core.OpaqueClosure
            st.sv = sv
            mark!(st, sv, :notyet)
            f isa Core.OpaqueClosure ? fault!(st, sv, :notyet, nothing, Msg("not yet: an opaque closure whose body is not known where it is called")) :
                                       unknown_way!(st, sv, f, arginfo.argtypes)
            return done(Any)
        end
        if !any(a -> holds(st, a), arginfo.argtypes)
            mark_none!(st, sv, arginfo.argtypes)
            st.marking = false
            # (Julia's code read asks its inference of a call: its answer is Julia's own, and the call is not run)
            if CC.is_return_type(f) && length(arginfo.argtypes) == 3 && julia_frame(st, sv) && arginfo.argtypes[3] isa Const
                T = arginfo.argtypes[3].val
                q = T isa DataType && T <: Tuple ? Tuple{widenconst(arginfo.argtypes[2]), T.parameters...} : nothing
                st.sv = sv
                q !== nothing && Base.isdispatchtuple(q) && return done(Const(julia_rt(st, q, max_methods)), Union{})
            end
            return @invoke CC.abstract_call_known(interp::AbstractInterpreter, f, arginfo, si, sv, max_methods)
        end
        st.sv = sv
        return call_at_standin(interp, st, f, arginfo, si, sv, max_methods)
    finally
        st.marking = prev
    end
end
# `Core.finalizer(f, x)` (open issue 341; the review of ne5, F3): Julia's runtime calls `f(x)` when `x` is collected. The
# module's code given to it is a call of `f` at `x`'s type, typed by the engine's rules as any call is (through the entry,
# at an open value or at concrete types); the call's information is the statement's, so that its frames are reached by
# their edges (Julia's `FinalizerInfo` records none). The statement's own result is `nothing`.
function finalizer_call(interp::BoundsInterp, arginfo::CC.ArgInfo, sv::AbsIntState, max_methods::Int)
    call = CC.abstract_call(interp, CC.ArgInfo(nothing, Any[arginfo.argtypes[2], arginfo.argtypes[3]]), CC.StmtInfo(false, false),
                            sv, max_methods)
    return CC.Future{CC.CallMeta}(call, interp, sv) do call, _, _
        return CC.CallMeta(Nothing, Any, CC.Effects(), call.info)
    end
end
# A splatted call of a callee whose type names no function: Julia types it `Any`, and makes no call
function CC.abstract_apply(interp::BoundsInterp, argtypes::Vector{Any}, si::CC.StmtInfo, sv::AbsIntState)
    st = interp.st
    if (own_frame(st, sv) || (julia_frame(st, sv) && !isempty(frame_given(st, sv)))) && length(argtypes) >= 3
        ft = argtypes[3]
        if !holds(st, ft) && !(ft isa Core.TypeofVararg) && (unknown_callee(ft) || (t = widenconst(ft); !(ft isa Const) && !(ft isa CC.PartialOpaque) &&
           t !== Union{} && !CC.callable_set_type(t) && !CC.isType(t) && (!isconcretetype(t) || t <: Core.Builtin)))
            st.sv = sv
            unknown_callee!(st, sv, ft, argtypes[3:end])
        end
    end
    return @invoke CC.abstract_apply(interp::AbstractInterpreter, argtypes, si, sv)
end
# A call of the module's own function that Julia's inference gave up on names no method: nothing of it was read.
was_read(call::CC.Future, interp::BoundsInterp, st::State, sv, fm, @nospecialize(at)) = CC.Future{CC.CallMeta}(call, interp, sv) do call, interp, sv
    call.info isa CC.NoCallInfo && call.rt === Any || return call
    st.sv = sv
    fault!(st, sv, :notyet, fm, Msg("not yet: a call of the module's own that inference did not read: ", at))
    return call
end
# The module's own function is read wherever it is called: a call whose result is not used is read as one whose result is
# (Julia's inference passes over a call whose types grow where nothing uses its result), and a method that inference gave no
# frame (a generator that raised), or read at wider types than the call's (a recursion whose types grow, which it stops
# following and leaves to dispatch), is not yet.
# (a call inside a cycle has no code to name yet: its frame is one of those in progress, and is read)
in_progress(sv::AbsIntState, m::Method) = !(sv isa CC.InferenceState) || any(x -> x isa CC.InferenceState && frame_method(x) === m, sv.callstack::Vector{AbsIntState})
# (Julia says so in a remark, at the call, before it reads the callee at the wider types)
CC.add_remark!(interp::BoundsInterp, sv::CC.InferenceState, s) =
    ((s === CC.RECURSION_MSG || s === CC.RECURSION_MSG_HARDLIMIT) && push!(interp.st.limited, sv); nothing)
read_si(si::CC.StmtInfo) = CC.StmtInfo(true, si.saw_latestworld)
function CC.abstract_call_method(interp::BoundsInterp, method::Method, @nospecialize(sig), sparams::Core.SimpleVector,
                                 hardlimit::Bool, si::CC.StmtInfo, sv::AbsIntState; kws...)
    st = interp.st
    candidate = st.allow_inner          # (a member's method at a call its contract types: no part of this frame's verdict)
    # (each argument's type stated: `@invoke` looks up and keeps a signature for every `sig` otherwise)
    r = @invoke CC.abstract_call_method(interp::AbstractInterpreter, method::Method, sig::Any, sparams::Core.SimpleVector, hardlimit::Bool,
                                        si::CC.StmtInfo, sv::AbsIntState; kws...)
    limited = sv in st.limited
    limited && delete!(st.limited, sv)
    candidate && return r
    (own_frame(st, sv) ? within(method.module, st.root) || !isempty(given_code(st, sig)) && st.reading !== nothing :
     julia_frame(st, sv) && !isempty(given_code(st, sig))) || return r
    return CC.Future{CC.MethodCallResult}(r, interp, sv) do r, interp, sv
        why = limited ? "a recursion of the module's own whose types grow, left to dispatch where inference stops following it: " :
              r.edge === nothing && r.rt !== Union{} && !in_progress(sv, method) ? "a method of the module's own that inference did not read (its generator raised, or is not run at these types): " : nothing
        if why !== nothing
            st.sv = sv
            fault!(st, sv, :notyet, method.module, Msg("not yet: ", why, sig))
        end
        return r
    end
end
# the statement's outermost call: the first call its evaluation makes (`abstract_eval_statement_expr` sets the claim)
function claim!(st::State, sv)
    (st.claim === sv && sv isa CC.InferenceState && st.claim_pc == sv.currpc) || return false
    st.claim = nothing
    return true
end
function CC.abstract_call_unknown(interp::BoundsInterp, @nospecialize(ft), arginfo::CC.ArgInfo, si::CC.StmtInfo,
                                  sv::AbsIntState, max_methods::Int)
    st = interp.st
    entry_off() && return @invoke CC.abstract_call_unknown(interp::AbstractInterpreter, ft, arginfo, si, sv, max_methods)
    outer = claim!(st, sv)
    prev = st.marking
    st.marking = outer
    try
        return unknown_at(interp, st, ft, arginfo, si, sv, max_methods)
    finally
        st.marking = prev
    end
end
# a call of a value known by a `Callable{A, S}` alone (`Z`) at arguments that may lie outside `A`: the box raises there
function outside_signature!(st::State, sv, @nospecialize(Z), argtypes::Vector{Any}, gargs::Vector{Any} = argtypes)
    As = Any[A for (A, _) in TW._signatures_of(Z) if A isa Type && !Base.has_free_typevars(A)]
    isempty(As) && return nothing
    T, G = CC.argtypes_to_type(argtypes[2:end]), CC.argtypes_to_type(gargs[2:end])
    for A in As
        (ask_below(st, T, A) || ask_below(st, G, A)) && return nothing
    end
    return fault!(st, sv, :nomethod, nothing, Msg("a call outside its Callable's signature ", length(As) == 1 ? As[1] : Tuple(As), ": ", CC.argtypes_to_type(argtypes)))
end
function unknown_at(interp::BoundsInterp, st::State, @nospecialize(ft), arginfo::CC.ArgInfo, si::CC.StmtInfo,
                    sv::AbsIntState, max_methods::Int)
    if !any(a -> holds(st, a), arginfo.argtypes)
        if own_frame(st, sv) || (julia_frame(st, sv) && !isempty(frame_given(st, sv)))
            st.sv = sv
            opaque_callee(ft) ? fault!(st, sv, :notyet, nothing, Msg("not yet: an opaque closure whose body is not known where it is called")) :
                unknown_callee(ft) ? unknown_callee!(st, sv, ft, arginfo.argtypes) :
                # (a value known by its `Callable` alone, a field's or an asserted one: held to its signature as the box is)
                foreach(t -> outside_signature!(st, sv, t, arginfo.argtypes), Base.uniontypes(widenconst(ft)))
        end
        mark_none!(st, sv, arginfo.argtypes)
        st.marking = false
        return @invoke CC.abstract_call_unknown(interp::AbstractInterpreter, ft, arginfo, si, sv, max_methods)
    end
    st.sv = sv
    if ft isa CC.PartialOpaque
        mark!(st, sv, :notyet)
        fault!(st, sv, :notyet, nothing, Msg("not yet: an opaque closure called at a value whose type holds a stand-in"))
        return done(Any)
    end
    # a callee known by a `Callable{A, S}` set (compiler §7.4): its declared signature, read at the generalization (Julia's
    # own test of the arguments against `A` meets the stand-in's identity)
    wft = widenconst(ft)
    # (a box of one: the signature is its trait's; a value known by an intersection that holds one: the signature as the code names it)
    B = isstandin(st, wft) ? st.bound[wft] : is_box(wft) && !isempty(TW._signatures_of(wft.parameters[1])) ? wft.parameters[1] :
        wft isa DataType && wft.name === ALL_NAME && !isempty(TW._signatures_of(wft)) ? wft : gen_of(st, wft)
    gargs = Any[gen_lat(st, a) for a in arginfo.argtypes]
    # (its result and its arguments are read at the stand-ins the bound names, where it names some)
    S = B === nothing ? nothing : (try something(CC.callable_result(B, arginfo.argtypes), CC.callable_result(B, gargs), Some(nothing)) catch; nothing end)
    if S !== nothing
        mark!(st, sv, :declared)
        # (a value known by its trait at the code's variables, `Callable{Tuple{T},R}`: its signature as the code names it, not generalized)
        outside_signature!(st, sv, wft isa DataType && TW._is_callable(wft) ? wft : B, arginfo.argtypes, gargs)
        row!(st, sv, :declared, CC.argtypes_to_type(arginfo.argtypes))
        return done(S)
    end
    atype = CC.argtypes_to_type(arginfo.argtypes)
    if !(Base.unwrap_unionall(atype) isa DataType)
        mark!(st, sv, :notyet)
        fault!(st, sv, :notyet, nothing, Msg("not yet: a call whose type is no tuple, at a stand-in: ", atype))
        return done(Any)
    end
    return CC.abstract_call_gf_by_type(interp, nothing, arginfo, si, atype, sv, max_methods)
end

# the special calls of `abstract_call_known` whose answer reads a type's identity, makes a type from a variable, writes a
# global or a field through an operation of its own, or reflects inference: refused at a stand-in (default deny)
const DENY_KNOWN = Any[Core.typename, TypeVar, UnionAll, Core.setglobal!, Core.swapglobal!, Core.setglobalonce!,
                       Core.replaceglobal!, Core.modifyglobal!, modifyfield!, Core.memoryrefmodify!,
                       Core.Intrinsics.atomic_pointermodify, Core.getglobal, Core.isdefinedglobal, Core.get_binding_type]
# the builtins whose own transfer function of Julia's reaches the engine's rules for each call or answer it makes
# (`_apply_iterate` iterates and calls through the entry; `invoke`, `applicable`, `hasmethod`: the engine's; `throw`:
# `Union{}` at every type; `finalizer`: the engine's, `finalizer_call`, before any of these)
const SPECIAL_BUILTINS = Any[Core._apply_iterate, invoke, applicable, Core._hasmethod, throw, Core.throw_methoderror,
                             Core.finalizer]
# Julia's functions whose answer is a value's type, the same at every type under the bound (as `typeof`)
const TYPEOF_FNS = Any[Core._typeof_captured_variable, Core.Typeof]

# What Julia's `return_type` gives in its own code at an open value (`[Float64(x) for x in v]` makes its array by it): where Julia types the
# call, read at every type under the bound, with one concrete type, that type, or none at a member where the call always raises.
function reflected(st::State, argtypes::Vector{Any}, max_methods::Int)
    t = argtypes[end]
    T = t isa Const ? t.val : CC.isType(t) ? t.parameters[1] : nothing
    (length(argtypes) == 3 && T isa DataType && T <: Tuple) || return Type
    rt = julia_rt(st, first(generalized(st, Tuple{widenconst(argtypes[2]), T.parameters...})), max_methods)
    return rt === Union{} ? Const(rt) : isconcretetype(rt) && !CC.iskindtype(rt) ? Union{Type{Union{}}, Type{rt}} : Type
end
function call_at_standin(interp::BoundsInterp, st::State, @nospecialize(f), arginfo::CC.ArgInfo, si::CC.StmtInfo,
                         sv::AbsIntState, max_methods::Int)
    argtypes = arginfo.argtypes
    la = length(argtypes)
    if any(x -> x === f, DENY_KNOWN) ||
       ((f === Core.getfield || f === Core.isdefined) && CC.argtypes_are_actually_getglobal(argtypes))
        mark!(st, sv, :deny)
        julia_frame(st, sv) && any(x -> x === f, (Core.typename, TypeVar, UnionAll)) ||
            fault!(st, sv, :builtin, Core, Msg(f, " at ", CC.argtypes_to_type(argtypes), ": not the same at every type under the bound (default deny)"))
        return done(Any)
    end
    # (the control `return_type`: Julia's own transfer function at the stand-in, as at ne4, unmarked)
    CC.is_return_type(f) && control(:return_type) && (st.marking = false;
        return @invoke CC.abstract_call_known(interp::AbstractInterpreter, f, arginfo, si, sv, max_methods))
    if CC.is_return_type(f)
        # (the review of ne4, A3: inference reflected at the stand-in's identity, then folded)
        mark!(st, sv, :deny)
        julia_frame(st, sv) && return done(reflected(st, argtypes, max_methods))
        fault!(st, sv, :builtin, Core, Msg("return_type at ", CC.argtypes_to_type(argtypes), ": inference reflected at a stand-in, not the same at every type under the bound (default deny)"))
        return done(Any)
    end
    if f isa Core.Builtin
        if any(x -> x === f, SPECIAL_BUILTINS)
            mark!(st, sv, :special)
            return @invoke CC.abstract_call_known(interp::AbstractInterpreter, f, arginfo, si, sv, max_methods)
        end
        # every other builtin: the table of builtins (`abstract_call_builtin`, `builtin_tfunction`); marked where the table
        # answered it
        h0 = st.table_hits
        r = @invoke CC.abstract_call_known(interp::AbstractInterpreter, f, arginfo, si, sv, max_methods)
        st.table_hits > h0 && mark!(st, sv, :builtin)
        return r
    end
    if f === Core.:(!==) && la == 3
        mark!(st, sv, :test)
        c = CC.abstract_call_builtin(interp, ===, CC.ArgInfo(arginfo.fargs, Any[Const(===), argtypes[2], argtypes[3]]), sv)
        return done(c isa CC.Conditional ? CC.Conditional(c.slot, c.elsetype, c.thentype) : c isa Const ? Const(!c.val) : Bool)
    elseif f === (!) && la == 2 && (c = argtypes[2]; c isa CC.Conditional || (c isa Const && c.val isa Bool))
        # (`!isnothing(x)`: what the test told, the other way round)
        mark!(st, sv, :test)
        return done(c isa Const ? Const(!c.val) : CC.Conditional(c.slot, c.elsetype, c.thentype))
    elseif f === Core.:(>:) && la == 3
        # (Julia's `>:` is `<:` with its arguments swapped: the table's `<:`)
        mark!(st, sv, :test)
        return done(subtype_answer(st, argtypes[3], argtypes[2]))
    elseif f isa Core.OpaqueClosure
        mark!(st, sv, :notyet)
        fault!(st, sv, :notyet, nothing, Msg("not yet: an opaque closure called at a value whose type holds a stand-in"))
        return done(Any)
    elseif any(x -> x === f, TYPEOF_FNS) && la == 2
        mark!(st, sv, :uniform)
        a = argtypes[2]
        a isa Const && a.val isa Type && !Base.has_free_typevars(a.val) && return done(Const(Type{a.val}))
        return done(julias(interp, typeof, Any[a], sv))
    end
    # every other function: the call rule
    return CC.abstract_call_gf_by_type(interp, f, arginfo, si, CC.argtypes_to_type(argtypes), sv, max_methods)
end

# A callee whose type holds a stand-in and names no owner: a stand-in called as a function, a stand-in's type object called
# as a constructor, a union or a `UnionAll` of them
function callee_unknown(st::State, @nospecialize(kft))
    holds_standin(st, kft) || return false
    isstandin(st, kft) && return true
    if kft isa DataType && kft.name === Type.body.name
        X = Base.unwrap_unionall(kft.parameters[1])
        return !(X isa DataType) || isstandin(st, X)
    end
    return !(kft isa DataType)
end

# `Union{}` at the stand-in where the lookup under the bound finds a method (the review of ne4, A1 (c)): the call raises
# at the stand-in and may return under the bound, a fault, typed at the generalization's `Any`
function bottom_checked(interp::BoundsInterp, st::State, sv, call::CC.Future, @nospecialize(atype), @nospecialize(fm))
    return CC.Future{CC.CallMeta}(call, interp, sv) do call, interp, sv
        call.rt === Union{} || return call
        st.sv = sv
        _, _, G = under_bound(st, atype)
        ms = matches(G)
        (ms isa Vector && isempty(ms)) && return call
        fault!(st, sv, :nomethod, fm, Msg("raises at the stand-in and may return under the bound: ", atype))
        return CC.CallMeta(Any, Any, CC.Effects(), call.info)
    end
end

# whether every variable of a struct's family is a type for sure: its bound says so, or it is an array's element type
function types_alone(@nospecialize(T))
    u = Base.unwrap_unionall(T)::DataType
    while T isa UnionAll
        (T.var.ub !== Any || TW._declared_bound(T.var, T.body) !== nothing || (u.name === Array.body.body.name && u.parameters[1] === T.var)) || return false
        T = T.body
    end
    return true
end
# `Type{X}` at a type `X` in full, `Type{Vector}` too: one value, though Julia calls its type abstract
# the number of a call's arguments, the function among them; 0 where it is open
nargs(argtypes::Vector{Any}) = any(a -> a isa Core.TypeofVararg, argtypes) ? 0 : length(argtypes)
names_a_type(@nospecialize(T)) = T isa DataType && T.name === Type.body.name && !(T.parameters[1] isa TypeVar) && !Base.has_free_typevars(T.parameters[1])
# any number of elements, two of them of two types
function abstract_rest(st::State, p::Core.TypeofVararg, key)
    X, Y = abstract_place(st, p.T, key), abstract_place(st, p.T, Inside(key, :other))
    return X === nothing ? nothing : X === p.T ? p : Vararg{Union{X, Y}}
end
# An own call at an argument neither open nor concrete, settled (open issue 325; the review of ne4, A5): each abstract
# place read at a fresh stand-in under its type, one per place of the call's type, as a split's arm is read: a union and a
# tuple at each member, a concrete type as itself; `nothing` where no stand-in stands under a place's type
function abstract_place(st::State, @nospecialize(T), key)
    (T === Union{} || isconcretetype(T) || names_a_type(T)) && return T
    if T isa Union
        a = abstract_place(st, T.a, Inside(key, 1)); a === nothing && return nothing
        b = abstract_place(st, T.b, Inside(key, 2)); b === nothing && return nothing
        return Union{a, b}
    end
    if T isa DataType && T.name === Tuple.name
        ps = Any[]
        for (i, p) in enumerate(T.parameters)
            q = p isa Core.TypeofVararg ? abstract_rest(st, p, Inside(key, i)) : abstract_place(st, p, Inside(key, i)); q === nothing && return nothing
            push!(ps, q)
        end
        return Tuple{ps...}
    end
    T isa UnionAll && open_tuple(T) && return T
    # a struct family (a concrete struct's `UnionAll`): at fresh stand-ins for its variables, `Vector{T} where T <: Num` at a `Vector{S}`;
    # where a variable may be a value, not a type (`HasShape{N} where N`: nothing bounds it), as Julia reads it, at the place's own type
    u = Base.unwrap_unionall(T)
    if T isa UnionAll && u isa DataType && !isabstracttype(u) && u.name !== Tuple.name && u.name !== Type.body.name
        types_alone(T) || return T
        X = narrow_to!(st, key, T)
        return X === nothing ? T : X
    end
    if T === Any
        return get!(st.tabs.fresh, (key, T)) do
            S = TW.Opaque{fresh_number(key, T)}
            st.bound[S] = Any
            S
        end
    end
    representable(T) || return nothing
    return narrow_to!(st, key, T)
end
function abstract_args(st::State, argtypes::Vector{Any}, @nospecialize(atype))
    out = copy(argtypes)
    changed = false
    k = call_level(st, atype)
    k === nothing && return nothing, atype
    for i in 2:length(argtypes)
        a = argtypes[i]
        a isa Const && continue
        va = a isa Core.TypeofVararg
        T = va ? Base.unwrapva(a) : widenconst(a)
        (isconcretetype(T) || names_a_type(T)) && continue
        (known_by_set(st, T) || is_box_type(T)) && continue
        X = va ? abstract_rest(st, a, CallPlace(k, i)) : abstract_place(st, T, CallPlace(k, i))
        X === nothing && return nothing, T
        (X === T || X === a) && continue
        out[i] = X
        changed = true
    end
    return changed ? out : argtypes, nothing
end

# A value known by a trait at the code's variables (`x::Tr{U}`, an item of a `Vector{Tr{U}}`) at a call of the module's own: some member,
# read at a fresh stand-in under the trait, one for each place (two such values are of two types). (With no variable in its trait it is
# read as every value known by its set.)
function members_args(st::State, argtypes::Vector{Any}, @nospecialize(atype))
    out = argtypes
    for i in 2:length(argtypes)
        a = argtypes[i]
        (a isa Const || a isa Core.TypeofVararg) && continue
        T = widenconst(a)
        # (no stand-in stands under an intersection, traits T-200: the value as it is)
        (T isa DataType && isabstracttype(T) && TW._istrait_type(T) && T.name !== ALL_NAME) || continue
        holds_standin(st, T) || continue
        k = call_level(st, atype)
        X = k === nothing ? nothing : narrow_to!(st, CallPlace(k, i), T)
        X === nothing && continue
        out === argtypes && (out = copy(argtypes))
        out[i] = X
    end
    return out
end

# An argument beside an open value that is neither open nor concrete (`Any`, a field's), and no value known by its trait: where a method
# takes a part of its type Julia dispatches at run time, a fault as at a call of no open value; else it is read as there, at a
# fresh stand-in under its type.
function settled_args(st::State, sv, @nospecialize(fm), argtypes::Vector{Any}, @nospecialize(atype))
    out = argtypes
    for i in 2:length(argtypes)
        a = argtypes[i]
        (a isa Const || a isa Core.TypeofVararg) && continue
        T = widenconst(a)
        # (a trait's value at the code's variables: `members_args`)
        (all(t -> isconcretetype(t) || names_a_type(t) || (holds_standin(st, t) && TW._istrait_type(t)), Base.uniontypes(T)) || known_by_set(st, a) || is_box(a)) && continue
        ms = matches(under_bound(st, atype)[3])
        us = filter(!isconcretetype, Base.uniontypes(T))
        if !(ms isa Vector) || any(mm -> (P = place_type((mm::Core.MethodMatch).method, i); any(u -> (g = first(generalize(st, u)); !ask_below(st, g, P) && ask_meet(st, g, P) !== Union{}), us)), ms)
            fault!(st, sv, :dispatch, fm, Msg("left to dispatch at the module's own function: ", atype, " (a method takes a part of ", T, ")"))
            return nothing
        end
        k = call_level(st, atype)
        X = k === nothing ? nothing : abstract_place(st, T, CallPlace(k, i))
        X === nothing && (fault!(st, sv, :notyet, fm, Msg("not yet: an own call at an abstract argument no stand-in stands under: ", T)); return nothing)
        X === T && continue
        out === argtypes && (out = copy(argtypes))
        out[i] = X
    end
    return out
end

# **A value read at the box of its trait is some member.** An argument `x::A` is read at `Dynamic{A}`, and the code runs with a member
# as it is: a test of its type, and a method that asks for one member or another trait, may take it. So at a call of the module's own
# that a further method takes at some member, the value is read at a fresh stand-in under the trait, and each arm with it; where every
# member goes the box's way, at the box. (Under an intersection no stand-in stands, traits T-200: not yet.)
function boxes_opened(st::State, sv, @nospecialize(fm), argtypes::Vector{Any}, @nospecialize(atype))
    out = argtypes
    ks = Int[i for i in 2:length(argtypes) if boxed_type(argtypes[i]) !== nothing]
    isempty(ks) && return out
    ts = Any[a isa Core.TypeofVararg ? a : CC.argtypes_to_type(Any[a]).parameters[1] for a in argtypes]
    all(t -> !(t isa Core.TypeofVararg), ts) || return out
    at(i) = (D = boxed_type(argtypes[i]); is_box(argtypes[i]) ? D.parameters[1] : TypeVar(:T, D.parameters[1]))
    vs = Any[i in ks ? at(i) : t for (i, t) in enumerate(ts)]
    wide = Tuple{Any[v isa TypeVar ? Type{v} : v for v in vs]...}
    for v in vs; v isa TypeVar && (wide = UnionAll(v, wide)); end
    here = matches(under_bound(st, atype)[3])
    ms = matches(under_bound(st, wide)[3])
    ms isa Vector && here isa Vector || return out
    # (an operation at a value of its trait: the contract says it of every member, whose own methods are entries)
    TW._is_operation_fn(atype_fn(atype)) && library_call(here) && return out
    for mm in ms
        m = (mm::Core.MethodMatch).method
        for i in ks
            D, P = boxed_type(argtypes[i]), place_type(m, i)
            X = D.parameters[1]
            of(@nospecialize(T)) = first(generalize(st, is_box(argtypes[i]) ? T : Type{T}))
            (ask_below(st, of(X), P) || ask_below(st, of(D), P)) && continue
            out === argtypes && (out = copy(argtypes))
            out[i] === argtypes[i] || continue
            k = call_level(st, atype)
            S = k === nothing ? nothing : narrow_to!(st, CallPlace(k, i), X)
            if S === nothing
                fault!(st, sv, :notyet, fm, Msg("not yet: a member of ", X, " at a method that takes some of them, ", m.sig))
                return argtypes
            end
            out[i] = is_box(argtypes[i]) ? S : Const(S)
        end
    end
    return out
end
# the trait that a value of a type is known by: a box's, a stand-in's bound, or the trait itself
function trait_of(st::State, @nospecialize(t))
    is_box_type(t) && return t.parameters[1]
    X = isstandin(st, t) ? st.bound[t] : t
    return X isa DataType && (TW._istrait_type(X) || is_all(X)) && !Base.has_free_typevars(X) ? X : nothing
end
atype_fn(@nospecialize(atype)) = (Base.unwrap_unionall(atype)::DataType).parameters[1]
# the box that a value, or a type, is read at (`x`, and `T`, at `x::T` with `T <: A`)
function boxed_type(@nospecialize(a))
    a isa Core.TypeofVararg && return nothing
    is_box(a) && return widenconst(a)
    return a isa Const && is_box_type(a.val) ? a.val : nothing
end
# (in the module's own frames: a test of a value read at its box, or of its type, answered for the members)
as_member(st::State, @nospecialize(u)) = first(generalize(st, is_box_type(u) ? u.parameters[1] : u))
function member_test(st::State, sv, @nospecialize(f), argtypes::Vector{Any}, fargs)
    nargs(argtypes) == 3 && own_frame(st, sv) || return nothing
    a, b = argtypes[2], argtypes[3]
    (a isa Core.TypeofVararg || b isa Core.TypeofVararg) && return nothing
    boxes(@nospecialize(x)) = !(x isa Const) && any(is_box_type, Base.uniontypes(widenconst(x)))
    if f === isa || f === typeassert
        (boxes(a) && b isa Const && b.val isa Type && !names_box(b.val) && !holds_standin(st, b.val)) || return nothing
        us = Base.uniontypes(widenconst(a))
        all(u -> ask_below(st, as_member(st, u), b.val), us) && return f === isa ? Const(true) : a
        none = all(u -> ask_meet(st, as_member(st, u), b.val) === Union{}, us)
        f === isa && none && return Const(false)
        if f === typeassert
            none && return Union{}
            x = refined(st, us, b.val)
            return x === nothing ? b.val : x[1]
        end
        c = fargs isa Vector{Any} ? test_branch(st, sv, fargs[2], a, b.val) : nothing
        return c === nothing ? Bool : c
    elseif f === (===)
        if a isa Const && b isa Const
            return a.val isa Type && b.val isa Type && (names_box(a.val) || names_box(b.val)) ? Bool : nothing
        end
        boxes(a) || boxes(b) || return nothing
        A, B = widenconst(a), widenconst(b)
        all(u -> all(w -> ask_meet(st, as_member(st, u), as_member(st, w)) === Union{}, Base.uniontypes(B)), Base.uniontypes(A)) && return Const(false)
        fargs isa Vector{Any} || return Bool
        c = something(egal_branch(st, sv, fargs[2], a, b), egal_branch(st, sv, fargs[3], b, a), Some(nothing))
        return c === nothing ? Bool : c
    elseif f === (<:)
        (a isa Const && b isa Const && a.val isa Type && b.val isa Type && (names_box(a.val) || names_box(b.val))) || return nothing
        return !names_box(b.val) && (ask_below(st, a.val, b.val) || ask_below(st, as_member(st, a.val), b.val)) ? Const(true) : Bool
    end
    return nothing
end
# the types of a value in a test's branch, and out of it: of each what `T` holds, and what it does not (a box at the trait's part of `T`);
# nothing where no type says it
function refined(st::State, us, @nospecialize(T))
    then = other = Union{}
    for u in us
        g = as_member(st, u)
        if ask_below(st, g, T)
            then = Union{then, u}
            continue
        end
        other = Union{other, u}
        # (a member of one trait tested against another)
        if isstandin(st, u) && (is_all(T) || TW._istrait_type(T)) && trait_of(st, u) !== nothing
            ask_meet(st, bound_of(st, u), T) === Union{} || (then = Union{then, asserted(st, u, T)})
            continue
        end
        for I in Base.uniontypes(ask_meet(st, is_box_type(u) ? u.parameters[1] : isstandin(st, u) ? bound_of(st, u) : g, T))
            I === Union{} && continue
            # (a type no stand-in stands under: no refinement, the branch is read at the value's own type)
            I = tied(st, is_box_type(u) ? u.parameters[1] : isstandin(st, u) ? st.bound[u] : u, I)
            n = is_box_type(u) ? (isconcretetype(I) ? I : I isa DataType && (TW._istrait_type(I) || is_all(I)) ? Core.Dynamic{I} : narrow_to!(st, u, I)) :
                isstandin(st, u) ? narrow_to!(st, u, I) : !holds_standin(st, u) || isconcretetype(I) ? I : nothing
            n === nothing && return nothing
            then = Union{then, n}
        end
    end
    return then, other
end

# ------------------------------------------------------------------------- what a call asks (one rule for every way)

# **What a checked package runs is either read by its check or asks an obligation of its owner; nothing runs that is
# neither.** A call of another owner's function runs the methods Julia's own code of the call reaches: a function given to
# `map`, `==` of a type given to `in`, a method an `invoke` names. So each method, not Julia's, at which the edges of that
# code first leave Julia is asked (`owner_asks!`), as at a call of it: of its owner's check, or, a method of the module's
# own, that this check reads it at its declared types (an entry). Where the edges do not say what runs, the call is not
# yet: Julia's code leaves a call to dispatch (its effect `nodyncall`), or keeps a function it was given for later.
struct Reach
    methods::Vector{Method}                 # the first methods, not Julia's, on each path of the code's edges
    insts::Vector{Core.MethodInstance}      # and the types they run at
    called::Vector{Any}                     # the types of the functions called there
    lacks::Vector{Tuple{Any,Bool}}          # the calls in Julia's code, at types not all Julia's, that no method takes; whether every run of a frame ends there
    complete::Bool                          # no call is left to dispatch on a path that returns
    keeps_none::Bool                        # it has no effect outside: what it was given is in its result or nowhere
end
const REACH = IdDict{Core.CodeInstance,Reach}()
const NO_REACH = IdSet{Core.CodeInstance}()       # Julia's code whose edges never leave Julia, each call with its method (a code instance's edges stay)
callee_type(@nospecialize(sig)) = (ps = (Base.unwrap_unionall(sig)::DataType).parameters;
    ps[1] === typeof(Core.kwcall) && length(ps) >= 3 ? ps[3] : ps[1])
const NONE_TAKES = (Ref(UInt(0)), IdDict{Any,Bool}())       # (a call's type => whether no method takes it, in that world)
function taken_by_none(@nospecialize(s))
    w, D = NONE_TAKES
    world = Base.get_world_counter()
    w[] == world || (empty!(D); w[] = world)
    return get!(() -> (ms = matches(lookup(s, 1, world)); ms isa Vector && isempty(ms)), D, s)
end
# (a lookup that found less than the call may be is an edge at the method table)
taken_by_none(edges, i::Int) = edges[i] === Core.methodtable && !all_julias(edges[i-1]) && taken_by_none(edges[i-1])
any_taken_by_none(c::Core.CodeInstance) = any(i -> taken_by_none(c.edges, i), 2:length(c.edges))
# such calls, each with whether its frame never returns: every run that gets there ends (else it may be one arm of several)
function taken_by_none!(lacks::Vector{Tuple{Any,Bool}}, c::Core.CodeInstance)
    for i in 2:length(c.edges)
        taken_by_none(c.edges, i) || continue
        add_lack!(lacks, c.edges[i-1], c.rettype === Union{})
    end
    return nothing
end
function add_lack!(lacks::Vector{Tuple{Any,Bool}}, @nospecialize(s), certain::Bool)
    k = findfirst(l -> l[1] == s, lacks)
    k === nothing ? push!(lacks, (s, certain)) : certain && (lacks[k] = (s, true))
    return nothing
end
function all_julias(@nospecialize(t), d::Int = 0)
    d > 8 && return true
    t isa Union && return all_julias(t.a, d + 1) && all_julias(t.b, d + 1)
    t isa UnionAll && return all_julias(t.body, d + 1)
    t isa DataType || return true
    return is_julias(t.name.module) && all(p -> all_julias(p, d + 1), t.parameters)
end
function reach_of(ci::Core.CodeInstance)
    return get!(REACH, ci) do
        ms = Method[]; insts = Core.MethodInstance[]; called = Any[]; lacks = false
        known = true
        seen = IdSet{Any}()
        work = Any[ci]
        while !isempty(work)
            x = pop!(work)
            (x in seen || x in NO_REACH) && continue
            push!(seen, x)
            mi = x isa Core.CodeInstance ? CC.get_ci_mi(x) : x::Core.MethodInstance
            m = mi.def
            # (a membership the code rests on: an edge, and no call)
            m isa Method && callee_type(m.sig) === typeof(Core.implements) && continue
            if m isa Method && !julias_code(m)
                any(y -> y === m, ms) || push!(ms, m)
                push!(insts, mi)
                push!(called, callee_type(mi.specTypes))
                continue
            end
            m isa Method && !is_julias(m.module) && push!(called, callee_type(mi.specTypes))     # (an implicit constructor: read here, and called)
            # (an instance where an edge names no code: a call inside a cycle, or one whose code Julia made since)
            c = x isa Core.CodeInstance ? x : owned_ci(mi, nothing)
            if c === nothing || !isdefined(c, :edges)
                known = false
            elseif c === x
                push_edges!(work, c.edges)
                lacks |= any_taken_by_none(c)
            else
                push!(work, c)
            end
        end
        known && isempty(called) && !lacks && foreach(x -> x isa Core.CodeInstance && push!(NO_REACH, x), seen)
        e = CC.decode_effects(ci.ipo_purity_bits)
        TRACE[] && trace(:reach, (CC.get_ci_mi(ci).specTypes, known, length(seen), called))
        Reach(ms, insts, called, lacks ? lacks_through!(Tuple{Any,Bool}[], ci) : Tuple{Any,Bool}[], known && CC.is_nodyncall(e) && CC.is_nortsite(e), CC.is_effect_free(e))
    end
end

# the calls that no method takes in a call's code, through Julia's. (Along the code each edge names: what a frame does at the constants it is
# called with, a field's name, is not what its instance does at any.)
function lacks_through!(lacks::Vector{Tuple{Any,Bool}}, ci::Core.CodeInstance)
    seen = IdSet{Any}()
    work = Any[ci]
    while !isempty(work)
        x = pop!(work)
        (x in seen || x in NO_REACH) && continue
        push!(seen, x)
        m = (x isa Core.CodeInstance ? CC.get_ci_mi(x) : x::Core.MethodInstance).def
        m isa Method && !julias_code(m) && continue
        c = x isa Core.CodeInstance ? x : owned_ci(x, nothing)
        (c === nothing || !isdefined(c, :edges)) && continue
        taken_by_none!(lacks, c)
        foreach(e -> e isa Union{Core.CodeInstance,Core.MethodInstance} && push!(work, e), c.edges)
    end
    return lacks
end

# The code a type gives a call: the functions, types (their constructors) and callable structs of any package in it, the
# module's own among them, at any depth of its parameters
function given_code(st::State, @nospecialize(t))
    h = get(st.tabs.given, t, nothing)
    if h === nothing
        # (no closure over the type: each type would be a closure type of its own, compiled at its first call)
        prev, out, R = st.sink, Any[], Any[]
        st.sink = R
        try _given!(out, st, t, 0) finally st.sink = prev end
        h = st.tabs.given[t] = (out, R)
    end
    isempty(h[2]) || push!(reads_of(st), h[2])
    return h[1]
end
function _given!(out::Vector{Any}, st::State, @nospecialize(t), d::Int)
    d > 8 && return
    if t isa Union
        _given!(out, st, t.a, d + 1); _given!(out, st, t.b, d + 1); return
    end
    t isa UnionAll && return _given!(out, st, t.body, d + 1)
    t isa Core.TypeofVararg && return isdefined(t, :T) ? _given!(out, st, t.T, d + 1) : nothing
    t isa DataType || return
    if t.name === Type.body.name
        X = Base.unwrap_unionall(t.parameters[1])
        X isa DataType && !is_julias(X.name.module) && !TW._istrait_type(X) && push!(out, t)
        return
    end
    isstandin(st, t) && !isempty(TW._signatures_of(Base.unwrap_unionall(st.bound[t]))) && (push!(out, t); return)
    code = !is_julias(t.name.module) && (t <: Function || (isconcretetype(t) && !isstandin(st, t) && callable(st, t)))
    code && push!(out, t)
    # (a package's struct that is not callable, `Event{F <: Callable{A,R}}`, gives none that it keeps under a trait: only the package's
    # own methods call it, each read at the trait; `Dynamic{Callable{A,R}}` in that place gives none either, nor a wrapper there)
    keeps = !code && !is_julias(t.name.module) && isconcretetype(t) && !isstandin(st, t)
    for (i, q) in enumerate(t.parameters)
        keeps && (isstandin(st, q) || kept_at_signature(t, i, q)) || _given!(out, st, q, d + 1)
    end
    return
end
# whether a wrapper stands at a struct's parameter bounded by a `Callable{A, S}`: read at that signature where the struct is made
function kept_at_signature(t::DataType, i::Int, @nospecialize(q))
    q isa DataType && q.name === COMPILED || return false
    b = Base.unwrap_unionall((Base.unwrap_unionall(t.name.wrapper)::DataType).parameters[i])
    b isa TypeVar && (b = Base.unwrap_unionall(b.ub))
    return b isa DataType && !isempty(TW._signatures_of(b))
end
callable(st::State, @nospecialize(t)) = (ms = matches(ask_lookup(st, Tuple{t, Vararg{Any}}, 60)); !(ms isa Vector && isempty(ms)))
# whether a type names another at any depth of its parameters
function names(@nospecialize(t), @nospecialize(g), d::Int = 0)
    t === g && return true
    d > 8 && return false
    t isa Union && return names(t.a, g, d + 1) || names(t.b, g, d + 1)
    t isa UnionAll && return names(t.body, g, d + 1)
    t isa DataType || return false
    g isa DataType && g.name === Type.body.name && t.name !== g.name && t === g.parameters[1] && return true
    for q in t.parameters; names(q, g, d + 1) && return true; end
    return false
end
names_box(@nospecialize(t), d::Int = 0) = d < 8 && (t isa Union ? names_box(t.a, d + 1) || names_box(t.b, d + 1) : t isa UnionAll ? names_box(t.body, d + 1) :
    t isa DataType && (t.name === DYNAMIC || any(q -> names_box(q, d + 1), t.parameters)))
# whether a value of this type can hold a function or a type no one sees in it
holds_unseen(@nospecialize(t)) = !(isbitstype(t) || t === String || t === Symbol || t === Union{} ||
    (t isa Union && !holds_unseen(t.a) && !holds_unseen(t.b)) ||
    (t isa DataType && (t.name === Type.body.name || (t <: Array && !holds_unseen(eltype(t))))))

# whether this check reads the module's own method at its declared types: an entry of it, or read by the check of another
# module of the package
read_here(st::State, m::Method) = m in st.ms || read_by_check(m) ||
    m in (get!(() -> IdSet{Any}(bounds_entries(st.mod)), st.tabs.entries, st.mod)::IdSet{Any})

# a method the library's macros wrote: a membership (`Core.implements`)
of_library(m::Method) = (Base.unwrap_unionall(m.sig)::DataType).parameters[1] === typeof(Core.implements)
# **Julia's implicit constructors are Julia's code over the field types,** in whichever package the struct stands: they
# convert each argument to its field's type and make the struct, so what a call of one rests on is those conversions, and
# it is read at the call as Julia's code is. A constructor someone wrote is its owner's.
julias_code(m::Method) = is_julias(m.module) || implicit_ctor(m)
implicit_ctor(m::Method) = get!(() -> _implicit_ctor(m), IMPLICIT, m)
const IMPLICIT = IdDict{Method,Bool}()
# told by its body, which Julia makes from the type itself: a written one names its type through the module
function _implicit_ctor(m::Method)
    c = Base.unwrap_unionall((Base.unwrap_unionall(m.sig)::DataType).parameters[1])
    (c isa DataType && c.name === Type.body.name && !isdefined(m, :generator)) || return false
    code = (Base.uncompressed_ast(m)::Core.CodeInfo).code
    self(x) = x === Core.SlotNumber(1) || (x isa Core.SSAValue && Meta.isexpr(code[x.id], :call) && code[x.id].args[1] == GlobalRef(Core, :apply_type) &&
                                          code[x.id].args[2] isa Type)
    made = false
    for s in code
        Meta.isexpr(s, :(=)) && (s = s.args[2])
        s isa Union{Core.SlotNumber, Core.SSAValue, Core.GotoNode, Core.GotoIfNot, Core.ReturnNode} && continue
        s isa Expr || return false
        if s.head === :new
            self(s.args[1]) || return false
            made = true
        elseif s.head === :call
            f = s.args[1]
            f == GlobalRef(Core, :fieldtype) ? (self(s.args[2]) || return false) :
                f == GlobalRef(Core, :apply_type) || f == GlobalRef(Core, :isa) || f == GlobalRef(Base, :convert) || return false
        elseif s.head !== :static_parameter
            return false
        end
    end
    return made
end
# One method a call runs, asked of its owner (`fm`: the owner of the called function; `by`: how the call reaches it)
function owner_asks!(st::State, sv, @nospecialize(fm), @nospecialize(atype), m::Method, by = "")
    (julias_code(m) || of_library(m)) && return true
    if within(m.module, st.root)
        read_here(st, m) && return true
        (Base.unwrap_unionall(atype)::DataType).parameters[1] isa Union &&
            (fault!(st, sv, :notyet, fm, Msg("not yet: a call of one of several functions, one of them the module's own (write each function's call in its branch): ", atype)); return false)
        fault!(st, sv, :notyet, fm, Msg("not yet: a method of the module's own, no entry of its check, run by another owner's code (call it from the module's own code, a loop in place of `map`): ",
                                        m.sig, ", at ", atype))
        return false
    end
    P = TW._package_root(m.module)
    asked!(st, :passed, P)
    asked!(st, :discharged, m)
    if !passed(m.module)
        # (a package whose check refused it: the obligation fails; a package never checked: not yet)
        checked(P) === false ?
            fault!(st, sv, :obligation, fm, Msg("an obligation on another package's code whose check refused it: ", atype, by, why_ended(m.module))) :
            fault!(st, sv, :notyet, fm, Msg("not yet: an obligation on another package's code that no check discharged: ", atype, by))
        return false
    elseif !discharged(m)
        # a package whose check passed discharges an obligation on the methods its check read (its entries and what they
        # reach), not on a method no entry reaches (the review of FT-S3, V3); a method of a third package at this one's
        # function (a package extension's) is discharged by its own package's pass
        fault!(st, sv, :obligation, fm, Msg("an obligation on another package's method that its check did not read (no entry reaches it): ", atype, by))
        return false
    end
    return true
end

# **Whose method is this** (findings 664, 712). A method that a call at an open value may run, by a third package (not the caller's, nor the
# function's) at a type of its own that the call does not name: the method answers for itself, and no verdict of the caller's asks for it, whether
# it is there yet or not. What it answers by: at a member of the operation's trait the contract, where it is defined (`held!`); a declared function's
# method its declaration, there too; an undeclared function's is what the call's named residual stands for, and the check that knows the types reads it.
function answers_for_itself(st::State, @nospecialize(atype), m::Method, @nospecialize(sig))
    ps = (Base.unwrap_unionall(sig)::DataType).parameters
    (is_julias(m.module) || ps[1] === typeof(Core.implements)) && return false
    P = TW._package_root(m.module)
    P === TW._package_root(st.root) && return false
    fm = fn_module(ps[1] === typeof(Core.kwcall) && length(ps) >= 3 ? ps[3] : ps[1])
    fm isa Module && within(fm, P) && return false
    for i in 2:length(ps)
        names_other(ps[i], P, atype) && return true
    end
    return false
end
function names_other(@nospecialize(t), P::Module, @nospecialize(atype), d::Int = 0)
    d > 8 && return false
    t isa Union && return names_other(t.a, P, atype, d + 1) || names_other(t.b, P, atype, d + 1)
    t isa UnionAll && return names_other(t.body, P, atype, d + 1)
    t isa TypeVar && return names_other(t.ub, P, atype, d + 1)
    t isa Core.TypeofVararg && return isdefined(t, :T) && names_other(t.T, P, atype, d + 1)
    t isa DataType || return false
    TW._package_root(t.name.module) === P && !TW._istrait_type(t) && !names_family(atype, t.name) && return true
    return any(p -> names_other(p, P, atype, d + 1), t.parameters)
end
function names_family(@nospecialize(t), n::Core.TypeName, d::Int = 0)
    d > 8 && return true
    t isa Union && return names_family(t.a, n, d + 1) || names_family(t.b, n, d + 1)
    t isa UnionAll && return names_family(t.body, n, d + 1) || names_family(t.var.ub, n, d + 1)
    t isa Core.TypeofVararg && return isdefined(t, :T) && names_family(t.T, n, d + 1)
    t isa DataType || return false
    return t.name === n || any(p -> names_family(p, n, d + 1), t.parameters)
end

# What a call of another owner's function asks: each method it runs, and that it is known what it runs. `ms`: the methods
# the call's own lookup finds; `cis`: Julia's code of those that are Julia's (`nothing`: none was made); `rt`: the call's
# result; `argtypes`: the call's types after the function's. `reads`: where Julia's code leaves a call to dispatch, the fault is returned,
# for the caller reads the call first (`any(p -> isempty(label(p)), plots)` at a vector of boxes: what runs is the module's own function, at a box).
function asks!(st::State, sv, @nospecialize(fm), @nospecialize(kft), @nospecialize(atype), ms::Vector, cis, argtypes, @nospecialize(rt);
               open::Bool = false, reads::Bool = false)
    # (a store into a field by its name runs that field's conversion, and no other field's)
    F = kft === typeof(setproperty!) && length(ms) == 1 && ms[1] === default_setproperty() ? named_field(argtypes) : nothing
    named = Reach[]
    if F !== nothing
        at = Tuple{typeof(convert), Type{F}, widenconst(argtypes[3])}
        julia_rtx(st, at, 8)
        named = Reach[reach_of(ci) for ci in code_of(at)]
        fms = matches(ask_lookup(st, at, 8))
        # (each method's code, or the store is asked as any call)
        (fms isa Vector && !isempty(named) && length(named) == length(fms)) || (F = nothing)
        open || row!(st, sv, :store, at)        # (what the store runs, for `settle_builds!`)
    end
    ok = true
    julias = false
    for m in ms
        julias_code(m) && (julias = true; continue)
        open && answers_for_itself(st, atype, m, m.sig) && continue
        if !open && Base.isdispatchtuple(atype) && within(m.module, st.root) && !of_library(m) && !read_here(st, m)
            read_own!(st, sv, CC.specialize_method(mkmatch(atype, m, true))) && continue
        end
        ok &= owner_asks!(st, sv, fm, atype, m)
    end
    rs = Reach[reach_of(ci) for ci in cis if julias_code(CC.get_ci_mi(ci).def::Method)]
    runs = F === nothing ? rs : named
    for r in runs, mi in r.insts
        m = mi.def::Method
        any(x -> x === m, ms) && continue
        open && answers_for_itself(st, atype, m, mi.specTypes) && continue
        # (one of the module's own that is no entry is read at the types it is run at)
        !open && within(m.module, st.root) && !of_library(m) && !read_here(st, m) && read_own!(st, sv, mi) && continue
        ok &= owner_asks!(st, sv, fm, atype, m, Msg(" (", kft, " runs ", m.sig, ")"))
    end
    # (a method already at fault says why; what else the call may run is not asked beside it)
    ok || return nothing
    # (in Julia's code read at an open value, a call at known types that raises in every run raises whatever type is brought; the module's own calls
    # at known types a build is asked, `settle_builds!`)
    open || own_frame(st, sv) || none_takes!(st, sv, kft, runs; certain = true)
    given = Any[]
    for (i, a) in enumerate(argtypes)
        # (a method declared at this very type, `zero(::Type{Dual})`, was read at it, with whatever it calls the type at)
        !julias && !(a isa Core.TypeofVararg) && all_declared_at(ms, i + 1, widenconst(a)) && continue
        a isa Core.TypeofVararg || append!(given, given_code(st, widenconst(a)))
    end
    if kft isa DataType && is_julias(kft.name.module)
        foreach(q -> append!(given, given_code(st, q)), kft.parameters)     # (`(f ∘ g)(x)`)
    end
    # (a field's read by Julia's own `getproperty` gives what the value holds, in a box too, and keeps nothing)
    (isempty(given) || names_only(kft) || (kft === typeof(getproperty) && all(julias_code, ms))) && return nothing
    if !julias
        # another package's function given code: its own check read it at its declared types, which say how it calls what it
        # is given, not whose code that is
        for g in given
            wholly_read(st, g) || fault!(st, sv, :notyet, fm, Msg("not yet: a package's function given code that no check read whole, ", g, ": ", atype))
        end
        return nothing
    end
    open || length(rs) < count(julias_code, ms) && librarys_code!(rs, st, atype)
    if open || length(rs) < count(julias_code, ms) || !all(r -> r.complete, rs)
        why = Msg("not yet: Julia's ", kft, " is given ", given[1], " and leaves a call to dispatch, so that it is not known what it runs (write its loop in the module's own code): ", atype)
        reads && return why
        fault!(st, sv, :notyet, fm, why)
        return nothing
    end
    for g in given
        reached(rs, g) && continue
        t = widenconst(rt)
        (all(r -> r.keeps_none, rs) && (names(t, g) || !holds_unseen(t))) && continue
        # (a callable struct as a value: an argument beside it that names its type is where it is kept)
        !(g <: Function) && g.name !== Type.body.name && named_by(argtypes, g) > 1 && continue
        fault!(st, sv, :notyet, fm, Msg("not yet: Julia's ", kft, " may keep ", g, " and run it later, where no check asks for it (call it from the module's own code): ", atype))
        return nothing
    end
    return nothing
end
# (the library's methods are compiled by facts: their code is made, and asked, under that policy)
function librarys_code!(rs::Vector{Reach}, st::State, @nospecialize(atype))
    ms = matches(ask_lookup(st, atype, 60))
    ms isa Vector || return nothing
    nat = NativeInterpreter(st.world)
    for mm in ms
        within((mm::Core.MethodMatch).method.module, TW) || continue
        mi = CC.specialize_method(mm)
        Base.invoke_in_typeinf_world(CC.infers_other_policy, nat, mi) || continue
        ci = try Base.invoke_in_typeinf_world(CC.typeinf_ext, CC.policy_interp(nat), mi, CC.SOURCE_MODE_NOT_REQUIRED) catch; nothing end
        ci isa Core.CodeInstance && push!(rs, reach_of(ci))
    end
    return nothing
end
# (loops here and where a type is asked about elsewhere: a closure that captures a type is compiled again for each)
function all_declared_at(ms::Vector{Method}, i::Int, @nospecialize(t))
    for m in ms; declared_at(m, i, t) || return false; end
    return true
end
function declared_at(m::Method, i::Int, @nospecialize(t))
    ps = (Base.unwrap_unionall(m.sig)::DataType).parameters
    return i <= length(ps) && ps[i] === t
end
# (a call at Julia's types alone is the package's question where the types are those it was called at: `isless` of two `Nothing` at a `Vector{Nothing}`)
function of_call(@nospecialize(atype), @nospecialize(s))
    for p in (Base.unwrap_unionall(s)::DataType).parameters[2:end]
        p isa DataType && p.name === Type.body.name && (p = p.parameters[1])
        names(atype, p) || return false
    end
    return true
end
# (at an open type, a call in Julia's code that no method takes at a type of the module's own: it may stand on a branch that no
# type under the bound takes, as `sort` asks `signbit` of floats. At known types a build is asked, `settle_builds!`)
function none_takes!(st::State, sv, @nospecialize(kft), rs::Vector{Reach}; certain::Bool = false)
    ls = Tuple{Any,Bool}[(s, ends && certain) for r in rs for (s, ends) in r.lacks if names_own(st, s)]
    own_frame(st, sv) || filter!(l -> names_open(st, l[1]), ls)
    return note_lacks!(st, sv, kft, ls)
end
# what a call was found to rest on: said at a call of the module's own, else its frame's
function note_lacks!(st::State, sv, @nospecialize(kft), ls::Vector{Tuple{Any,Bool}})
    isempty(ls) && return nothing
    own_frame(st, sv) && return say_lacks!(st, sv, kft, ls)
    n = frame_notes(st, sv).beyond
    foreach(l -> add_lack!(n, l[1], l[2]), ls)
    return nothing
end
# whether the code reached calls the function (or the type) given; how many of the arguments' types name it
function reached(rs::Vector{Reach}, @nospecialize(g))
    for r in rs, c in r.called
        (c === g || (c isa DataType && c.name === Type.body.name && names(g, c))) && return true
    end
    return false
end
function named_by(argtypes, @nospecialize(g))
    n = 0
    for a in argtypes; n += !(a isa Core.TypeofVararg) && names(widenconst(a), g); end
    return n
end
# whether a check read every method of a function: whatever it is called at, what runs is read
function wholly_read(st::State, @nospecialize(g))
    ms = matches(ask_lookup(st, Tuple{g, Vararg{Any}}, 60))
    ms isa Vector || return false
    return all(ms) do mm
        m = (mm::Core.MethodMatch).method
        is_julias(m.module) && return true
        within(m.module, st.root) && return read_here(st, m)
        asked!(st, :discharged, m)
        discharged(m)
    end
end
# the methods a call's own lookup finds, and Julia's code of the call (after `julia_rtx`, which makes it)
methods_of(ms) = ms isa Vector ? Method[(mm::Core.MethodMatch).method for mm in ms if mm isa Core.MethodMatch] : Method[]
code_of(@nospecialize(sig)) = (h = get(JRT, sig, nothing); h === nothing ? Core.CodeInstance[] : h[5])

# Ways to run code by a name, in another world, or from an expression: what runs is not known where the call is typed, at
# any types (Julia types each `Any`, and its code leaves the call to dispatch)
const UNKNOWN_FNS = Any[Core.invoke_in_world, Core._call_in_world_total, Base.invokelatest_gr, Core.eval, Base.include_string,
                        Base.include]
is_unknown_way(@nospecialize(kft)) = isfn(kft, UNKNOWN_FNS) || kft === Core.EvalInto || kft === Base.IncludeInto
unknown_way!(st::State, sv, @nospecialize(f), argtypes) =
    fault!(st, sv, :notyet, Core, Msg("not yet: ", f, " runs code that is not known where the call is typed (write the call itself; `invokelatest(f, x)` for the latest world's): ",
                                      CC.argtypes_to_type(argtypes)))
# a callee whose type names no function: Julia types the call `Any` and dispatches it at run time
function unknown_callee(@nospecialize(ft))
    (ft isa Const || ft isa CC.PartialOpaque) && return false
    t = widenconst(ft)
    t === Union{} && return false
    # (its signature is known, also where an intersection says more: `All{Function, Callable{A, S}}`)
    (CC.callable_set_type(t) || !isempty(TW._signatures_of(t))) && return false
    return !(t isa DataType && (isconcretetype(t) || t.name === Type.body.name)) && typeintersect(t, Core.Builtin) !== Union{}
end
unknown_callee!(st::State, sv, @nospecialize(ft), argtypes) =
    fault!(st, sv, :dispatch, nothing, Msg("left to dispatch: a call of a value of type ", widenconst(ft), ", whose function is not known: ",
                                           CC.argtypes_to_type(argtypes)))
opaque_callee(@nospecialize(ft)) = !(ft isa CC.PartialOpaque) && (t = widenconst(ft); t !== Union{} && t <: Core.OpaqueClosure)

# The call rule (the review of ne4: one rule for every owner). A call is typed by:
# - a callee that holds a stand-in and names no owner: another owner's rules under the bound (rule 14's residual where
#   every method under the bound is Julia's, else a fault);
# - the module's own function: read, every method under the bound an arm by substitution (`findall`); at an argument
#   neither open nor concrete, settled (one covering method per split) and each abstract place read at a fresh stand-in
#   under its type, else a fault;
# - an operation or a declared function: its contract or declaration (the callee never read);
# - the library's machinery (a method at a box): read as the compiler's rules are;
# - the library's other functions, Julia's and another package's: at an open value under the bound (rule 14's residual for
#   Julia's and the library's, typed at the bound by Julia's own inference; a fault for another package's; the module's
#   code given to them not yet); at concrete types an obligation; at a value of no known type settled, else a fault.
# The owners differ only in where a callee's verdict comes from (read here, or an obligation), never in which rules apply.
# (what a call lets its own lookup do is that call's alone: a call of a frame inferred inside it starts with neither)
function CC.abstract_call_gf_by_type(interp::BoundsInterp, @nospecialize(func), arginfo::CC.ArgInfo, si::CC.StmtInfo,
                                     @nospecialize(atype), sv::AbsIntState, max_methods::Int; kws...)
    st = interp.st
    prev = (st.allow_inner, st.reading)
    st.allow_inner = false; st.reading = nothing
    try
        w = wrapping(st, func, arginfo.argtypes)
        w === nothing || (mark!(st, sv, :machinery); st.sv = sv; row!(st, sv, :library, atype); return done(w, Union{}))
        opened = open_wrappers(st, arginfo.argtypes, atype)
        opened === nothing ||
            return closed_over(call_rule(interp, func, CC.ArgInfo(nothing, opened), si, CC.argtypes_to_type(opened), sv, max_methods; kws...), interp, st, sv, arginfo.argtypes, opened)
        return CC.Future{CC.CallMeta}(in_variables, call_rule(interp, func, arginfo, si, atype, sv, max_methods; kws...), interp, sv)
    finally
        st.allow_inner, st.reading = prev
    end
end
# **The wrapper of a value known only by its trait** (`compiled_for(c)` at `c::Column`, a box of the check's) holds an object of
# some type under the trait: `Compiled{T} where {T <: Column}`. A call given it runs at that one type, whichever it is: it is
# read at `Compiled{S}`, `S` a stand-in under the trait, and what the call returns names the type no more (two such calls are
# at two types). A wrapper of a box or a wrapper is its object's, so an open value's wrapper is told by its bound alone.
const COMPILED = (Base.unwrap_unionall(Core.Compiled)::DataType).name
const FOR_EFFECT = (Base.unwrap_unionall(TW._ForEffect)::DataType).name
is_wrapper(@nospecialize(t)) = (u = Base.unwrap_unionall(t); u isa DataType && u.name === COMPILED)
function wrapping(st::State, @nospecialize(f), argtypes::Vector{Any})
    ((f === TW.compiled_for || f === Core.Compiled) && nargs(argtypes) == 2) || return nothing
    t = widenconst(argtypes[2])
    is_wrapper(t) && return t
    X = is_box_type(t) ? t.parameters[1] : isstandin(st, t) ? st.bound[t] : (holds_standin(st, t) || known_by_set(st, t)) ? t : return nothing
    (X isa TypeVar || X === Union{}) && return nothing
    (isconcretetype(t) && !is_box_type(t) && !isstandin(st, t)) && return Core.Compiled{t}
    return a_wrapper(X)
end
# (`Compiled{T} where {E, T <: Column{E}}`: Julia's membership of a wrapper's family is asked with the trait's parameters named)
function a_wrapper(@nospecialize(X))
    v = TypeVar(:T, Base.unwrap_unionall(X))
    t = UnionAll(v, Core.Compiled{v})
    vs = TypeVar[]
    while X isa UnionAll; push!(vs, X.var); X = X.body; end
    for w in reverse!(vs); t = UnionAll(w, t); end
    return t
end
# the trait a wrapper's object is known by, where that is all its type says
function wrapped_bound(@nospecialize(t))
    (t isa UnionAll && is_wrapper(t)) || return nothing
    v = (Base.unwrap_unionall(t)::DataType).parameters[1]
    (v isa TypeVar && v.lb === Union{} && v.ub !== Any) || return nothing
    X = v.ub
    vs = TypeVar[]
    while t isa UnionAll; t.var === v || push!(vs, t.var); t = t.body; end
    for w in reverse!(vs); X = UnionAll(w, X); end
    return representable(X) && !Base.has_free_typevars(X) ? X : nothing
end
function open_wrappers(st::State, argtypes::Vector{Any}, @nospecialize(atype))
    out = argtypes
    for i in 2:length(argtypes)
        a = argtypes[i]
        a isa Core.TypeofVararg && continue
        X = wrapped_bound(widenconst(a))
        X === nothing && continue
        k = call_level(st, atype)
        S = k === nothing ? nothing : narrow_to!(st, CallPlace(k, i), X)
        S === nothing && continue
        st.bound[S] = supertype(S)
        out === argtypes && (out = copy(argtypes))
        out[i] = Core.Compiled{S}
        trip_collect!(st, out[i], st.tabs.placed)
    end
    return out === argtypes ? nothing : out
end
# a call's result, the stand-ins the call was read at (those `opened` holds and `given` does not) each some type under its bound
# the kept form (a box or a wrapper) a type is, or is the type of
function kept_form(@nospecialize(t))
    t isa DataType && t.name === Type.body.name && (t = t.parameters[1])
    return t isa DataType && (t.name === COMPILED || t.name === DYNAMIC) ? t : nothing
end
holds_type(@nospecialize(t), @nospecialize(S)) = t === S || (t isa DataType && any(p -> holds_type(p, S), t.parameters))
function closed_over(call::CC.Future, interp::BoundsInterp, st::State, sv, given::Vector{Any}, opened::Vector{Any})
    mine, theirs = IdSet{Any}(), IdSet{Any}()
    for (a, b) in zip(given, opened)
        trip_collect!(st, a, theirs)
        a === b && continue
        trip_collect!(st, b, mine)
        # (the trait's parameters there, a column's element type: the ones its stand-in was made under)
        for S in collect(Any, mine); trip_collect!(st, supertype(S), mine); end
    end
    setdiff!(mine, theirs)
    return CC.Future{CC.CallMeta}(call, interp, sv) do call, interp, sv
        call = in_variables(call, interp, sv)
        sub = IdDict{Any,Any}()
        vs = TypeVar[]
        function var!(S)
            haskey(sub, S) && return nothing
            B = st.bound[S]
            for Q in mine; Q !== S && holds_type(B, Q) && var!(Q); end
            v = TypeVar(:T, substitute(B, sub))
            push!(vs, v); sub[S] = v
            return nothing
        end
        foreach(var!, mine)
        # (a value known by its trait, read at the box: what it is in the result is some type under the trait)
        for (a, b) in zip(given, opened)
            a === b || !is_box(b) || (sub[b] = EachOne(widenconst(a), vs))
        end
        t = widenconst(call.rt)
        # (a value given at its box and read at a stand-in: where the call returns it, it is known by its trait as before)
        for (a, b) in zip(given, opened)
            a === b || !is_box(a) || (t = as_given(t, b, widenconst(a)))
        end
        t === widenconst(call.rt) || (call = CC.CallMeta(t, call.exct, call.effects, call.info))
        T = substitute(t, sub)
        T === t && return call
        for v in reverse!(vs); T = UnionAll(v, T); end
        return CC.CallMeta(T, substitute(widenconst(call.exct), sub) === widenconst(call.exct) ? call.exct : Any, call.effects, call.info)
    end
end
as_given(@nospecialize(t), @nospecialize(S), @nospecialize(D)) = t === S ? D : t isa Union ? Union{as_given(t.a, S, D), as_given(t.b, S, D)} :
    t isa DataType && t.name === Tuple.name && !any(p -> p isa Core.TypeofVararg, t.parameters) ? Tuple{Any[as_given(p, S, D) for p in t.parameters]...} : t
# An arm read at a type `X` in place of a stand-in `S` runs where `S` is `X`: a type of its result that is another arm's with
# `X` for `S` is that type (`T[]`: Julia has a method of its own for `Any[]`, whose `Vector{Any}` is `Vector{T}` there).
function in_variables(call::CC.CallMeta, interp::BoundsInterp, sv)
    st = interp.st
    info = call.info isa CC.ConstCallInfo ? call.info.call : call.info
    (call.rt isa Union && info isa CC.MethodMatchInfo && holds_standin(st, call.rt) && holds_standin(st, info.atype) && all(e -> e isa Core.CodeInstance, info.edges)) || return call
    Cs = Base.uniontypes(call.rt)
    # (loops, as no closure is made over a type: each would be compiled for its own)
    out = Any[]
    for C in Cs
        arms = swapped = 0
        for i in (holds_standin(st, C) ? (1:0) : eachindex(info.edges))
            meets = false
            for X in Base.uniontypes((info.edges[i]::Core.CodeInstance).rettype); meets |= typeintersect(X, C) !== Union{}; end
            meets || continue
            arms += 1
            sub = IdDict{Any,Any}()
            swaps!(st, sub, info.atype, (info.results[i]::Core.MethodMatch).spec_types) || continue
            D = try substitute(C, sub) catch; C end
            D === C && continue
            for x in Cs; x === D && (swapped += 1; break); end
        end
        arms > 0 && arms == swapped || push!(out, C)
    end
    return length(out) == length(Cs) ? call : CC.CallMeta(Union{out...}, call.exct, call.effects, call.info)
end
# (what an arm's types put in the place of a call's stand-ins, each to its stand-in; false where two have one)
function swaps!(st::State, sub::IdDict{Any,Any}, @nospecialize(a), @nospecialize(b))
    a === b && return true
    a isa Type && isstandin(st, a) && return get!(sub, b, a) === a
    (a isa DataType && b isa DataType && a.name === b.name && length(a.parameters) == length(b.parameters)) || return true
    return all(i -> swaps!(st, sub, a.parameters[i], b.parameters[i]), eachindex(a.parameters))
end
# what the declarations state of a call: their own lookup of the call's method is no part of the frame's verdict
function by_declaration(interp::BoundsInterp, st::State, sv, @nospecialize(atype), argtypes)
    prev = st.allow_inner
    st.allow_inner = true
    return try CC.declared_call_result(interp, atype, sv, argtypes) catch; nothing finally st.allow_inner = prev end
end
function call_rule(interp::BoundsInterp, @nospecialize(func), arginfo::CC.ArgInfo, si::CC.StmtInfo,
                   @nospecialize(atype), sv::AbsIntState, max_methods::Int; kws...)
    st = interp.st
    st.sv = sv
    # (the module's own function is read whether its result is used or not: `read_si`)
    function dflt(ai = arginfo, at = atype, si = si; allow::Bool = false, @nospecialize(read = nothing))
        st.sv = sv
        prev = (st.allow_inner, st.reading, st.invoked)
        st.allow_inner = allow; st.reading = read; st.invoked = nothing
        try
            return @invoke CC.abstract_call_gf_by_type(interp::AbstractInterpreter, func::Any, ai::CC.ArgInfo, si::CC.StmtInfo, at::Any,
                                                       sv::AbsIntState, max_methods::Int; kws...)
        finally
            st.allow_inner, st.reading, st.invoked = prev
        end
    end
    inner(rule::Symbol) = dflt(; allow = true)
    reader(@nospecialize(f)) = dflt(arginfo, atype, read_si(si); read = f)
    # (Julia's own split of an operation's call over its members: the call it is a part of has been asked, and has the
    # contract's result)
    get(kws, :operation, true) || return inner(:declared)
    argtypes = arginfo.argtypes
    u = Base.unwrap_unionall(atype)
    (u isa DataType && !isempty(u.parameters)) || return dflt()
    ft = u.parameters[1]
    # a keyword call: classified by the function it calls
    kft = ft === typeof(Core.kwcall) && length(u.parameters) >= 3 ? u.parameters[3] : ft
    fm = fn_module(kft)
    open = holds_standin(st, atype) || any(a -> holds(st, a), argtypes)
    quiet = julias_own(st, sv, kft, argtypes)
    if is_unknown_way(kft) || kft === typeof(invoke)      # (`invoke` with keywords, a call of `Core.kwcall`)
        mark!(st, sv, :notyet)
        unknown_way!(st, sv, kft, argtypes)
        row!(st, sv, :notyet, atype)
        return done(Any)
    end
    names_ = ft === kft ? of_names(ft, argtypes) : nothing
    names_ === nothing && ft === kft && (names_ = named_of(ft, argtypes))
    names_ === nothing || (mark!(st, sv, :uniform); row!(st, sv, :builtin, atype); return done(names_, Union{}))
    TRACE[] && trace(:call, (CC.frame_instance(sv).def, atype))
    # (the control `library`: the library's function at an open value read by Julia's lookup at the stand-in, as at ne4)
    if open && control(:library) && within(fm, TW) && !within(fm, TW.BaseTraits)
        return dflt(; allow = true)
    end
    kft === typeof(TW.assumed) && length(argtypes) >= 4 && return assumed_call(interp, st, sv, argtypes, max_methods)
    # a callee that holds a stand-in and names no owner (the review of ne4, A1): another owner's rules under the bound
    if open && callee_unknown(st, kft)
        mark!(st, sv, :unknown)
        return other_owner_open_call(interp, st, sv, kft, nothing, atype, argtypes, max_methods, reader)
    end
    # a function that enters a method at `Callable{A, Nothing}` (entering.jl), at an open value or one of no one type: itself where its result at `A` is `nothing`, else in
    # the function that drops it; and a call of that one is the call of what it holds, and gives `nothing`
    if kft === typeof(TW._for_effect) && length(argtypes) == 3 && (open || !isconcretetype(widenconst(argtypes[3])))
        is_box(argtypes[3]) && (mark!(st, sv, :callable); return CC.Future(CC.CallMeta(argtypes[3], Union{}, CC.EFFECTS_TOTAL, CC.NoCallInfo())))
        w = widenconst(argtypes[3])
        F = w isa DataType && w.name === COMPILED ? w.parameters[1] : w
        A = target_of(argtypes[2])
        if isconcretetype(F) && known_tuple(A)
            mark!(st, sv, :callable)
            c = CC.abstract_call(interp, CC.ArgInfo(nothing, Any[code_at(F); A.parameters...]), CC.StmtInfo(true, false), sv, max_methods)
            return CC.Future{CC.CallMeta}(c, interp, sv) do c, _, _
                R = widenconst(c.rt)
                D = TW._ForEffect{F}
                E = w === F ? D : Core.Compiled{D}
                # (at a result of no one type, either)
                T = R === Nothing || R === Union{} ? argtypes[3] : isconcretetype(R) ? E : Union{w, E}
                CC.CallMeta(T, Union{}, CC.EFFECTS_TOTAL, c.info)
            end
        elseif known_tuple(A)
            # (a value known by its trait only: a function that gives `nothing` at `A`, whichever of the two it is)
            mark!(st, sv, :callable)
            sigs = TW._only_callables(w) ? TW._signatures_of(w) : ()
            T = !isempty(sigs) && all(s -> s[2] === Nothing, sigs) ? argtypes[3] : Core.Callable{A,Nothing}
            return CC.Future(CC.CallMeta(T, Union{}, CC.EFFECTS_TOTAL, CC.NoCallInfo()))
        end
    end
    if open && kft isa DataType && kft.name === FOR_EFFECT && isconcretetype(kft)
        mark!(st, sv, :callable)
        c = CC.abstract_call(interp, CC.ArgInfo(nothing, Any[code_at(kft.parameters[1]); argtypes[2:end]]), CC.StmtInfo(true, false), sv, max_methods)
        return CC.Future{CC.CallMeta}((c, _, _) -> CC.CallMeta(c.rt === Union{} ? Union{} : Nothing, c.exct, c.effects, c.info), c, interp, sv)
    end
    # what a kept form holds: a wrapper's object, of its type; a box's, a value known by the trait
    if kft === typeof(TW.unwrap) && length(argtypes) == 2 && (Ks = Base.uniontypes(widenconst(argtypes[2]));
       all(K -> K isa DataType && (K.name === COMPILED || K.name === DYNAMIC) && isconcretetype(K), Ks) && any(K -> K.name === COMPILED, Ks))
        mark!(st, sv, :machinery)
        row!(st, sv, :library, atype)
        return done(Union{Any[K.parameters[1] for K in Ks]...})
    end
    # a function of no known signature, or known by this one, taken as dynamic at it: it raises, or gives a value known by the signature (its box, or what its caller chose)
    if kft === typeof(TW.default_dynamic) && nargs(argtypes) == 3 && argtypes[2] isa Const && argtypes[2].val isa DataType &&
       !isempty(TW._signatures_of(argtypes[2].val)) && (widenconst(argtypes[3]) === Core.Callable || widenconst(argtypes[3]) === argtypes[2].val)
        mark!(st, sv, :machinery)
        row!(st, sv, :library, atype)
        return done(argtypes[2].val)
    end
    # a function given to a box of a `Callable`
    boxed = boxed_callable(st, kft, argtypes)
    boxed === nothing || return box_call(interp, st, sv, boxed..., atype, max_methods)
    is_box_type(kft) && outside_signature!(st, sv, kft.parameters[1], argtypes)
    # (a variable read at its box: what makes a box of a value makes no `T` of it at a member)
    if !open && kft === typeof(convert) && nargs(argtypes) == 3 && own_frame(st, sv) && argtypes[2] isa Const && is_box_type(argtypes[2].val) &&
       !ask_below(st, widenconst(argtypes[3]), argtypes[2].val) && any(p -> p === argtypes[2].val, CC.frame_instance(sv).sparam_vals)
        X = argtypes[2].val.parameters[1]
        mark!(st, sv, :obligation)
        fault!(st, sv, :nomethod, fm, Msg("no method for some type of the call: a value of type ", widenconst(argtypes[3]), " converted to the variable's type, a member of ", X, ", which states no such conversion",
                                          stated_by(Tuple{typeof(convert), Type{X}, widenconst(argtypes[3])})))
        row!(st, sv, :fault, atype)
        return done(argtypes[2].val)
    end
    # (a conversion of a container converts each item: stated for each, or a fault as at one value)
    if kft === typeof(convert) && ft === kft && nargs(argtypes) == 3 && !julia_frame(st, sv) && (i = unstated_item(interp, st, sv, argtypes)) !== nothing
        mark!(st, sv, :obligation)
        fault!(st, sv, :nomethod, fm, Msg("no method for some type of the call: ", atype, " converts each item, ", i, stated_by(i)))
        row!(st, sv, :fault, atype)
        return done(target_of(argtypes[2]))
    end
    # (an array to an array type, each item stated: Julia's own method makes one)
    if open && kft === typeof(convert) && nargs(argtypes) == 3 && array_to_array(target_of(argtypes[2]), widenconst(argtypes[3])) && julias_alone(st, atype)
        mark!(st, sv, :obligation)
        row!(st, sv, :declared, atype)
        settles!(interp, st, sv, fm, atype)
        return done(target_of(argtypes[2]))
    end
    if open && kft === typeof(convert) && converts_to_own(st, atype, argtypes)
        mark!(st, sv, :residual)
        fault!(st, sv, :residual, fm, Msg("rests on Base's undeclared convert at ", atype); residual = true)
        row!(st, sv, :residual, atype)
        return done(argtypes[3], Union{})
    end
    # (a field of a variable that a test narrowed: `field_read`)
    if !open && kft === typeof(getproperty) && nargs(argtypes) == 3 && argtypes[2] isa CC.PartialStruct && argtypes[3] isa Const && reads_field(st, widenconst(argtypes[2]))
        frt = CC.builtin_tfunction(interp, getfield, argtypes[2:3], sv)
        frt === Union{} || (mark!(st, sv, :obligation); row!(st, sv, :builtin, atype); return done(frt))
    end
    # a trait's equation asked of a kept form (`_kept_equation`, trait.jl): of a wrapper, it is asked of its object; of a box,
    # it is the parameter's value at the box's trait instance (`eltype(c)` at `c::Column{T}` is `T`)
    if open && nargs(argtypes) == 2 && (K = kept_form(widenconst(argtypes[2]))) !== nothing && kft isa DataType && isdefined(kft, :instance) &&
       !within(fm, st.root) && TW._kept_answers(kft.instance)
        W = K.parameters[1]
        if K.name === COMPILED && isstandin(st, W)
            v = haskey(st.bound, W) && TW._istrait_type(st.bound[W]) ? Base.invoke_in_world(st.world, TW._equation_value, kft.instance, st.bound[W]) : TW.NoEquation()
            v isa TW.NoEquation || (mark!(st, sv, :machinery); row!(st, sv, :library, atype); return done(Const(v), Union{}))
            b = widenconst(argtypes[2]) === K ? W : Type{W}
            return CC.abstract_call_gf_by_type(interp, func, CC.ArgInfo(nothing, Any[argtypes[1], b]), si, Tuple{ft, b}, sv, max_methods)
        elseif K.name === DYNAMIC && !Base.has_free_typevars(W)
            v = Base.invoke_in_world(st.world, TW._equation_value, kft.instance, W)
            v isa TW.NoEquation || (mark!(st, sv, :machinery); row!(st, sv, :library, atype); return done(Const(v), Union{}))
        end
    end
    # a box made of a value known by a trait within the box's: its members are the box's
    if kft === ft && ft isa DataType && ft.name === Type.body.name && is_box_type(ft.parameters[1]) && nargs(argtypes) == 2 && !Base.has_free_typevars(ft) &&
       all(u -> (X = trait_of(st, u); X !== nothing && ask_below(st, X, ft.parameters[1].parameters[1])), Base.uniontypes(widenconst(argtypes[2])))
        mark!(st, sv, :machinery)
        row!(st, sv, :library, atype)
        return done(ft.parameters[1], Union{})
    end
    # a declared field of a box, or of a stand-in under a trait, by its name (`x.u` at `x::View{U,T}`): read and written as the trait declares it, in the
    # trait's parameters, whatever they are (the box's own methods ask the declaration of them, `_field_type_at`). A name the
    # trait does not declare, and a write to a constant field, raise at the box, and a member may take them: no raise on purpose
    if (kft === typeof(getproperty) && nargs(argtypes) == 3 || kft === typeof(setproperty!) && nargs(argtypes) == 4) &&
       argtypes[3] isa Const && argtypes[3].val isa Symbol && (is_box(argtypes[2]) || isstandin(st, widenconst(argtypes[2]))) && trait_of(st, widenconst(argtypes[2])) !== nothing
        X, s = trait_of(st, widenconst(argtypes[2])), argtypes[3].val
        T = TW._field_type_at(X, s)
        isconst = T !== nothing && kft === typeof(setproperty!) && TW._const_at(X, s)
        if (T === nothing || isconst) && own_frame(st, sv)
            mark!(st, sv, :declared)
            fault!(st, sv, :nomethod, fm, Msg("the field `", s, "` is ", isconst ? "declared @const by " : "no declared field of ", X))
            row!(st, sv, :fault, atype)
            return done(Union{})
        elseif T !== nothing && !isconst && open
            mark!(st, sv, :declared)
            row!(st, sv, :declared, atype)
            (kft === typeof(getproperty) || ask_below(st, widenconst(argtypes[4]), T)) && return done(kft === typeof(getproperty) ? T : argtypes[4])
            return CC.abstract_call_gf_by_type(interp, convert, CC.ArgInfo(nothing, Any[Const(convert), Const(T), argtypes[4]]), si,
                                               Tuple{typeof(convert), Type{T}, widenconst(argtypes[4])}, sv, max_methods)
        end
    end
    # an operation's call at a value typed by its set is typed by the contract (the box forwards it, lowering §2; a
    # stand-in under the trait is a member): asked before the
    # module's own methods, each of which is an entry (or a member's method, held to the contract) where the trait is the module's
    traitish = open || any(a -> is_box(a) || known_by_set(st, a), argtypes[2:end])
    isop = traitish && (try CC.declared_operation_result(interp, argtypes, atype, sv) catch; nothing end) !== nothing
    # a value that is one of several types, each split of the call stated or Julia's own (`0.5 * x + y`, `0.5 * x` a `T` or a `Float64`)
    # (an operation of the module's own trait, too: `primal(0.5 * x)`; its method at the other type is read)
    own_op = within(fm, st.root) && !quiet_union(argtypes) && has_contract_fn(kft)
    if open && !isop && ft === kft && (is_julias(fm) || own_op) && (chain = is_chain(kft, argtypes); chain || !quiet_union(argtypes))
        d = (chain ? stated_chain : stated_splits)(interp, st, sv, kft, atype, max_methods)
        own = d === nothing || !own_op ? Any[] : Any[matches(ask_lookup(st, s, 4)) for s in _splits_of(atype) if !holds_standin(st, s)]
        if d !== nothing && all(ms -> ms isa Vector, own)
            own_op && for ms in own
                foreach(mm -> read_own!(st, sv, CC.specialize_method(mm::Core.MethodMatch)), ms)
            end
            chain && fault!(st, sv, :residual, fm, Msg("rests on ", kft, " of several values being that of two, at ", atype); residual = true)
            mark!(st, sv, :declared)
            row!(st, sv, :declared, atype)
            return done(d)
        end
    end
    # the module's own function, or one of Julia's at a type of the module's own, whose methods there are the module's own (rows.jl): read
    # (its lookup under the bound in `findall`)
    if (within(fm, st.root) || (open && !isop && ft === kft && is_julias(fm) && own_there(st, atype))) &&
       !(isop && by_trait(st, argtypes) && first_given(st, kft, argtypes) === nothing)
        mark!(st, sv, :own)
        row!(st, sv, :own, atype)
        ft === typeof(Core.kwcall) && keywords_fit!(st, sv, fm, atype, max_methods)
        # (a function given at a signature, `f::Callable{A, S}`, is read there against `S`, as one given to another package is: the
        # call's result may be the declared one, and then the method's own test of it, at its entry, is not read)
        given = open ? stated_code(st, kft, ft, atype, argtypes, open) : nothing
        given === nothing || (given = (each_given(given[1]),))
        function own_read(ai, @nospecialize(at))
            call = was_read(dflt(ai, at, read_si(si)), interp, st, sv, fm, at)
            return given === nothing ? call : given_calls(call, interp, st, sv, given[1], atype, max_methods)
        end
        unboxed = boxes_opened(st, sv, fm, argtypes, atype)
        newargs = members_args(st, unboxed, atype)
        if open || newargs !== argtypes
            if open
                newargs = settled_args(st, sv, fm, newargs, atype)
                newargs === nothing && return own_read(arginfo, atype)
            end
            newargs === argtypes && return own_read(arginfo, atype)
            open || settles!(interp, st, sv, fm, atype)
            foreach(t -> trip_collect!(st, t, st.tabs.placed), newargs)
            return closed_over(own_read(CC.ArgInfo(nothing, newargs), CC.argtypes_to_type(newargs)), interp, st, sv, argtypes, newargs)
        end
        # a call left to dispatch at the module's own function (the review of the new engine, B): at an argument that is
        # neither open nor concrete (and no value known by its set, which a program's build branches over), Julia
        # dispatches at run time among the methods that may take it; the call is settled only where each split of its
        # unions has one method that covers it (the record's rules 4, 5), as at another owner's function
        setv = any(a -> !(a isa Core.TypeofVararg) && (known_by_set(st, a) || is_box(a)), argtypes[2:end])
        if !(Base.isdispatchtuple(atype) || setv)
            if !settled(st, atype)
                fault!(st, sv, :dispatch, fm, Msg("left to dispatch at the module's own function: ", atype,
                                                  " (one method that covers each split of its unions settles it)"))
                return own_read(arginfo, atype)
            end
            # settled: each abstract place read at a fresh stand-in under its type (open issue 325)
            newargs, why = abstract_args(st, argtypes, atype)
            if newargs === nothing
                fault!(st, sv, :notyet, fm, Msg("not yet: an own call at an abstract argument no stand-in stands under: ", why))
                return own_read(arginfo, atype)
            end
            newargs === argtypes && return own_read(arginfo, atype)
            # (the stand-ins this rule makes, kept: a result at no stand-in may hold them, and the tripwire reads past them)
            # (and what it returns names them no more: two such calls are at two types)
            foreach(t -> trip_collect!(st, t, st.tabs.placed), newargs)
            return closed_over(own_read(CC.ArgInfo(nothing, newargs), CC.argtypes_to_type(newargs)), interp, st, sv, argtypes, newargs)
        end
        # at concrete types a call no method takes raises
        if any(a -> !(a isa Core.TypeofVararg) && (known_by_set(st, a) || is_box(a)), argtypes[2:end])
            settles!(interp, st, sv, fm, atype)
            # (a value known by two traits, a method at each and none at both)
            ambiguous(under_bound(st, atype)[3]) && fault!(st, sv, :dispatch, fm, Msg("an ambiguity for a member of the traits: ", atype))
        else
            some_method(st, atype) || fault!(st, sv, :nomethod, fm, Msg("no method takes the call: ", atype))
        end
        return own_read(arginfo, atype)
    end
    # another package's function given code its signature states the calls of
    stated = other_package(st, fm) && !isop ? stated_code(st, kft, ft, atype, argtypes, open) : nothing
    stated === nothing || !open || return stated_open_call(interp, st, sv, kft, fm, atype, argtypes, stated..., max_methods)
    # whether a member forwards the trait: a default body serves those that do not (the method of one that does is the other's)
    if kft === typeof(TW._fwd) && (open || (known_by_set(st, argtypes[2]) && !is_box(argtypes[2])))
        mark!(st, sv, :machinery)
        row!(st, sv, :library, atype)
        return done(Const(TW.NOFWD), Union{})
    end
    # a test by methods at an open value
    if open && isfn(kft, BY_METHODS_FNS)
        mark!(st, sv, :bymethods)
        quiet || fault!(st, sv, :bymethods, fm, Msg("a test by methods, ", kft, ", at an open value"))
        return done(Bool)
    end
    # the library's machinery: every method Julia's lookup finds at the call is a method at a box
    # (at an open value), or the library's (at a box or a value known by its set): read, as the compiler's rules are
    lm = isop ? nothing : matches(ask_lookup(st, atype, 4))
    if open ? machinery_call(lm) : (traitish && library_call(lm))
        mark!(st, sv, :machinery)
        row!(st, sv, :library, atype)
        quiet || settles!(interp, st, sv, fm, atype)
        return open ? bottom_checked(interp, st, sv, inner(:machinery), atype, fm) : dflt()
    end
    # a call of Julia's own settled by whose methods it may run (rows.jl): a tuple taken apart, a value stored in a container
    if open && !isop && ft === kft && is_julias(fm) && !within(fm, TW)
        r = settled_by_owner(interp, st, sv, kft, fm, atype, argtypes, si, max_methods)
        r === nothing || return r
    end
    # a function with a contract or declarations, at an open value or a value known by its trait: the compiler's own
    # typing (the contract's or the declaration's result; never the callee); a call it does not settle reaches `findall`
    # (a declared function's call at an open value outside every declared signature: the declarations state nothing of
    # it, so it is the function's undeclared call, below)
    declared_here = isop || (has_contract_fn(kft) &&
        (!open || by_declaration(interp, st, sv, atype, argtypes) !== nothing))
    # (a row of Base's that states where the code goes, `any(::Callable{Tuple{T}, Bool}, ::Array{T})`: the code is read there. A row that
    # does not say it adds what it states of the result, and refuses nothing: Julia's code is read as without it)
    row = traitish && declared_here && !isop && ft === kft && is_julias(fm) ? stated_by_row(st, kft, atype, argtypes) : nothing
    declared_here && !open && !isop && row === nothing && is_julias(fm) && first_given(st, kft, argtypes) !== nothing && (declared_here = false)
    TRACE[] && trace(:class, (atype, open, traitish, isop, declared_here))
    if traitish && declared_here
        mark!(st, sv, :declared)
        ask_declared!(st, kft, atype)
        ask_owner!(st, sv, fm, atype)
        given = first_given(st, kft, argtypes)
        given !== nothing && open && !isop && called_by_none(st, fm, atype) && (given = nothing)
        if given !== nothing && !open && row === nothing
            fault!(st, sv, :notyet, fm, Msg("not yet: a declared function given the module's code (a Callable bound): ", atype))
            return done(Any)
        end
        # (an operation's contract has a method at every member, by the membership's check; a declared signature only
        # where a method covers it, traits §6.5)
        fmeth = frame_method(sv)
        if !isop && !open && !(fmeth !== nothing && takes_box(fmeth.sig)) && any(a -> is_box(a), argtypes[2:end]) && !some_method(st, atype)
            d = at_members(interp, st, kft, atype)
            if d !== nothing
                row!(st, sv, :declared, atype)
                return done(d)
            end
        end
        if !isop && !quiet
            settles!(interp, st, sv, fm, atype)
            ft === typeof(Core.kwcall) && keywords_fit!(st, sv, fm, atype, max_methods)
        elseif open && !isop
            _, _, G = under_bound(st, atype)
            lacks_at(st, first(generalized(st, atype)), G) && lack!(st, sv, first(generalized(st, atype)), atype, G isa Vector && isempty(G))
        end
        # in a method defined at a trait's kept forms, an argument is a box at run time: there the contract's result
        # holds only where the box forwards the operation (lowering §2); a box whose trait has no kept forms forwards
        # nothing (`ConvertsTo{T}`, T-198), and no method takes the call there
        if !open && fmeth !== nothing && takes_box(fmeth.sig) && any(a -> is_box(a), argtypes[2:end]) && !some_method(st, atype)
            fault!(st, sv, :nomethod, fm, Msg("no method takes the call at the box: ", atype))
            row!(st, sv, :fault, atype)
            return done(Union{})
        end
        row!(st, sv, :declared, atype)
        open || return row === nothing ? inner(:declared) : given_calls(inner(:declared), interp, st, sv, row, atype, max_methods)
        declared(_) = (st.sv = sv; bottom_checked(interp, st, sv, inner(:declared), atype, fm))
        # given code, or typed by a declaration that states no concrete result: read, and the narrower result taken
        d = try widenconst(isop ? CC.declared_operation_result(interp, argtypes, atype, sv) : by_declaration(interp, st, sv, atype, argtypes)) catch; Any end
        # (the conversion of a function to its own type, which a struct's constructor makes, is the function: nothing calls it)
        own = kft === typeof(convert) && ft === kft && nargs(argtypes) == 3 && isconcretetype(d) && target_of(argtypes[2]) === widenconst(argtypes[3])
        row === nothing || return given_calls(done(d), interp, st, sv, row, atype, max_methods)
        ((given === nothing || own) && (isop || isconcretetype(d)) && !tests_union(argtypes, d)) && return declared("")
        ms = matches(under_bound(st, atype)[3])
        kept = Any[given, d, fm]        # (the closures hold no type of their own: `OpenCall`)
        function without(why)
            kept[1] === nothing && return declared(why)
            st.sv = sv
            fault!(st, sv, :notyet, kept[3], Msg("not yet: a declared function given ", kept[1], ": ", atype, why))
            return done(Any)
        end
        return read_call(interp, st, sv, kft, ms, reader, without) do call
            return ask_below(st, widenconst(call.rt), kept[2]) ? call : CC.CallMeta(kept[2], call.exct, call.effects, call.info)
        end
    end
    # the library's function at no open value (an owner like any other: the review of ne4, A4): at a value of no known
    # type settled, else left to dispatch
    if !open && within(fm, TW) && !within(fm, TW.BaseTraits)
        mark!(st, sv, :library)
        row!(st, sv, :library, atype)
        (Base.isdispatchtuple(atype) || any(a -> !(a isa Core.TypeofVararg) && (known_by_set(st, a) || is_box(a)), argtypes[2:end]) ||
         quiet || settled(st, atype)) || fault!(st, sv, :dispatch, fm, Msg("left to dispatch at the library's function: ", atype))
        lrt = first(julia_rtx(st, atype, max_methods))
        asks!(st, sv, fm, kft, atype, methods_of(lm), code_of(atype), argtypes[2:end], lrt)
        known = known_args(st, argtypes)
        split_raise_rule!(st, sv, fm, atype, atype, max_methods, known)
        return raise_checked_known(interp, st, sv, dflt(), atype, fm, max_methods, known)
    end
    # (at concrete types the call is asked as any, its code at the stated signatures alone)
    rest = argtypes[2:end]
    asked = identity
    if stated !== nothing
        filter!(a -> isempty(given_code(st, widenconst(a))), rest)
        foreach(m -> owner_asks!(st, sv, fm, atype, m), stated[2])
        asked = call -> given_calls(call, interp, st, sv, stated[1], atype, max_methods)
    end
    # a declared function at concrete types: its declaration where it is Julia's (Base's gate holds its methods to it), met with Julia's own result; never the callee
    tn = CC.declared_typename(kft)
    drt = nothing
    if !open && tn !== nothing && isdefined(tn, :declared) && CC.declared_entries_trusted(tn)
        # (which signature holds the call is a question where none does, too)
        drt = try ask_declared!(st, kft, atype); CC.declared_function_result(ft, atype) catch e
            # (an error is no answer: the declaration is not passed over)
            fault!(st, sv, :notyet, fm, Msg("not yet: the pass raised ", first(sprint(showerror, e), 200), " at the declared result of ", atype))
            return done(Any)
        end
    end
    # (an item of an abstract container, `v[i]` at `v::AbstractVector{X}`: Julia infers none, the container's contract states it)
    if drt === nothing && !open && own_frame(st, sv) && any(p -> of_abstract(st, p), u.parameters[2:end]) && !isconcretetype(widenconst(first(julia_rtx(st, atype, max_methods))))
        drt = member_result(st, sv, kft, atype)
    end
    if drt !== nothing
        mark!(st, sv, :declared)
        fm isa Module && !is_julias(fm) && asked!(st, :residuals, TW._package_root(fm))
        fm isa Module && !is_julias(fm) && residuals_of(fm) > 0 &&
            fault!(st, sv, :residual, fm, Msg("rests on what ", TW._package_root(fm), "'s check rests on, at ", atype); residual = true)
        ms = ask_lookup(st, atype, 8)
        ms isa Vector && !covers_bound(ms) &&
            (quiet ? lack!(st, sv, atype, atype, isempty(ms)) : settles!(interp, st, sv, fm, atype))
        quiet && ms isa Vector && isempty(ms) && return done(Union{})
        quiet || ft !== typeof(Core.kwcall) || keywords_fit!(st, sv, fm, atype, max_methods)
        # (at concrete types, and at a small union of them, `Union{Float32,Float64}`, Julia's own result is one of the call)
        if !isconcretetype(drt) && all(p -> all(CC.isdispatchelem, Base.uniontypes(p)), u.parameters)
            m = ask_meet(st, drt, julia_rt(st, atype, max_methods))
            m === Union{} || (drt = m)
        end
        row!(st, sv, :declared, atype)
        jrt = first(julia_rtx(st, atype, max_methods))
        in_julias = julia_frame(st, sv) && first_given(st, kft, argtypes) !== nothing
        left = in_julias ? nothing : asks!(st, sv, fm, kft, atype, methods_of(ms), code_of(atype), rest, jrt; reads = stated === nothing && readable(st, sv, ms))
        # (no pass checks Julia's own method behind the declaration: the raise rule, as at an undeclared function)
        if is_julias(fm)
            known = known_args(st, argtypes)
            split_raise_rule!(st, sv, fm, atype, atype, max_methods, known)
            rt, exct, by = julia_known(st, atype, known, max_methods)
            rt === Union{} && raise_rule!(st, sv, fm, atype, atype, exct, by)
            # (in Julia's code read: a constant every run returns, known past the declared type. In the module's own code a branch
            # stays read at both: at a recursion Julia follows no constant into, the branch not taken now is taken later)
            rt isa Const && julia_frame(st, sv) && ask_below(st, widenconst(rt), drt) && return asked(done(rt))
        end
        return asked(answers_read(done(told(st, sv, arginfo, atype, drt)), interp, st, sv, kft, fm, atype, argtypes, ms, jrt, reader, left))
    end
    # another owner's undeclared function (Julia's, the library's, another package's)
    if open
        mark!(st, sv, :residual)
        return other_owner_open_call(interp, st, sv, kft, fm, atype, argtypes, max_methods, reader)
    end
    # concrete types: an obligation on the owner's code, and on what it runs of the code it is given (`asks!`)
    mark!(st, sv, :obligation)
    left = nothing
    ms = matches(ask_lookup(st, atype, 8))
    if ms isa Vector && isempty(ms)
        # (a value that only the build's replacements of Base make, as the logger they use, is taken by a replacement:
        # the caller is read with them)
        rt = is_julias(fm) ? replaced_result(interp, st, atype) : nothing
        rt === nothing || return done(rt)
        quiet && !at_answer(st, sv, arginfo.fargs) ? lack!(st, sv, atype, atype, true) : fault!(st, sv, :nomethod, fm, Msg("no method: ", atype))
        return done(Union{})
    end
    if !quiet && !settled(st, atype) && !any(p -> known_by_set(st, p) || is_box(p), u.parameters[2:end])
        fault!(st, sv, :dispatch, fm, Msg("left to dispatch: ", atype))
    end
    !quiet && any(p -> known_by_set(st, p) || is_box(p), u.parameters[2:end]) && settles!(interp, st, sv, fm, atype)
    # a test by methods runs none of them: at a box it is not the same at every member, as at an open value
    if isfn(kft, BY_METHODS_FNS)
        !quiet && any(a -> !(a isa Core.TypeofVararg) && names_box(widenconst(a)), argtypes[2:end]) &&
            fault!(st, sv, :bymethods, fm, Msg("a test by methods, ", kft, ", at a box: ", atype))
    # each method the call runs is asked of its owner (a function's owner none of whose methods is known: at its pass)
    elseif ms isa Vector
        jrt = first(julia_rtx(st, atype, max_methods))
        in_julias = julia_frame(st, sv) && first_given(st, kft, argtypes) !== nothing
        left = in_julias ? nothing : asks!(st, sv, fm, kft, atype, methods_of(ms), code_of(atype), rest, jrt; reads = stated === nothing && readable(st, sv, ms))
        ft === typeof(Core.kwcall) && keywords_fit!(st, sv, fm, atype, max_methods)
    elseif fm isa Module && !is_julias(fm)
        asked!(st, :passed, TW._package_root(fm))
        passed(fm) || fault!(st, sv, :notyet, fm, Msg("not yet: an obligation on another package's code that no check discharged: ", atype))
    end
    # (a typed place's conversion of a value whose type is not wholly known, `Vector` to `Vector{Int}`: each element's is
    # Julia's to settle at run time)
    !quiet && kft === typeof(convert) && !Base.isdispatchtuple(atype) && nargs(argtypes) == 3 && argtypes[2] isa Const && argtypes[2].val isa Type && !ask_below(st, widenconst(argtypes[3]), argtypes[2].val) &&
        fault!(st, sv, :residual, fm, Msg("rests on Base's undeclared convert at ", atype); residual = true)
    own_frame(st, sv) && push!(frame_notes(st, sv).obligations, Obligation(atype, frame_method(sv)))
    row!(st, sv, :obligation, atype)
    # (every argument a constant, as a module's global read as `M.x`: the result is Julia's own inference of the call,
    # its constant where Julia folds it; the obligation's rules above hold as at any concrete call)
    known = known_args(st, argtypes)
    left === nothing && all(a -> a isa Const, argtypes) && return asked(raise_checked_known(interp, st, sv, dflt(), atype, fm, max_methods, known))
    rt, exct, by = julia_known(st, atype, known, max_methods)
    # (the same of a call that Julia's method takes and raises in, a value that the replacements make given to it: `logging_error`)
    if rt === Union{} && is_julias(fm)
        r = replaced_result(interp, st, atype; alone = true)
        r === nothing || r === Union{} || return done(r)
    end
    split_raise_rule!(st, sv, fm, atype, atype, max_methods, known)
    return asked(answers_read(raise_checked(interp, st, sv, done(told(st, sv, arginfo, atype, rt), exct), atype, fm, by), interp, st, sv, kft, fm, atype, argtypes, ms, rt, reader, left))
end

# What a function's answer says of its argument (`isnothing(x)`, `!isnothing(h.a)`), at concrete types: Julia's own
# inference of the one method the call runs tells it (`InterConditional`), of a variable, of a field read off one, or of
# the test an argument is.
function told(st::State, sv, arginfo::CC.ArgInfo, @nospecialize(atype), @nospecialize(rt))
    (; fargs, argtypes) = arginfo
    (rt === Bool && fargs isa Vector{Any} && sv isa CC.InferenceState) || return rt
    cis = code_of(atype)
    length(cis) == 1 || return rt
    c = CC.cached_return_type(only(cis))
    (c isa CC.InterConditional && c.slot <= length(fargs) && !any(a -> a isa Core.TypeofVararg, argtypes)) || return rt
    CC.can_propagate_conditional(c, argtypes) && return CC.propagate_conditional(c, argtypes[c.slot]::CC.Conditional)
    a = widenconst(argtypes[c.slot])
    t, e = ask_meet(st, a, widenconst(c.thentype)), ask_meet(st, a, widenconst(c.elsetype))
    # (no value of the argument's type is on one side: `ismissing` of a `Bool`)
    t === Union{} && return e === Union{} ? rt : Const(false)
    e === Union{} && return Const(true)
    slot = CC.ssa_def_slot(fargs[c.slot], sv)
    slot isa Core.SlotNumber || (slot = field_read(st, sv, fargs[c.slot], a))
    return slot === nothing || t === e ? rt : tested(slot, t, e)
end

# At concrete types what Julia's code does with the answers of the code it was given is asked as at open ones: the call is
# read, where such an answer may be of several types, and in turn each call in that reading which passes the code on (`asks!`
# asks of the first what its code runs; of one in a reading that cannot be read itself, too). The result is `call`'s, Julia's own.
function answers_read(call::CC.Future, interp::BoundsInterp, st::State, sv, @nospecialize(kft), @nospecialize(fm), @nospecialize(atype),
                      argtypes::Vector{Any}, ms, @nospecialize(rt), reader, left = nothing)
    given = first_given(st, kft, argtypes)
    given === nothing && return call
    in_julias = julia_frame(st, sv)
    in_julias || left !== nothing || answer_of_several(st, atype) !== nothing || return call
    q = Any[given, fm, atype, call, kft, argtypes, ms, rt, left]          # (the closures hold no type of their own: `OpenCall`)
    function unread(why)
        st.sv = sv
        local given, fm, atype, call, kft, argtypes, ms, rt, left = q
        left === nothing || fault!(st, sv, :notyet, fm, Msg(left, why))
        in_julias && asks!(st, sv, fm, kft, atype, methods_of(ms), code_of(atype), argtypes[2:end], rt)
        a = answer_of_several(st, atype)
        a === nothing || fault!(st, sv, :notyet, fm, Msg("not yet: Julia's code is given ", given, ", and ", a[1], " answers one of several types there, ", a[2], ": ", atype, why))
        return call
    end
    return read_call(c -> (r = (q[4]::CC.Future)[]; CC.CallMeta(r.rt, r.exct, r.effects, c.info)), interp, st, sv, kft, ms, reader, unread)
end
# a method, not Julia's, that Julia's code of a call runs and whose results there, at all the types it is run at, are several
function answer_of_several(st::State, @nospecialize(atype))
    answers = IdDict{Method,Any}()
    for ci in code_of(atype)
        is_julias((CC.get_ci_mi(ci).def::Method).module) || continue
        for mi in reach_of(ci).insts
            c = owned_ci(mi, nothing)
            c === nothing && continue
            m = mi.def::Method
            t = answers[m] = Union{get(answers, m, Union{}), widenconst(c.rettype)}
            several(t) && return m.sig, t
        end
    end
    return nothing
end

# A declaration of another package settles a call as far as its owner's check goes: refused, it says nothing (a fault);
# never made, or passed on what it rests on itself, the call rests on that. (At concrete types `asks!` asks it of each method.)
function ask_owner!(st::State, sv, @nospecialize(fm), @nospecialize(atype))
    (fm isa Module && !is_julias(fm) && !within(fm, st.root)) || return nothing
    P = TW._package_root(fm)
    asked!(st, :checked, P)
    c = checked(P)
    c === false && return fault!(st, sv, :obligation, fm, Msg("a declaration of a package whose check refused it: ", atype, why_ended(fm)))
    c === nothing && return fault!(st, sv, :residual, fm, Msg("rests on a declaration that no check read, ", P, "'s: ", atype); residual = true)
    asked!(st, :residuals, P)
    residuals_of(P) > 0 && fault!(st, sv, :residual, fm, Msg("rests on what ", P, "'s check rests on, at ", atype); residual = true)
    return nothing
end
# `convert` to a type the value has: the value (Base's rule for `convert`), where every method under the bound is Julia's
function converts_to_own(st::State, @nospecialize(atype), argtypes::Vector{Any})
    nargs(argtypes) == 3 || return false
    t = argtypes[2] isa Const ? Type{argtypes[2].val} : widenconst(argtypes[2])
    t isa DataType && t.name === Type.body.name && t.parameters[1] isa Type || return false
    ask_below(st, widenconst(argtypes[3]), t.parameters[1]) || return false
    ms = matches(under_bound(st, atype)[3])
    return ms isa Vector && all(mm -> is_julias((mm::Core.MethodMatch).method.module), ms)
end

other_package(st::State, @nospecialize(fm)) = fm isa Module && !is_julias(fm) && !within(fm, st.root)
# an argument known by a trait and no more: a box, a value known by its set, a stand-in under a trait
by_trait(st::State, argtypes::Vector{Any}) = any(argtypes[2:end]) do a
    a isa Core.TypeofVararg && return false
    t = widenconst(a)
    return is_box(a) || known_by_set(st, a) || (isstandin(st, t) && TW._istrait_type(st.bound[t]))
end

# a call the library's machinery takes at an open value: every method Julia's lookup finds is a method
# at a box, or the kept forms' method of an operation (lowering §2), never the library's other functions
machinery_call(ms) = ms isa Vector && !isempty(ms) &&
    all(mm -> (x = (mm::Core.MethodMatch).method; at_box(x.sig) || takes_box(x.sig)), ms)

# Another owner's call at an open value (the review of ne5, F5: one rule for an undeclared function of a known owner and for
# a callee that holds a stand-in and names no owner, `fm === nothing`): rule 14's residual where the code is Julia's or
# the library's (typed at the bound by Julia's own inference: nothing is inferred at a stand-in), a fault where it is
# another package's; the "not yet" functions and the module's code given to it (a function, a closure or a callable struct
# of the module, at any depth of an argument) not yet, as at concrete types (the review of ne4, A2); a generated method
# under the bound a fault; a bound no method covers, or an ambiguity under it, a fault; Julia's result `Union{}` by the
# raise rule. Whose code it is: the callee's owner; for a callee of no known owner, the owners of the methods under the
# bound (each Julia's and none the library's, else a fault).
# (a `Bool` of a value that is one of several types, as `isnothing(y)`: what a branch on it knows of the value, the callee's code says)
tests_union(argtypes, @nospecialize(rt)) = widenconst(rt) === Bool && any(a -> !(a isa Core.TypeofVararg) && widenconst(a) isa Union, argtypes[2:end])
const DEFAULT_GETPROPERTY = Ref{Any}(nothing)
default_getproperty() = (m = DEFAULT_GETPROPERTY[]; m === nothing ? (DEFAULT_GETPROPERTY[] = Base.which(getproperty, Tuple{Any, Symbol})) : m)
const DEFAULT_SETPROPERTY = Ref{Any}(nothing)
default_setproperty() = (m = DEFAULT_SETPROPERTY[]; m === nothing ? (DEFAULT_SETPROPERTY[] = Base.which(setproperty!, Tuple{Any, Symbol, Any})) : m)
# (the type of the field that a store names, of a struct whose type is known)
function named_field(argtypes)
    nargs(argtypes) == 3 && argtypes[2] isa Const && argtypes[2].val isa Symbol || return nothing
    T, s = widenconst(argtypes[1]), argtypes[2].val
    return T isa DataType && isconcretetype(T) && hasfield(T, s) ? fieldtype(T, s) : nothing
end
function other_owner_open_call(interp::BoundsInterp, st::State, sv, @nospecialize(kft), @nospecialize(fm), @nospecialize(atype),
                               argtypes::Vector{Any}, max_methods::Int, reader)
    # Base's default `getproperty` the only method under the bound: its body, `getfield(x, f)`, the field read it is, typed
    # by the table of builtins
    if fm !== nothing && kft === typeof(getproperty) && nargs(argtypes) == 3
        _, _, G0 = under_bound(st, atype)
        ms0 = matches(G0)
        if ms0 isa Vector && length(ms0) == 1 && (ms0[1]::Core.MethodMatch).method === default_getproperty()
            row!(st, sv, :builtin, atype)
            frt = CC.builtin_tfunction(interp, getfield, argtypes[2:3], sv)
            frt === Union{} && fault!(st, sv, :nomethod, fm, Msg("a field no type under the bound has: ", argtypes[3] isa Const ? argtypes[3].val : Symbol, " at ", widenconst(argtypes[2])))
            return done(frt)
        end
    end
    if fm !== nothing && !is_julias(fm) && kft isa DataType && kft.name === Type.body.name
        ms = matches(under_bound(st, atype)[3])
        if ms isa Vector && !isempty(ms) && all(mm -> implicit_ctor((mm::Core.MethodMatch).method), ms)
            row!(st, sv, :implicit, atype)
            settles!(interp, st, sv, fm, atype)
            q = Any[fm, atype]          # (the closure holds no type of its own: `OpenCall`)
            return read_call(identity, interp, st, sv, kft, ms, reader, function (why)
                st.sv = sv
                fault!(st, sv, :openvalue, q[1], Msg("a type's implicit constructor, whose conversion of an argument to its field's type is not known to hold: ", q[2], why))
                return done(Any)
            end)
        end
    end
    if isfn(kft, NOT_YET_FNS)
        fault!(st, sv, :notyet, fm, Msg("not yet: ", kft, " at an open value"))
        row!(st, sv, :notyet, atype)
        return done(Any)
    end
    gen, _, G = under_bound(st, atype)
    ms = matches(G)
    quiet = julias_own(st, sv, kft, argtypes)
    if ms isa Vector
        for mm in ms
            isdefined((mm::Core.MethodMatch).method, :generator) && !quiet &&
                fault!(st, sv, :generated, fm, Msg("a generated function at an open value: its generator reads the type, ", mm.method.name))
        end
    end
    julias = fm === nothing ?
        (ms isa Vector && !isempty(ms) && all(mm -> (x = (mm::Core.MethodMatch).method; is_julias(x.module) && !within(x.module, TW)), ms)) :
        is_julias(fm)
    if !julias
        # (a call over a union that no one declaration states: declared where each split is)
        d = fm === nothing ? nothing : declared_splits(interp, st, sv, kft, atype)
        if d !== nothing
            ask_owner!(st, sv, fm, atype)
            row!(st, sv, :declared, atype)
            return done(d)
        end
        d = member_result(st, sv, kft, atype; own = true)
        d === nothing || return done(d)
        if fm === nothing
            why = !(ms isa Vector) ? "more than 60 methods" : isempty(ms) ? "no method" :
                  all(mm -> within((mm::Core.MethodMatch).method.module, st.root), ms) ? "the module's own methods (not yet read so)" :
                  "methods of other owners"
            fault!(st, sv, :openvalue, nothing, Msg("a callee that holds a stand-in has no known owner (under the bound: ", why, "): ", atype))
        else
            fault!(st, sv, :openvalue, fm, Msg("another package's undeclared function at an open value: ", atype))
        end
        row!(st, sv, :fault, atype)
        return done(Any)
    end
    if fm !== nothing && any(p -> of_abstract(st, p), (Base.unwrap_unionall(atype)::DataType).parameters[2:end])
        d = member_result(st, sv, kft, atype)
        d === nothing || return done(d)
    end
    if quiet
        # (what it raises, or leaves to dispatch, is Julia's: a method that is not there is said where Julia's code is called)
        lacks_at(st, gen, G) && lack!(st, sv, gen, atype, G isa Vector && isempty(G))
    elseif !(G isa Vector && isempty(G))
        settles!(interp, st, sv, fm, atype)
    elseif G isa Vector && isempty(G)
        fault!(st, sv, :nomethod, fm, Msg("no method under the bound: ", atype))
    end
    ambiguous(G) && !quiet && fault!(st, sv, :dispatch, fm, Msg("an ambiguity for some type under the bound: ", atype))
    fault!(st, sv, :residual, fm, fm === nothing ? Msg("rests on Julia's methods of a callee that holds a stand-in at ", atype) :
                                                   Msg("rests on ", fm, "'s undeclared ", kft, " at ", atype); residual = true)
    row!(st, sv, :residual, atype)
    known = known_args(st, gen, argtypes)
    rt, exct, by = julia_known(st, gen, known, max_methods)
    given = first_given(st, kft, argtypes)
    if given === nothing && !isconcretetype(widenconst(rt)) && rt !== Union{}
        d = member_result(st, sv, kft, atype)
        d === nothing || return done(both_results(st, d, open_vars(widenconst(rt))))
    end
    q = OpenCall(interp, st, sv, kft, fm, atype, gen, argtypes, max_methods, ms, known, rt, exct, by, given, quiet)
    given === nothing && (isconcretetype(widenconst(rt)) || rt === Union{}) && !tests_union(argtypes, rt) &&
        return code_frame(st, sv) && !calls_known(st, gen) ? read_call(call -> settled_as(q, call), interp, st, sv, kft, ms, reader, why -> unread(q, ""); raises = true) : at_bound(q, "")
    # else the call is read
    return read_call(call -> as_read(q, call), interp, st, sv, kft, ms, reader, why -> unread(q, why); raises = rt === Union{})
end
# An operation at a value of another package's type that is a member of the operation's trait, `iterate(v)` at `v::Ring{T}`: the
# contract's result, which the package's check held the type to. The memberships that count are the type's own package's, the
# function's and Julia's, which no later package adds to. (Julia's says so of every array: named, as the call rests on it.)
# So at a value of one of Julia's abstract types that the library declares a member with every type under it, `v[i]` at `v::AbstractVector{T}`:
# no method is asked, for the type that has it is not known; the contract states it, and the call rests on it by name.
is_open_container(@nospecialize(J)) = J isa DataType && isabstracttype(J) && J !== Any && !isempty(J.parameters) && is_julias(J.name.module) && !TW._istrait_type(J)
of_abstract(st::State, @nospecialize(p)) = container_at(st, p) !== nothing
# (the abstract container at a place: the type itself, or what a variable is bounded by, `P <: AbstractVector{T}`; the variables a bound
# leaves open, `P <: AbstractVector{<:Floatable}`, are a stand-in each, the same at each question)
function container_at(st::State, @nospecialize(p))
    isstandin(st, p) || return is_open_container(p) && !Base.has_free_typevars(p) ? p : nothing
    B = get(st.bound, p, nothing)
    is_open_container(Base.unwrap_unionall(B)) || return nothing
    B isa UnionAll || return B
    F = narrow_to!(st, p, B)
    return F isa DataType && F !== p ? supertype(F) : nothing
end
function member_result(st::State, sv, @nospecialize(kft), @nospecialize(atype); own::Bool = false)
    d = nothing
    for p in (Base.unwrap_unionall(atype)::DataType).parameters[2:end]
        A = container_at(st, p)
        at = atype
        if A !== nothing
            A === p || (at = substitute(atype, IdDict{Any,Any}(p => A)); p = A)
        else
            (p isa DataType && isconcretetype(p) && holds_standin(st, p) && !isstandin(st, p) && !is_julias(p.name.module)) || continue
            # (a member's operations are held to the contract by its owner's check: another package's that has passed, or this one, whose method
            # for an operation of Julia's is read)
            if within(p.name.module, st.root)
                own || continue
            else
                asked!(st, :passed, TW._package_root(p.name.module))
                passed(p.name.module) || continue
            end
        end
        fr = fn_module(kft)
        for (X, m) in memberships(st, p)
            is_julias(m.module) || within(m.module, TW._package_root(p.name.module)) || (fr isa Module && within(m.module, TW._package_root(fr))) || continue
            es = Any[]
            CC.operation_entries!(es, kft, X, 0)
            for e in es
                r = CC.operation_entry_result(e::Core.SimpleVector, at)
                r === nothing && continue
                is_julias(m.module) && fault!(st, sv, :residual, m.module, Msg("rests on ", p, " being a member of ", X, " as every such type is, at ", atype); residual = true)
                d = d === nothing ? r : ask_meet(st, d, r)
            end
        end
    end
    d === nothing || row!(st, sv, :declared, atype)
    return d
end
# The contract's result `d` and Julia's own at the bound, `rt`: each holds at every run that returns, so the call has the narrower (the contract
# of `iterate` states no type of the state; the method's `Int` is Julia's). Julia's is in variables and `d` in stand-ins, and a stand-in lies
# under no part of a union that bounds it: where the meet loses what the two share at the bound, the contract's result stands.
function both_results(st::State, @nospecialize(d), @nospecialize(rt))
    I = ask_meet(st, d, rt)
    at(T) = holds_standin(st, T) ? first(generalize(st, T)) : T
    return I !== Union{} && ask_below(st, ask_meet(st, at(d), rt), at(I)) ? I : d
end
# (each trait the type is a member of, at its parameters, and the membership's method. No question of the verdict's: the callers count those
# that no later package adds to.)
memberships(st::State, p::DataType) = (ms = get(st.tabs.members, p, nothing); ms === nothing ? (st.tabs.members[p] = _memberships(st, p)) : ms)
function _memberships(st::State, p::DataType)
    ms = matches(lookup(Tuple{typeof(Core.implements), Any, Type{p}}, LACKS_LIMIT, st.world))
    out = Tuple{Any,Method}[]
    ms isa Vector || return out
    for mm in ms
        m = (mm::Core.MethodMatch).method
        q = (Base.unwrap_unionall(m.sig)::DataType).parameters[2]
        X = q isa DataType && q.name === Type.body.name ? q.parameters[1] : nothing
        vs, t = TypeVar[], m.sig
        while t isa UnionAll; push!(vs, t.var); t = t.body; end
        X = X === nothing ? nothing : try at_vars(X, Pair{TypeVar,Any}[v => x for (v, x) in zip(vs, mm.sparams) if !(x isa TypeVar)]) catch; nothing end
        X isa DataType && !Base.has_free_typevars(X) && TW._istrait_type(X) && p <: X && push!(out, (X, m))
    end
    return out
end
function declared_splits(interp::BoundsInterp, st::State, sv, @nospecialize(kft), @nospecialize(atype))
    has_contract_fn(kft) || return nothing
    ss = _splits_of(atype)
    ss isa Vector || return nothing
    d = Union{}
    for s in ss
        ask_declared!(st, kft, s)
        r = by_declaration(interp, st, sv, s, nothing)
        (r === nothing || !taken(st, s)) && return nothing
        d = Union{d, widenconst(r)}
    end
    return d
end
# **The conversion of a container is one of each item** (`Vector{T}` to `Vector{Int}`; a tuple, a named tuple, a dictionary, a set): the first
# that no method takes at every type, no declaration states and that is not of a value to its own type, as a call's type; else `nothing`.
target_of(@nospecialize(a)) = a isa Const ? (a.val isa Type ? a.val : Any) : (T = widenconst(a); T isa DataType && T.name === Type.body.name && !(T.parameters[1] isa TypeVar) ? T.parameters[1] : Any)
function unstated_item(interp::BoundsInterp, st::State, sv, argtypes::Vector{Any})
    T, S = target_of(argtypes[2]), widenconst(argtypes[3])
    (T isa DataType && !Base.has_free_typevars(T) && !isstandin(st, T)) || return nothing
    for U in (S isa Union ? Base.uniontypes(S) : Any[S])
        i = _unstated_item(interp, st, sv, T, U, 0)
        i === nothing || return i
    end
    return nothing
end
function _unstated_item(interp::BoundsInterp, st::State, sv, T::DataType, @nospecialize(S), depth::Int)
    (depth > 4 || S === Union{} || ask_below(st, S, T)) && return nothing
    for (t, s) in item_types(T, S), u in Base.uniontypes(open_vars(s))
        ask_below(st, u, t) && continue
        if t isa DataType && !isempty(item_types(t, u))
            i = _unstated_item(interp, st, sv, t, u, depth + 1)
            i === nothing || return i
            continue
        end
        c = Tuple{typeof(convert), Type{t}, u}
        if holds_standin(st, c)
            ask_declared!(st, typeof(convert), c)
            r = try CC.declared_operation_result(interp, Any[c.parameters...], c) catch; nothing end
            r === nothing || continue
        else
            Base.isdispatchtuple(Tuple{u}) && taken(st, c) && continue
        end
        return c
    end
    return nothing
end
# (a tuple's places, a named tuple's with its names)
function places_of(@nospecialize(T))
    u = Base.unwrap_unionall(T)
    u isa DataType || return nothing
    names = ()
    if u.name === Base.unwrap_unionall(NamedTuple).name
        names, t = u.parameters
        names isa Tuple || return nothing
        u = Base.unwrap_unionall(t isa TypeVar ? t.ub : t)
    end
    (u isa DataType && u <: Tuple && !any(p -> p isa Core.TypeofVararg, u.parameters)) || return nothing
    return names, Any[u.parameters...]
end
# (`Vector{E} where E<:T`: what a comprehension gives is typed by what it holds)
function items_of(@nospecialize(S))
    u = Base.unwrap_unionall(S)
    return u isa DataType && u.name === Array.body.body.name && u.parameters[1] isa TypeVar ? open_vars(u.parameters[1]) : eltype(S)
end
array_to_array(@nospecialize(T), @nospecialize(S)) = (u = Base.unwrap_unionall(S); T isa DataType && u isa DataType && T.name === u.name === Array.body.body.name && T.parameters[2] === u.parameters[2])
# the types of the items of two containers of one kind, place by place; none where they are not
function item_types(T::DataType, @nospecialize(S))
    out = Tuple{Any,Any}[]
    if T <: AbstractArray ? S <: AbstractArray : T <: AbstractSet ? S <: AbstractSet : false
        push!(out, (eltype(T), items_of(S)))
    elseif T <: AbstractDict && S <: AbstractDict
        push!(out, (keytype(T), keytype(S)), (valtype(T), valtype(S)))
    elseif (a = places_of(T)) !== nothing && (b = places_of(S)) !== nothing && a[1] == b[1] && length(a[2]) == length(b[2])
        append!(out, Tuple{Any,Any}[(x, open_vars(y)) for (x, y) in zip(a[2], b[2])])
    end
    return out
end
# A call of Julia's function at a union, where each split is an operation of the set of an open value, a call that a declared signature states, or
# a call at types that hold none, which Julia's own inference answers; one at least the first. The union of the results, or `nothing`.
quiet_union(argtypes::Vector{Any}) = !any(a -> !(a isa Core.TypeofVararg) && widenconst(a) isa Union, @view argtypes[2:end])
function stated_splits(interp::BoundsInterp, st::State, sv, @nospecialize(kft), @nospecialize(atype), max_methods::Int)
    ss = _splits_of(atype)
    ss === :many && return nothing
    ss === nothing && (ss = Any[atype])
    d = Union{}
    stated = false
    for s in ss
        ps = Any[(Base.unwrap_unionall(s)::DataType).parameters...]
        if holds_standin(st, s)
            ask_declared!(st, kft, s)
            r = try CC.declared_operation_result(interp, ps, s) catch; nothing end
            stated |= r !== nothing
            # (a declared signature, as the conversion of a value to the type it has)
            r === nothing && taken(st, s) && (r = by_declaration(interp, st, sv, s, nothing))
            r === nothing && return nothing
        else
            (Base.isdispatchtuple(s) && taken(st, s)) || return nothing
            r = first(julia_rtx(st, s, max_methods))
            r === Union{} && return nothing
        end
        d = Union{d, widenconst(r)}
    end
    return stated ? d : nothing
end
# `0.5 * x * y`: Base calls `+` and `*` of several values for the first two, then for the result and the next (`*(a, b, c, xs...)`); each such call stated
is_chain(@nospecialize(kft), argtypes::Vector{Any}) = (kft === typeof(+) || kft === typeof(*)) && length(argtypes) > 3 && !any(a -> a isa Core.TypeofVararg, argtypes)
function stated_chain(interp::BoundsInterp, st::State, sv, @nospecialize(kft), @nospecialize(atype), max_methods::Int)
    ps = (Base.unwrap_unionall(atype)::DataType).parameters
    d = ps[2]
    for p in ps[3:end]
        t = Tuple{kft, d, p}
        d = holds_standin(st, t) ? stated_splits(interp, st, sv, kft, t, max_methods) :
            Base.isdispatchtuple(t) && taken(st, t) ? widenconst(first(julia_rtx(st, t, max_methods))) : nothing
        (d === nothing || d === Union{}) && return nothing
    end
    return d
end
# What such a call was asked with, for the rules that answer it after it was read (a struct: a closure over a type is a type
# of its own, compiled for each call)
struct OpenCall
    interp::BoundsInterp
    st::State
    sv::Any
    kft::Any
    fm::Any
    atype::Any
    gen::Any
    argtypes::Vector{Any}
    max_methods::Int
    ms::Any
    known::Any
    rt::Any
    exct::Any
    by::Any
    given::Any
    quiet::Bool
end
# (a call that Julia's answer settles is read for what it calls that the bound does not state, no more; not where Julia's own
# code of it at the bound leaves no call to dispatch, nor names one that no method takes: each has a method there)
function unread(q::OpenCall, @nospecialize(why))
    q.st.sv = q.sv
    none_takes!(q.st, q.sv, q.kft, Reach[reach_of(ci) for ci in code_of(q.gen)])
    r = general_method(q)
    r === nothing && return at_bound(q, why)
    return CC.Future{CC.CallMeta}(r::CC.Future, q.interp, q.sv) do r, interp, sv
        st = q.st
        st.sv = sv
        ls = r.edge === nothing ? Tuple{Any,Bool}[] : lacks_of(st, interp.owner, Any[r.edge])
        note_lacks!(st, sv, q.kft, ls)
        r.edge === nothing || push_edges!(st.cands, (r.edge,))
        return at_bound(q, why)[]
    end
end
# A call of more methods than are read (`x < y`): the one that takes every type under the bound is what a type runs that has
# none of its own, and is read for what it calls that the bound does not state
function general_method(q::OpenCall)
    st, sv = q.st, q.sv
    (q.ms isa Vector && length(q.ms) <= READ_ARMS) && return nothing
    (reads_here(st, sv) && names_open(st, q.atype)) || return nothing
    ms = matches(lookup(q.gen, LACKS_LIMIT, st.world))
    ms isa Vector || return nothing
    i = findfirst(mm -> (mm::Core.MethodMatch).fully_covers, ms)
    (i === nothing || !is_julias(ms[i].method.module) || !readable_method(st, ms[i].method)) && return nothing
    m = ms[i].method
    st.allow_inner = true
    try
        return CC.abstract_call_method(q.interp, m, q.atype, mkmatch(q.atype, m, true).sparams, false, CC.StmtInfo(false, false), sv)
    finally
        st.allow_inner = false
    end
end
calls_known(st::State, @nospecialize(gen)) = haskey(st.tabs.stated, gen) || (cis = code_of(gen); !isempty(cis) && all(ci -> CC.is_nodyncall(CC.decode_effects(ci.ipo_purity_bits)) && (r = reach_of(ci); r.complete && isempty(r.lacks)), cis))
function settled_as(q::OpenCall, call::CC.CallMeta)
    r = at_bound(q, "")[]::CC.CallMeta
    es = Any[]; CC.add_edges!(es, call.info)
    # (nothing of it is missing: read once)
    isempty(lacks_of(q.st, q.interp.owner, es)) && all(e -> !(e isa Core.CodeInstance) || CC.get_ci_mi(e) in q.st.whole, es) && (q.st.tabs.stated[q.gen] = nothing)
    return CC.CallMeta(r.rt, r.exct, r.effects, call.info)
end
# what Julia's own inference says at the bound, where that settles the call: a concrete result, no code given
function at_bound(q::OpenCall, @nospecialize(why))
    st, sv, fm, rt = q.st, q.sv, q.fm, q.rt
    st.sv = sv
    if q.given !== nothing
        fault!(st, sv, :notyet, fm, Msg("not yet: another owner's ", fm === nothing ? "callee of no known owner" : "undeclared function",
                                        " given ", q.given, " at an open value: ", q.atype, why))
        return done(Any)
    end
    asks!(st, sv, fm, q.kft, q.atype, methods_of(q.ms), code_of(q.gen), q.argtypes[2:end], rt; open = true)
    split_raise_rule!(st, sv, fm, q.atype, q.gen, q.max_methods, q.known)
    # Julia's result at the bound states nothing in the variable's terms: the code after it is typed at the bound
    isconcretetype(widenconst(rt)) || rt === Union{} || q.quiet ||
        fault!(st, sv, :notyet, fm, Msg("not yet: Julia's ", fm === nothing ? "callee that holds a stand-in" : string("undeclared ", q.kft),
                                        " at an open value, its result at the bound ", widenconst(rt), " (no declaration states it in the variable's terms)", why))
    return raise_checked(q.interp, st, sv, done(rt, q.exct), q.atype, fm, q.by, q.gen)
end
# the result of its reading, met with what Julia's own inference says
function as_read(q::OpenCall, call::CC.CallMeta)
    split_raise_rule!(q.st, q.sv, q.fm, q.atype, q.gen, q.max_methods, q.known)
    q.rt === Union{} && raise_rule!(q.st, q.sv, q.fm, q.atype, q.gen, q.exct, q.by)
    return isconcretetype(widenconst(q.rt)) && !isconcretetype(widenconst(call.rt)) ? CC.CallMeta(q.rt, call.exct, call.effects, call.info) : call
end

# ------------------------------------------------------------------------- Julia's code read as the module's own

# A call of Julia's function that Julia's own inference at the bound does not settle (a result that is not concrete there,
# or code given to it) is read: each method under the bound is an arm by substitution, as at the module's own function
# (`findall`), and its body is typed by the engine's rules, each of its calls in turn. A reading in which no frame notes a
# fault types the call in the variables' terms, and what it runs of the code it was given is read at the types it runs it
# at. Else the reading says nothing, and the call is what it is without it (`fallback`, given the reading's first fault).
const READ_ARMS = 8             # the methods of one call
const READ_DEPTH = 32           # Julia's frames in progress, one read inside another
readable_method(st::State, m::Method) = (julias_code(m) || within(m.module, st.root)) && !isdefined(m, :generator) && !CC.is_nospecializeinfer(m)
function readable(st::State, sv, ms)
    (reads_here(st, sv) && ms isa Vector && 0 < length(ms) <= READ_ARMS) || return false
    return all(mm -> mm isa Core.MethodMatch && readable_method(st, mm.method), ms)      # (an ambiguity is marked in the list)
end
reads_here(st::State, sv) = sv isa CC.InferenceState && engine_frame(st, sv) &&
    count(x -> x isa CC.InferenceState && julia_frame(st, x), sv.callstack::Vector{AbsIntState}) < READ_DEPTH
# (an arm at types that hold no stand-in is a frame of the engine's too)
read_arm!(st::State, mm::Core.MethodMatch) =
    holds_standin(st, mm.spec_types) || within(mm.method.module, st.root) || push!(st.tabs.arms, CC.specialize_method(mm))
# (`raises`: every run raises under the bound too, by Julia's own inference)
function read_call(clean, interp::BoundsInterp, st::State, sv, @nospecialize(kft), ms, reader, fallback; raises::Bool = false)
    readable(st, sv, ms) || return fallback("")
    cs = frame_notes(st, sv).consts
    n = length(cs)
    from = length(st.pass) + 1
    call = reader(kft)::CC.Future
    return CC.Future{CC.CallMeta}(call, interp, sv) do call, interp, sv
        st.sv = sv
        es = Any[]
        CC.add_edges!(es, call.info)
        n = min(n, length(cs))
        foreach(c -> push!(es, c[2]), cs[n+1:end])
        # (a frame read again at constants: what it noted at the types alone is no call's)
        foreach(e -> named_const(e, cs) && push_edges!(st.cands, (e,)), es)
        filter!(e -> !named_const(e, cs), es)
        f = call.info isa CC.NoCallInfo ? Msg("no method read") : first_fault(st, sv, interp.owner, es)
        # (in a cycle the callee's result is not known yet)
        # (a raise on purpose, `sum` of nothing, is one at every type under the bound: Julia's own inference there says so or not by what it
        # inferred before, so the reading's frames are asked)
        f === nothing && call.rt === Union{} && !raises && why_raised(interp.owner, es) !== :purpose && !any(e -> e isa Core.MethodInstance && owned_ci(e, interp.owner) === nothing, es) && (f = Msg("it raises at the stand-in and may return under the bound"))
        TRACE[] && trace(:read, (CC.frame_instance(sv).def, kft, call.rt, call.exct, f))
        if f === nothing
            own_frame(st, sv) && say_lacks!(st, sv, kft, lacks_of(st, interp.owner, es))
            return clean(call)::CC.CallMeta
        end
        # (what the bound does not state is said of a reading that failed too, where the arguments are known there)
        note_lacks!(st, sv, kft, Tuple{Any,Bool}[(l[1], l[2] && is_conversion(l[1])) for l in lacks_of(st, interp.owner, es) if (l[2] && is_conversion(l[1]) && !to_abstract(l[1])) || farness(l[1])[1:2] == (0, 0)])
        dropped!(st, es, from)
        resize!(cs, n)
        r = fallback(Msg("; read, ", innermost(f)))::CC.Future
        return r[]
    end
end
# why a reading in which no frame notes a fault raises at every run, by the exceptions of the frames that never return (as `raise_kind`)
function why_raised(owner, es, depth::Int = 0)
    depth > 16 && return :unknown
    ks = Symbol[]
    for e in es
        c = e isa Core.MethodInstance ? something(owned_ci(e, owner), owned_ci(e, nothing), Some(nothing)) : e isa CC.InferenceResult ? owned_ci(e, owner) : e
        (c isa Core.CodeInstance && c.rettype === Union{}) || continue
        xs = Base.uniontypes(c.exctype)
        push!(ks, any(E -> E isa Type && E !== Union{} && E <: MethodError, xs) ? :method : !any(E -> E isa Type && MethodError <: E, xs) ? :purpose :
                  isdefined(c, :edges) ? why_raised(owner, c.edges, depth + 1) : :unknown)
    end
    return isempty(ks) ? :unknown : _combine_raises(ks)
end
# (a reading in a reading says why of its own: the last says it all)
function innermost(m::Msg)
    for p in m.parts
        p isa Msg || continue
        length(p.parts) == 2 && p.parts[1] == "; read, " && return innermost(p.parts[2])
        r = innermost(p)
        r === p || return r
    end
    return m
end
# **What Julia's code calls that the bound does not state.** A call in Julia's code that some type under the bound has no
# method for is that code's, and rests on Julia as its caller's residual says (rule 14). The check has seen it, so the
# caller's verdict names it: `sort` calls `isless` at the variable's type. (An operation on a value of the variable's type, or
# on the type: a public function of Julia's, called at it. Its internal functions call each other where Julia knows.) Where no type has one and the call names a type of
# the module's own, nothing rests on a type someone may bring: every run that gets there raises, a fault.
struct CallText
    sig::Any
end
function Base.print(io::IO, x::CallText)
    vs = Any[]
    t = x.sig
    while t isa UnionAll
        push!(vs, t.var); t = t.body
    end
    kw = t.parameters[1] === typeof(Core.kwcall) && length(t.parameters) >= 3
    f = t.parameters[kw ? 3 : 1]
    print(io, "`", isdefined(f, :instance) ? f.instance : f isa DataType && f.name === Type.body.name ? f.parameters[1] : f, "(",
          join((string("::", p) for p in t.parameters[(kw ? 4 : 2):end]), ", "), ")`", isempty(vs) ? "" : string(" where {", join(vs, ", "), "}"))
end
function lack!(st::State, sv, @nospecialize(gen), @nospecialize(atype), none::Bool)
    names_open(st, atype) || return nothing
    known_conversion(atype) && !to_abstract(atype) && return add_lack!(frame_notes(st, sv).beyond, gen, true)
    n = frame_notes(st, sv).lacks
    return add_lack!(n, gen, none && names_own(st, atype))
end
# **A conversion between two known types that nothing states** (finding 776): a store into an array, a dictionary or a field converts, and every
# type a program brings for the variables runs that very call; so it is a fault, though Julia's code makes it. Not where the reading knows the
# target or the value by a variable of its own or not at all (`sort`'s places): there the call is named (`lack!`)
function known_conversion(@nospecialize(sig))
    ps = (Base.unwrap_unionall(sig)::DataType).parameters
    (length(ps) == 3 && ps[1] === typeof(convert)) || return false
    T, S = ps[2], ps[3]
    return T isa DataType && T.name === Type.body.name && !Base.has_free_typevars(T) && S isa DataType && S !== Any && !Base.has_free_typevars(S) &&
        (isconcretetype(S) || S.name === Type.body.name)
end
is_conversion(@nospecialize(sig)) = (Base.unwrap_unionall(sig)::DataType).parameters[1] === typeof(convert)
# (`convert(Real, x)`, an arm of Julia's code that the value's own type does not take: `sum`)
to_abstract(@nospecialize(sig)) = (T = target_of((Base.unwrap_unionall(sig)::DataType).parameters[2]); T isa DataType && isabstracttype(T))
# What a refused call of a conversion or of a number needs in the package's text: a bound that states it, or the call that converts
function stated_by(@nospecialize(sig))
    ps = Any[(Base.unwrap_unionall(sig)::DataType).parameters...]
    f = popfirst!(ps)
    any(p -> p isa Core.TypeofVararg, ps) && return ""
    of(@nospecialize(p)) = p isa DataType && p.name === Type.body.name ? p.parameters[1] : nothing
    of_float(@nospecialize(p)) = p isa Union ? of_float(p.a) || of_float(p.b) : p isa TypeVar ? of_float(p.ub) : p isa Type && p !== Union{} && (TW.is_standin(p) || !isconcretetype(p)) && p <: Base.FloatLike
    if f === typeof(convert) && length(ps) == 2
        S = ps[2] isa TypeVar ? ps[2].ub : ps[2]
        T = of(ps[1])
        T === Float64 && return string("; write `Float64(x)`, which `x::T where {T <: Floatable}` states",
                                       of_float(S) ? "; where a `T` stands beside a `Float64`, `0.5 * x`, `oftype(x, 0.5) * x` is a `T`" : "")
        T === Int && return "; write `Int(x)`, which `x::T where {T <: IntegerLike}` states"
        S === Int && return "; `T <: Arithmetic` states that a `T` takes an `Int`"
        S === Float64 && return "; `T <: FloatLike` states that a `T` takes a `Float64`"
        # (a number beside a `Float64` where one of its own type is asked for)
        of_float(T) && (of_float(S) || S isa Union && Float64 <: S) && return "; a `T` beside a `Float64`, `0.5 * x`, is a `T` or a `Float64`: write `oftype(x, 0.5) * x`, which is a `T`"
        of_float(T) && S <: Base.IEEEFloat && return "; `T <: FloatLike` states that a `T` takes a `Float64`; where the value is of a `T` beside one, `(0.5 * x)^2`, write `oftype(x, 0.5) * x`, which is a `T`"
        return "; no declaration states this conversion: convert the value where both types are known, or take a value of the type"
    end
    of(f) === Float64 && length(ps) == 1 && return "; `T <: Floatable` states `Float64(x)`"
    of(f) === Int && length(ps) == 1 && return "; `T <: IntegerLike` states `Int(x)`"
    if length(ps) == 2 && f in (typeof(+), typeof(-), typeof(*), typeof(/), typeof(max), typeof(min), typeof(<), typeof(<=))
        Float64 in ps && return "; `T <: FloatLike` states it beside a `Float64`"
        Int in ps && return "; a number trait (`T <: IntegerLike`, `T <: FloatLike`) states it beside an `Int`"
    end
    # (a function of one type at both places)
    Float64 in ps && any(of_float, ps) && return "; a `T` beside a `Float64`, `0.5 * x`, is a `T` or a `Float64`: write `oftype(x, 0.5) * x`, which is a `T`"
    return ""
end
# an operation at a value of an open type or of one of the module's own (`any_type`: of any) (or at that type itself): of a public function, or of the module's
function names_open(st::State, @nospecialize(atype), any_type::Bool = false)
    ps = Any[(Base.unwrap_unionall(atype)::DataType).parameters...]
    f = ps[1]
    names_own(st, f) && return true
    (f isa DataType && isdefined(f, :instance) && Base.ispublic(f.name.module, nameof(f.instance))) || return false
    return any(@view ps[2:end]) do p
        p = Base.unwrap_unionall(p)
        p isa DataType && p.name === Type.body.name && (p = p.parameters[1])
        p isa TypeVar && (p = Base.unwrap_unionall(p.ub))
        p isa DataType && (any_type || isstandin(st, p) || within(p.name.module, st.root))
    end
end
# whether some type under the bound has no method (past the engine's limit of a lookup, all the methods asked)
const LACKS_LIMIT = 2000
lacks_at(st::State, @nospecialize(gen), G) = G isa Vector ? !covers_bound(G) :
    get!(() -> (ms = matches(lookup(gen, LACKS_LIMIT, st.world)); ms isa Vector && !covers_bound(ms)), st.tabs.lacking, gen)
# whether a type of the module's own is named at any depth
function names_own(st::State, @nospecialize(t), d::Int = 0)
    d > 8 && return false
    t isa Union && return names_own(st, t.a, d + 1) || names_own(st, t.b, d + 1)
    t isa UnionAll && return names_own(st, t.body, d + 1)
    t isa Core.TypeofVararg && return isdefined(t, :T) && names_own(st, t.T, d + 1)
    t isa DataType || return false
    return (!isstandin(st, t) && within(t.name.module, st.root)) || any(p -> names_own(st, p, d + 1), t.parameters)
end
# those of Julia's frames that a reading reaches (the module's own say theirs themselves)
function lacks_of(st::State, owner, es::Vector{Any})
    out = Tuple{Any,Bool}[]
    seen = IdSet{Any}()
    work = Any[]
    push_edges!(work, es)
    known = true
    while !isempty(work)
        x = pop!(work)
        (x in seen || x in st.whole) && continue
        push!(seen, x)
        m = x isa CC.InferenceResult ? x.linfo.def : (x::Core.MethodInstance).def
        m isa Method && is_julias(m.module) || continue
        nt = get(st.notes, x, nothing)
        ci = owned_ci(x, owner)
        if nt !== nothing
            # (such a call may stand on a branch no run takes, `sortperm`'s for integers: certain only in a frame that never returns)
            ends = x isa CC.InferenceResult ? x.result === Union{} : ci !== nothing && ci.rettype === Union{}
            foreach(l -> add_lack!(out, l[1], l[2] && ends), nt.lacks)
            foreach(l -> add_lack!(out, l[1], l[2]), nt.beyond)
            foreach(c -> push!(work, c[2]), nt.consts)
            push_edges!(work, nt.linked)
        end
        ci === nothing ? (known = false) : push_edges!(work, ci.edges, nt)
    end
    known && isempty(out) && union!(st.whole, seen)
    return out
end
# (the plainest first, all of that rank named: an operation on values, then one on a type, at an argument not known, at a type a branch narrowed)
function farness(@nospecialize(sig))
    ps = (Base.unwrap_unionall(sig)::DataType).parameters[2:end]
    narrow(@nospecialize(p)) = p isa TypeVar && !(p.ub === Any || TW._istrait_type(p.ub))
    return (count(p -> narrow(p) || p isa DataType && p.name === Type.body.name && narrow(p.parameters[1]), ps),
            count(p -> p === Any, ps), count(p -> p isa DataType && p.name === Type.body.name, ps))
end
function say_lacks!(st::State, sv, @nospecialize(kft), ls::Vector)
    isempty(ls) && return nothing
    kind, what = lacks_text(kft, ls)
    fault!(st, sv, kind, fn_module(kft), what; residual = kind === :lacks)
    kind === :lacks && row!(st, sv, :lacks, kft)
    return nothing
end
# (a fault where one of them is certain, else what the call rests on)
function lacks_text(@nospecialize(kft), ls::Vector)
    f = kft isa DataType && isdefined(kft, :instance) ? kft.instance : kft isa DataType && kft.name === Type.body.name &&
        (X = Base.unwrap_unionall(kft.parameters[1])) isa DataType ? X.name.name : kft
    ls = sort(ls; by = l -> farness(l[1]))
    function text(xs)
        n = min(length(xs), max(3, count(x -> farness(x[1]) == farness(xs[1][1]), xs)))
        return Msg("`", f, "` calls ", CallText(xs[1][1]), (Msg(", ", CallText(x[1])) for x in xs[2:n])..., length(xs) > n ? Msg(" and ", length(xs) - n, " more") : "")
    end
    none = filter(last, ls)
    isempty(none) || return :nomethod, Msg("no method: ", text(none), is_conversion(none[1][1]) ? stated_by(none[1][1]) : "")
    return :lacks, Msg(text(ls), ", which the bound does not state", StatingTrait(ls[1][1]))
end
# (the trait whose bound would state such a call, found where the text is read)
struct StatingTrait
    sig::Any
end
function Base.print(io::IO, x::StatingTrait)
    F = callee_type(x.sig)
    X = F isa DataType && TW._is_operation_fn(F) ? TW._operation_of(F) : nothing
    X === nothing || print(io, " (a bound by `", X, "` states it)")
end
# What was read and says nothing is no part of the caller's verdict, as an operation's candidates are none: what it ran, and
# the frames it inferred from the pass's `from`th on (a loop's first round leaves some that no edge names)
dropped!(st::State, es::Vector{Any}, from::Int) = (push_edges!(st.cands, es); append!(st.cands, @view st.pass[min(from, end + 1):end]); nothing)
# the first fault of the frames that `es` reach, or `nothing`; a frame in progress is the caller's own cycle: what it notes
# is its caller's too
function first_fault(st::State, sv, owner, es::Vector{Any})
    seen = IdSet{Any}()
    work = Any[]
    push_edges!(work, es)
    whole = true
    while !isempty(work)
        x = pop!(work)
        (x in seen || x in st.clean) && continue
        push!(seen, x)
        nt = get(st.notes, x, nothing)
        if nt !== nothing
            isempty(nt.faults) || (f = nt.faults[1]; return Msg(f.what, " (", f.file, ":", f.line, ")"))
            foreach(c -> push!(work, c[2]), nt.consts)
            push_edges!(work, nt.linked)
        end
        ci = owned_ci(x, owner)
        if ci !== nothing
            push_edges!(work, ci.edges, nt)
        elseif x isa Core.MethodInstance
            whole = false
            nt === nothing && !(x.def isa Method && of_library(x.def)) && !any(y -> y isa CC.InferenceState && CC.frame_instance(y) === x, sv.callstack::Vector{AbsIntState}) &&
                return Msg("a method that inference did not read, ", x.specTypes)
        end
    end
    whole && union!(st.clean, seen)
    return nothing
end
# Code a frame's verdict rests on that Julia's edges of the frame do not name
function link!(st::State, sv, es::Vector{Any})
    n = frame_notes(st, sv)
    append!(n.linked, es)
    push!(n.reads, Core.svec(es...))
    return nothing
end
# One of the module's own methods that another owner's code runs and that is no entry: read at the types it runs at
function read_own!(st::State, sv, mi::Core.MethodInstance)
    n = frame_notes(st, sv)
    any(x -> x === mi, n.linked) && return true
    link!(st, sv, Any[mi])
    interp = st.interp::BoundsInterp
    (mi in st.nested || owned_ci(mi, interp.owner) !== nothing || (haskey(st.notes, mi) && !isempty(st.notes[mi].linked))) && return true
    prev = (st.sv, st.claim, st.claim_pc, st.marking, st.allow_inner, st.reading, st.invoked, st.sink)
    push!(st.nested, mi)
    st.claim = nothing; st.marking = false; st.allow_inner = false; st.reading = st.invoked = nothing; st.sink = nothing
    fr = try CC.typeinf_frame(interp, mi, false) catch; nothing end
    st.sv, st.claim, st.claim_pc, st.marking, st.allow_inner, st.reading, st.invoked, st.sink = prev
    delete!(st.nested, mi)
    fr === nothing && return false
    nt = get!(FrameNotes, st.notes, mi)
    append!(nt.linked, Any[e for e in fr.edges if e isa Core.CodeInstance || e isa Core.MethodInstance])
    push!(nt.linked, mi)                # (read, whatever it reaches)
    return true
end
# Julia's rules by a contract or a declaration are none where the call is read
function CC.declared_operation_result(interp::BoundsInterp, argtypes::Vector{Any}, @nospecialize(atype), sv::Union{AbsIntState,Nothing} = nothing)
    interp.st.reading !== nothing && return nothing
    r = @invoke CC.declared_operation_result(interp::AbstractInterpreter, argtypes::Vector{Any}, atype::Any, sv::Union{AbsIntState,Nothing})
    return r === nothing ? beside_result(interp.st, atype) : r
end
# **An operation whose result names the member beside another type** (`Base.:*(x::Float64, a::Weight)::Union{Self, Float64}`) has no
# entry that Julia's rules read (`_operation_entry`, trait.jl). The contract's own words are read: `Self` is the stand-in under the
# trait, and at a value known by the trait alone, or its box, some type under it.
function beside_result(st::State, @nospecialize(atype))
    atype === Union{} && return nothing
    ps = (Base.unwrap_unionall(atype)::DataType).parameters
    f = length(ps) >= 2 && ps[1] isa DataType && isdefined(ps[1], :instance) ? ps[1].instance : return nothing
    d = nothing
    for i in 2:length(ps)
        S = ps[i]
        S isa DataType || continue
        one = isstandin(st, S)
        X = one ? st.bound[S] : is_box_type(S) ? S.parameters[1] : S
        X isa DataType && TW._istrait_type(X) || continue
        for Y in (X.name === ALL_NAME ? X.parameters[1].parameters : (X,)), (c, env) in TW._contracts_of(Y), op in c.operations
            (op.f === f && op.receiver == i - 1 && length(op.args) == length(ps) - 1 && op.result !== :Self && TW._mentions(op.result, :Self)) || continue
            (op.vararg || !isempty(op.wherevars)) && return Any
            all(j -> (t = op.args[j-1][2]; j == i && (t === nothing || t === :Self) || ask_below(st, ps[j], TW._eval_in(c, t, env, S))), 2:length(ps)) || continue
            v = TypeVar(:Self, X)
            r = TW._eval_in(c, op.result, env, one ? S : v)
            one || (r = r isa Union ? Union{Any[t === v ? X : UnionAll(v, t) for t in Base.uniontypes(r)]...} : UnionAll(v, r))
            d = d === nothing ? r : ask_meet(st, d, r)
        end
    end
    return d
end
CC.declared_call_result(interp::BoundsInterp, @nospecialize(atype), sv::AbsIntState, argtypes::Union{Nothing,Vector{Any}} = nothing) =
    interp.st.reading !== nothing ? nothing :
    @invoke CC.declared_call_result(interp::AbstractInterpreter, atype::Any, sv::AbsIntState, argtypes::Union{Nothing,Vector{Any}})
# **What Julia's code read notes.** Julia's code may dispatch, raise or read a type's identity: that rests on Julia, as the
# residual at its call says (rule 14), and its types hold at every type under the bound all the same. What it is read for is
# the code it was given: a call in it is asked as the module's own only where such code may be among what it runs, an
# argument that names it, or, in a frame it is in, one whose type may hide it or one of several types: **what the code it was
# given answers is the module's, not Julia's**. So there a call holds at each type the answer may have, a branch needs a
# `Bool`, and an assertion holds (`answer_breaks!`), as in the module's own code.
frame_given(st::State, sv) = given_code(st, CC.frame_instance(sv).specTypes)
function hides_code(@nospecialize(t), types::Bool, d::Int = 0)
    d > 8 && return true
    t isa Core.TypeofVararg && return !isdefined(t, :T) || hides_code(t.T, types, d + 1)
    t isa TypeVar && return hides_code(t.ub, types, d + 1)
    t isa Union && return hides_code(t.a, types, d + 1) || hides_code(t.b, types, d + 1)
    t isa UnionAll && return hides_code(t.var.ub, types, d + 1) || hides_code(t.body, types, d + 1)
    t isa DataType || return false
    t.name === Type.body.name && return false
    isabstracttype(t) && (typeintersect(t, Function) !== Union{} || (types && typeintersect(t, Type) !== Union{})) && return true
    return any(p -> p isa Type || p isa TypeVar || p isa Core.TypeofVararg ? hides_code(p, types, d + 1) : false, t.parameters)
end
# a value that may be of one of several types
function several(@nospecialize(a))
    t = widenconst(a isa Core.TypeofVararg ? Base.unwrapva(a) : a)
    return !(t === Union{} || isconcretetype(t) || (t isa DataType && t.name === Type.body.name))
end
# whether a raise of a call in this frame is Julia's own: in its code read, but at an argument that may be such an answer
julias_raise(st::State, sv, @nospecialize(atype)) =
    julia_frame(st, sv) && (isempty(frame_given(st, sv)) || !any(several, @view collect(Any, (Base.unwrap_unionall(atype)::DataType).parameters)[2:end]))
# (a test of an answer leaves it one: `v = default(); isa(v, V) || (v = convert(V, v))` calls `convert` at each type the answer
# may be of and `V` does not hold. What a function given returns, and a variable of the frame that is given such a value)
function at_answer(st::State, sv, fargs)
    (fargs isa Vector{Any} && sv isa CC.InferenceState && julia_frame(st, sv) && !isempty(frame_given(st, sv))) || return false
    code = sv.src.code
    ps = (Base.unwrap_unionall(CC.frame_instance(sv).specTypes)::DataType).parameters
    answer(pc, @nospecialize s) = (t = sv.ssavaluetypes[pc]; t !== CC.NOT_FOUND) && !no_answer(st, sv, s) &&
        (several(t) || (Meta.isexpr(s, :call) && s.args[1] isa Core.SlotNumber && s.args[1].id <= length(ps) && !isempty(given_code(st, ps[s.args[1].id]))))
    for i in 2:length(fargs)
        x = fargs[i]
        while x isa Core.SSAValue
            answer(x.id, code[x.id]) && return true
            x = code[x.id]
        end
        x isa Core.SlotNumber || continue
        for (pc, s) in enumerate(code)
            Meta.isexpr(s, :(=)) && s.args[1] === x && answer(pc, s.args[2]) && return true
        end
    end
    return false
end
# (a value that Julia's code made with none of the code it was given, a call at known types that name none of it:
# `iterate(inds)::NTuple{2, Any}` of an array known to hold something. Its union is Julia's own, and so is the assertion)
function no_answer(st::State, sv, @nospecialize(x))
    (sv isa CC.InferenceState && x isa Core.SSAValue) || return false
    s = sv.src.code[x.id]
    (Meta.isexpr(s, :call) && all(a -> a isa Union{Core.SSAValue, Core.SlotNumber, GlobalRef, QuoteNode, Int, Bool}, s.args)) || return false
    for a in s.args
        a isa Core.SlotNumber && return false       # (read here as a value of the call: what the front end makes of a variable)
        a isa Core.SSAValue || continue
        t = widenconst(sv.ssavaluetypes[a.id])
        (several(t) || !isempty(given_code(st, t))) && return false
    end
    return true
end
# an assertion that some type of the value breaks, a choice by a value that may be no `Bool`
function answer_breaks!(st::State, sv, f::Core.Builtin, argtypes::Vector{Any}, fargs)
    (f === typeassert || f === Core.ifelse) && length(argtypes) >= 2 && !(argtypes[1] isa Core.TypeofVararg) || return nothing
    isempty(frame_given(st, sv)) && return nothing
    f === typeassert && fargs isa Vector{Any} && length(fargs) >= 2 && no_answer(st, sv, fargs[2]) && return nothing
    x = widenconst(argtypes[1])
    st.sv = sv
    if f === Core.ifelse
        x <: Bool || fault!(st, sv, :branch, Core, Msg("Julia's code chooses by an answer that is ", x, ", no Bool"))
    elseif argtypes[2] isa Const && (T = argtypes[2].val; T isa Type)
        ask_below(st, x, T) || (!holds_standin(st, T) && ask_below(st, first(generalize(st, x)), T)) ||
            fault!(st, sv, :result, Core, Msg("Julia's code asserts that an answer is ", T, ", and it is ", x))
    end
    return nothing
end
function julias_own(st::State, sv, @nospecialize(kft), argtypes::Vector{Any})
    julia_frame(st, sv) || return false
    first_given(st, kft, argtypes) === nothing || return false
    gs = frame_given(st, sv)
    isempty(gs) && return true
    any(several, @view argtypes[2:end]) && return false
    types = any(g -> g isa DataType && g.name === Type.body.name, gs)
    return !any(a -> hides_code(widenconst(a isa Core.TypeofVararg ? Base.unwrapva(a) : a), types), argtypes)
end
# A value that is a member of a trait and callable besides (a solution, `sol(t)`), given to a function of a package whose check has passed: at
# a place bounded by the trait the function was read at the trait, which states no call, so it calls none.
function called_by_none(st::State, @nospecialize(fm), @nospecialize(atype))
    fm isa Module && !is_julias(fm) && !within(fm, st.root) || return false
    asked!(st, :passed, TW._package_root(fm))
    passed(fm) || return false
    ms = matches(under_bound(st, atype)[3])
    ms isa Vector && !isempty(ms) || return false
    ps = (Base.unwrap_unionall(atype)::DataType).parameters
    for (i, p) in enumerate(ps)
        i == 1 && continue
        gs = given_code(st, p)
        isempty(gs) && continue
        (length(gs) == 1 && gs[1] === p) || return false
        for mm in ms
            T = place_type((mm::Core.MethodMatch).method, i)
            B = Base.unwrap_unionall(T)
            B isa TypeVar && (B = Base.unwrap_unionall(B.ub))
            (B isa DataType && (is_all(B) || TW._istrait_type(B)) && isempty(TW._signatures_of(B))) || return false
        end
    end
    return true
end
# the first of the functions, types and callable values a call gives its callee, or `nothing`
# (an exception of Julia's keeps a function to name it, `throw(MethodError(f, args))`: no code of Julia's calls it, and a call the
# module makes of what it reads there is left to dispatch)
names_only(@nospecialize(kft)) = kft isa DataType && kft.name === Type.body.name && (X = kft.parameters[1]; X isa DataType && X <: Exception && is_julias(X.name.module))
function first_given(st::State, @nospecialize(kft), argtypes::Vector{Any})
    names_only(kft) && return nothing
    kw = widenconst(argtypes[1]) === typeof(Core.kwcall)
    for i in 2:length(argtypes)
        a = argtypes[i]
        a isa Core.TypeofVararg && (a = Base.unwrapva(a))
        g = given_code(st, widenconst(a))
        kw && i == 3 && (g = filter(x -> x !== kft, g))      # (the function called with keywords)
        isempty(g) || return g[1]
    end
    if kft isa DataType && is_julias(kft.name.module)
        for q in kft.parameters
            g = given_code(st, q)
            isempty(g) || return g[1]
        end
    end
    return nothing
end

# A function given to a box of a `Callable{A, S}` (`Dynamic{Z}(f)`, `default_dynamic(Z, f)`), and one that enters a method
# there (`_callable_entry_check`): it is called at arguments of `A` alone and its result held to `S`. So it is read as one call
# at `A`, in that frame, and the result it has there must be an `S`. `(Z's signatures, the function, the call's result)`
const BOX_FNS = Any[TW._callable_box_check, TW._callable_entry_check]
function boxed_callable(st::State, @nospecialize(kft), argtypes::Vector{Any})
    if isfn(kft, BOX_FNS)
        length(argtypes) >= 3 || return nothing
        D, f = widenconst(argtypes[2]), argtypes[3]
    elseif kft isa DataType && kft.name === Type.body.name && nargs(argtypes) == 2
        D, f = kft, argtypes[2]
    else
        return nothing
    end
    (D isa DataType && D.name === Type.body.name && !(f isa Core.TypeofVararg)) || return nothing
    D = D.parameters[1]
    B = Base.unwrap_unionall(D)
    B isa DataType || return nothing
    box = B.name === DYNAMIC
    (box || isfn(kft, BOX_FNS)) || return nothing
    Z = box ? B.parameters[1] : D
    sigs = try TW._signatures_of(Z) catch; () end
    isempty(sigs) && return nothing
    all(s -> s[1] isa DataType && s[2] isa Type && !Base.has_free_typevars(s[1]) && !Base.has_free_typevars(s[2]), sigs) || return nothing
    return sigs, f, kft isa DataType && kft.name === Type.body.name ? D : Nothing
end
function box_call(interp::BoundsInterp, st::State, sv, sigs, @nospecialize(f), @nospecialize(rt), @nospecialize(atype), max_methods::Int)
    mark!(st, sv, :callable)
    row!(st, sv, :library, atype)
    st.marking = false
    # (a callable struct whose type does not declare `Callable` is no value of the box; asked at the types under the bounds, as in `fixed_vars`)
    F = widenconst(f)
    ask_below(st, holds_standin(st, F) ? first(generalize(st, F)) : F, Core.Callable) || fault!(st, sv, :nomethod, nothing, Msg("a value whose type is no member of `Callable` (`@implement Callable …` declares it) kept as one: ", widenconst(f)))
    # (one signature after the other, as Julia asks the matches of a call: the frame of a call in progress reads as a recursion to the next)
    call = CC.Future{CC.CallMeta}()
    asked = CC.Future{CC.CallMeta}[]
    ask(interp, sv) = while true
        if !isempty(asked)
            isready(asked[end]) || return false
            c = asked[end][]; (A, S) = sigs[length(asked)]
            st.sv = sv
            es = Any[]
            CC.add_edges!(es, c.info)
            isempty(es) || link!(st, sv, es)
            t = widenconst(c.rt)
            # (at `Callable{A, Nothing}` the function is called for its effect, and its result is dropped)
            S === Nothing || ask_below(st, t, S) || fault!(st, sv, :result, nothing, Msg("a function given at `Callable{", A, ", ", S, "}` returns ", t, " there: ", widenconst(f)))
        end
        if length(asked) == length(sigs)
            call[] = CC.CallMeta(rt, Any, CC.Effects(), CC.NoCallInfo())
            return true
        end
        push!(asked, CC.abstract_call(interp, CC.ArgInfo(nothing, Any[f, sigs[length(asked)+1][1].parameters...]), CC.StmtInfo(true, false), sv, max_methods)::CC.Future)
    end
    ask(interp, sv) || push!(sv.tasks, ask)
    return call
end

# **Code given to another package's function at a stated signature.** Where every method the call may run states the
# parameter that takes the code as a `Callable{A, S}`, and the package's own check read those methods, the code is called
# at `A` and nowhere else: it is read there, once, against `S`, in the call's own variables, whether the callee's result is
# declared, assumed or Julia's own. Code given at a parameter that states nothing may be run at any types: asked as at any
# call. `(the code as (A, S, value) each, the methods)`, `nothing` where one method states nothing of one of them.
function stated_code(st::State, @nospecialize(kft), @nospecialize(ft), @nospecialize(atype), argtypes::Vector{Any}, open::Bool)
    any(a -> a isa Core.TypeofVararg, argtypes) && return nothing
    kw = ft === typeof(Core.kwcall)
    N = kw ? nt_names(widenconst(argtypes[2])) : ()
    N === nothing && return nothing
    K = kw ? nt_types(widenconst(argtypes[2])) : Tuple{}
    (K isa DataType && length(K.parameters) == length(N)) || return nothing
    vals = kw ? argtypes[4:end] : argtypes[2:end]
    (any(a -> is_code(st, a), vals) || any(a -> is_code(st, a), K.parameters)) || return nothing
    any(g -> g !== kft, given_code(st, kft)) && return nothing
    ms = matches(open ? under_bound(st, atype)[3] : ask_lookup(st, atype, 8))
    (ms isa Vector && !isempty(ms)) || return nothing
    code, methods, boxed = Any[], Method[], Any[]
    for mm in ms
        m = (mm::Core.MethodMatch).method
        isdefined(m, :generator) && return nothing
        sig, given = m.sig, Any[vals...]
        if kw
            # (the places of the method's body: its keywords, the function, its arguments; `nothing`: a keyword not given)
            k = is_kwcall(m) ? keywords(m) : nothing
            k === nothing && return nothing
            all(x -> x in k.names, N) || return nothing
            sig = k.sig
            given = Any[Any[(j = findfirst(==(x), N); j === nothing ? nothing : K.parameters[j]) for x in k.names]; vals]
        end
        xs = stated_at(st, sig, given)
        xs === nothing && return nothing
        foreach(x -> any(y -> y[1] === x[1] && y[2] === x[2] && y[3] === x[3], code) || push!(code, x), xs)
        # (the call with the code in the box of its signature, at which the callee's declaration is asked)
        ts = Any[a === nothing ? nothing : widenconst(a) for a in given]
        foreach(x -> ts[x[4]] = Core.Dynamic{Core.Callable{x[1], x[2]}}, xs)
        nk = length(ts) - length(vals)
        push!(boxed, kw ? Tuple{ft, NamedTuple{N, Tuple{Any[ts[findfirst(==(x), k.names)] for x in N]...}}, kft, ts[nk+1:end]...} : Tuple{ft, ts...})
        push!(methods, m)
    end
    return isempty(code) ? nothing : (code, unique!(methods), unique!(boxed))
end
is_code(st::State, @nospecialize(a)) = (t = widenconst(a); t <: Function || !isempty(given_code(st, t)))
# such code, a value of several types taken type by type; a box holds its calls to its own signature
function each_given(code::Vector{Any})
    out = Any[]
    for (A, R, f) in code
        T = widenconst(f)
        T isa Union || is_box_type(T) || (push!(out, (A, R, f)); continue)
        foreach(u -> is_box_type(u) || push!(out, (A, R, u)), Base.uniontypes(T))
    end
    return out
end
# The code among a call's values at one method's places: each with the signature its place states, the method's variables
# those of the call, read from the places that take no code
function stated_at(st::State, @nospecialize(sig), given::Vector{Any})
    vs = TypeVar[]
    t = sig
    while t isa UnionAll; push!(vs, t.var); t = t.body; end
    ps = (t::DataType).parameters
    place(i) = (p = ps[min(i + 1, length(ps))]; p isa Core.TypeofVararg ? Base.unwrapva(p) : p)
    codes = Int[i for i in eachindex(given) if given[i] !== nothing && is_code(st, given[i])]
    isempty(codes) && return Any[]
    bare = Int[i for i in eachindex(given) if given[i] === nothing || i in codes]
    G = Tuple{Any[i in bare ? Any : widenconst(given[i]) for i in eachindex(given)]...}
    S = Tuple{Any[i in bare ? Any : place(i) for i in eachindex(given)]...}
    named = TypeVar[]
    for v in Iterators.reverse(vs)
        X = UnionAll(v, S)
        X isa UnionAll && X.var === v && (pushfirst!(named, v); S = X)
    end
    e = ccall(:jl_type_intersection_with_env, Any, (Any, Any), G, S)::Core.SimpleVector
    back = IdDict{Any,Any}()
    if e[1] === Union{}
        # (a method that takes a part of the types under the bound)
        g, vars = generalize(st, G)
        foreach(x -> back[x[2]] = x[1], vars)
        e = ccall(:jl_type_intersection_with_env, Any, (Any, Any), g, S)::Core.SimpleVector
        e[1] === Union{} && return nothing
    end
    sub = Pair{TypeVar,Any}[]
    for (v, x) in zip(named, e[2])
        x = x isa TypeVar ? get(back, x, x) : x
        x isa TypeVar || (x isa Type && Base.has_free_typevars(x)) || push!(sub, v => x)
    end
    out = Any[]
    for i in codes
        P = place(i)
        P isa TypeVar && (P = P.ub)
        n = length(out)
        for U in Base.uniontypes(Base.unwrap_unionall(P))
            sigs = try TW._signatures_of(U) catch; () end
            if isempty(sigs)
                ask_meet(st, widenconst(given[i]), open_vars(U)) === Union{} && continue
                n = length(out)
                break
            end
            for (A, R) in sigs
                A, R = try at_vars(A, sub), open_vars(at_vars(R, sub)) catch; return nothing end
                (A isa DataType && A.name === Tuple.name && !Base.has_free_typevars(A) && R isa Type) || return nothing
                push!(out, Any[A, R, given[i], i])
            end
        end
        # (a place that states nothing: code of Julia's own rests on Julia, as at any call)
        length(out) == n && !isempty(given_code(st, widenconst(given[i]))) && return nothing
    end
    return out
end
# a type with variables of its method put in
function at_vars(@nospecialize(T), sub::Vector{Pair{TypeVar,Any}})
    for (v, x) in sub
        T === v && return x
        T isa Type || continue
        U = UnionAll(v, T)
        U isa UnionAll && U.var === v && (T = U{x})
    end
    return T
end
# `call`, and then the code it was given, read at each stated signature. What is found there is the code's own fault, under
# an assumption too.
function given_calls(call::CC.Future, interp::BoundsInterp, st::State, sv, code::Vector{Any}, @nospecialize(atype), max_methods::Int)
    q = Any[call, code, atype, 0]
    for i in eachindex(code)
        CC.Future{Any}(false, interp, sv) do interp, sv
            st.sv = sv
            local code, atype = q[2], q[3]
            q[4] = length(frame_notes(st, sv).faults)
            A, R, f = code[i]
            prev = st.marking
            try box_call(interp, st, sv, ((A, R),), f, Any, atype, max_methods) finally st.marking = prev end
            return nothing
        end
        CC.Future{Any}(false, interp, sv) do interp, sv
            fs = frame_notes(st, sv).faults
            for j in q[4]+1:length(fs)
                x = fs[j]
                fs[j] = BoundsFault(:given, x.what, x.owner, x.file, x.line)
            end
            return nothing
        end
    end
    return CC.Future{CC.CallMeta}((interp, sv) -> (st.sv = sv; (q[1]::CC.Future)[]), false, interp, sv)
end
# Such a call at an open value: whom it asks is known, each method's owner, and that a method takes every type under the
# bound; its result is the one declared, else none (a fault, which an assumption takes away)
function stated_open_call(interp::BoundsInterp, st::State, sv, @nospecialize(kft), @nospecialize(fm), @nospecialize(atype),
                          argtypes::Vector{Any}, code::Vector{Any}, methods::Vector{Method}, boxed::Vector{Any}, max_methods::Int)
    mark!(st, sv, :stated)
    row!(st, sv, :stated, atype)
    gen, _, G = under_bound(st, atype)
    ambiguous(G) && fault!(st, sv, :dispatch, fm, Msg("an ambiguity for some type under the bound: ", atype))
    settles!(interp, st, sv, fm, atype)
    foreach(m -> owner_asks!(st, sv, fm, atype, m), methods)
    (Base.unwrap_unionall(atype)::DataType).parameters[1] === typeof(Core.kwcall) && keywords_fit!(st, sv, fm, atype, max_methods)
    d = Union{}
    foreach(b -> ask_declared!(st, kft, b), boxed)
    for b in boxed
        r = by_declaration(interp, st, sv, b, nothing)
        d = r === nothing || d === nothing ? nothing : Union{d, widenconst(r)}
    end
    if d === nothing
        fault!(st, sv, :undeclared, fm, Msg("another package's undeclared function at an open value: ", atype))
        d = Any
    else
        ask_owner!(st, sv, fm, atype)
    end
    return given_calls(done(d), interp, st, sv, code, atype, max_methods)
end

# An assumed call, `@assume f(args…)::T` (assume.jl): asked as the call it is; where the check settles it with a `T`, the
# assumption is not needed. Else its result is a `T`, asserted when it runs, and what the assumption says is not asked: whose
# code `f` is, what its result is, whether it has a method at every type. Not among it, and a fault as at any call: code the
# call is given that no check read, an argument that leaves the call to dispatch, a call that raises whatever its types.
# (what the code the call is given runs at stays asked, with the others: `:given` where the callee's signature states it)
const ASSUMED_KINDS = (:nomethod, :undeclared)
# a function no one checks, at some depth of a type
names_callable(@nospecialize(t), d::Int = 0) = d < 8 && (t isa Union ? names_callable(t.a, d + 1) || names_callable(t.b, d + 1) :
    t isa UnionAll ? names_callable(t.body, d + 1) : t isa DataType && (!isempty(TW._signatures_of(t)) || any(p -> names_callable(p, d + 1), t.parameters)))
function assumed_call(interp::BoundsInterp, st::State, sv, argtypes::Vector{Any}, max_methods::Int)
    mark!(st, sv, :assumed)
    st.marking = false
    X, site, args = argtypes[2], argtypes[3], argtypes[4:end]
    t = X isa Const ? X.val : (t = widenconst(X); t isa DataType && t.name === Type.body.name ? t.parameters[1] : nothing)
    ft = CC.argtypes_to_type(args)
    kft = (u = Base.unwrap_unionall(ft); u isa DataType && !isempty(u.parameters) ? u.parameters[1] : Any)
    kft === typeof(Core.kwcall) && length(u.parameters) >= 3 && (kft = u.parameters[3])
    text = site isa Const && site.val isa TW.AssumptionSite ? site.val.text : "@assume"
    if !(t isa Type) || Base.has_free_typevars(t) || args[1] isa Core.TypeofVararg
        fault!(st, sv, :notyet, TW, Msg("not yet: an assumption whose type or function is not known: ", text))
        return done(Any)
    end
    # (a function known by its signatures comes in the box, which holds each call to them: `assumed`)
    value = isempty(TW._signatures_of(Base.unwrap_unionall(t))) ? t : Core.Dynamic{t}
    if value === t && names_callable(t)
        fault!(st, sv, :assumed, TW, Msg("an assumption about functions inside its result, whose calls nothing holds to it: ", text))
        return done(t)
    end
    if (m = frame_method(sv); m !== nothing && isdefined(m, :generator))
        fault!(st, sv, :assumed, TW, Msg("an assumption in a generated function, whose code no list of assumptions reads: ", text))
        return done(value)
    end
    fm = fn_module(kft)
    if within(fm, st.root)
        fault!(st, sv, :assumed, fm, Msg("an assumption about the module's own function, which the check reads (declare its result): ", text))
        return done(t)
    end
    n = frame_notes(st, sv)
    q = Any[t, text, ft, kft, fm, value, (length(n.faults), length(n.residuals), length(n.obligations), length(n.record), length(n.consts), length(n.linked), length(n.reads))]
    from = length(st.pass) + 1
    call = CC.abstract_call(interp, CC.ArgInfo(nothing, args), CC.StmtInfo(true, false), sv, max_methods)::CC.Future
    return CC.Future{CC.CallMeta}(call, interp, sv) do call, interp, sv
        st.sv = sv
        local n = frame_notes(st, sv)
        local t, text, ft, kft, fm, value, at = q
        local u = Base.unwrap_unionall(ft)
        fs = n.faults[at[1]+1:end]
        lacks = filter(f -> f.kind === :lacks, n.residuals[at[2]+1:end])
        if isempty(fs) && isempty(lacks) && call.rt !== Union{} && ask_below(st, widenconst(call.rt), t)
            row!(st, sv, :assumed_settled, ft)
            return value === t ? call : CC.CallMeta(value, Any, CC.Effects(), call.info)
        end
        given = first_given(st, kft, args)
        given === nothing && other_package(st, fm) && stated_code(st, kft, u.parameters[1], ft, args, holds_standin(st, ft)) !== nothing && (given = kft)
        whole = holds_standin(st, ft)
        keep = filter(f -> f.kind === :given || given !== nothing ? !(f.kind in ASSUMED_KINDS) : !whole && f.kind === :dispatch, fs)
        # (every run raises; a callee that is a value of no known function; an argument of no known type)
        call.rt === Union{} && append!(keep, fs)
        if call.rt === Union{} || (whole && fm !== nothing && !callee_unknown(st, kft) && julia_rt(st, first(generalized(st, ft)), max_methods) === Union{})
            push!(keep, BoundsFault(:assumed, Msg("an assumption about a call that returns at no type: ", text), fm, place(sv)...))
        end
        (fm === nothing || callee_unknown(st, kft)) && append!(keep, isempty(fs) ? [BoundsFault(:openvalue, Msg("an assumption about a function that is not known: ", text), nothing, place(sv)...)] : fs)
        resize!(n.faults, at[1]); append!(n.faults, unique(keep))
        for a in args[2:end]
            whole && leaves_dispatch(st, a) && fault!(st, sv, :dispatch, fm, Msg("an assumed call left to dispatch at an argument of type ", widenconst(Base.unwrapva(a)), ": ", text))
        end
        if ask_meet(st, holds_standin(st, t) ? first(generalize(st, t)) : t, widenconst(call.rt)) === Union{} && call.rt !== Union{}
            fault!(st, sv, :result, fm, Msg("an assumption that holds at no type: the call returns ", widenconst(call.rt), ": ", text))
        end
        if given === nothing
            # (what the call was asked is no part of the verdict, which no later method of `f` ends)
            es = Any[]; CC.add_edges!(es, call.info); dropped!(st, es, from)
            foreach((v, k) -> length(v) > k && resize!(v, k), (n.residuals, n.obligations, n.record, n.consts, n.linked, n.reads), at[2:end])
        end
        why = !isempty(fs) ? fs[1].what : !isempty(lacks) ? lacks[1].what : Msg("its result is known as ", widenconst(call.rt))
        fault!(st, sv, :residual, fm, Msg("assumes ", text, ": ", why); residual = true)
        row!(st, sv, :assumed, ft)
        return CC.CallMeta(call.rt === Union{} ? Union{} : value, Any, CC.Effects(), given === nothing ? CC.NoCallInfo() : call.info)
    end
end
# an argument of no known type: neither a value's own type, an open one, nor one known by its trait
function leaves_dispatch(st::State, @nospecialize(a))
    a isa Core.TypeofVararg && return true
    t = widenconst(a)
    (a isa Const || holds(st, a) || known_by_set(st, a) || (t isa DataType && t.name === Type.body.name)) && return false
    return !all(isconcretetype, Base.uniontypes(t))
end

# a branch needs a `Bool` (traits §14.1): in the module's own code, a condition typed by anything wider is a fault
function branch_needs_bool!(me::CC.InferenceState, st::State)
    # (in Julia's code: where the condition may be the answer of code it was given)
    (own_frame(st, me) || (julia_frame(st, me) && !isempty(frame_given(st, me)))) || return nothing
    for (pc, x) in enumerate(me.src.code)
        x isa Core.GotoIfNot || continue
        c = x.cond
        T = c isa Core.SSAValue ? me.ssavaluetypes[c.id] : nothing
        (T === nothing || T isa CC.NotFound) && continue
        T = widenconst(T)
        (T === nothing || T === Union{} || T <: Bool) && continue
        n = frame_notes(st, me)
        m = frame_method(me)
        any(f -> f.kind === :branch && f.what == string(pc), n.faults) ||
            push!(n.faults, BoundsFault(:branch, Msg("a branch needs a Bool: its condition is ", T, " (statement ", pc, ")"), Core, m.file, Int(m.line)))
    end
    return nothing
end
const _MI = Core.MethodInstance

# The tripwire (the review of ne4, C1): after a frame of the engine's is inferred, every statement whose types hold a
# stand-in must have been typed by one of the engine's rules (marked by it). A statement typed elsewhere, by whatever path
# of Julia's inference, is a hit: recorded in `TRIP` and a "not yet" of the frame, never Julia's answer. Its types: the
# statement's result and every operand's (an SSA value's, a literal's); an argument slot's at the frame's entry for a
# statement no rule marked (a slot's type at the statement is the entry's view, which marks it `:nostandin`).
const TYPED_HEADS = (:call, :new, :splatnew, :foreigncall, :cfunction, :static_parameter, :isdefined, :invoke,
                     :invoke_modify, :new_opaque_closure, :copyast, :throw_undef_if_not)
const TRIP = Any[]          # (method, statement, head, its mark) per hit, in the process
const TRIP_FRAMES = Ref(0)  # the frames the tripwire read
const TRIP_STMTS = Ref(0)   # the statements whose types hold a stand-in among them
# The tripwire's own predicate (open issue 341; the review of ne5, F4), independent of the entry's `holds`: a walk of every
# object reached from a lattice element, a type or a constant (a type's parameters; any other object's fields, an array's,
# a `svec`'s elements; a lattice element's fields), each object read once, with no cut-off and no budget; simple and slow.
# It stops only at what holds no value the code computes with: a bits value, a symbol, a string, a module, a type's name,
# a method, the compiler's own frames and instances. Its memo (types read in full) is its own.
_trip_stop(@nospecialize(y)) = isbits(y) || y isa Symbol || y isa String || y isa Module || y isa Core.TypeName ||
    y isa Method || y isa Core.MethodTable || y isa Core.MethodInstance || y isa Core.CodeInstance ||
    y isa CC.InferenceState || y isa CC.InferenceResult
is_standin_type(st::State, @nospecialize(y)) = y isa DataType && (TW.is_standin(y) || haskey(st.bound, y))
function trip_holds(st::State, @nospecialize(x))::Bool
    x isa DataType && (m = get(st.tmemo, x, nothing)::Union{Nothing,Bool}; m !== nothing) && return m
    seen = IdSet{Any}()
    work = Any[x]
    found = false
    while !isempty(work)
        y = pop!(work)
        if y isa DataType
            is_standin_type(st, y) && (found = true; break)
            m = get(st.tmemo, y, nothing)
            m === true && (found = true; break)
            m === false && continue
            y in seen && continue
            push!(seen, y)
            append!(work, y.parameters)
            continue
        end
        _trip_stop(y) && continue
        y in seen && continue
        push!(seen, y)
        if y isa Core.SimpleVector || y isa GenericMemory || y isa Array
            for i in eachindex(y)
                isassigned(y, i) && push!(work, y[i])
            end
        else
            for i in 1:nfields(y)
                isdefined(y, i) && push!(work, getfield(y, i))
            end
        end
    end
    # (a type read in full: every type it reached below it holds none where none was found)
    if !found
        for y in seen
            y isa DataType && (st.tmemo[y] = false)
        end
    elseif x isa DataType
        st.tmemo[x] = true
    end
    return found
end
# every stand-in the same walk reaches, collected (no memo, no early end)
function trip_collect!(st::State, @nospecialize(x), out::IdSet{Any})
    seen = IdSet{Any}()
    work = Any[x]
    while !isempty(work)
        y = pop!(work)
        y in seen && continue
        if y isa DataType
            is_standin_type(st, y) && (push!(out, y); continue)
            push!(seen, y)
            append!(work, y.parameters)
            continue
        end
        _trip_stop(y) && continue
        push!(seen, y)
        if y isa Core.SimpleVector || y isa GenericMemory || y isa Array
            for i in eachindex(y)
                isassigned(y, i) && push!(work, y[i])
            end
        else
            for i in 1:nfields(y)
                isdefined(y, i) && push!(work, getfield(y, i))
            end
        end
    end
    return out
end
# an operand's types as the tripwire reads them: an SSA value's, a literal's, a slot's at the statement (`cur`)
function operand_type(me::CC.InferenceState, @nospecialize(a), cur::Vector{Any})
    a isa Core.SSAValue && return me.ssavaluetypes[a.id]
    a isa Core.SlotNumber && return a.id <= length(cur) ? cur[a.id] : nothing
    a isa Core.Argument && return a.n <= length(cur) ? cur[a.n] : nothing
    a isa QuoteNode && return Const(a.value)
    (a isa GlobalRef || a isa Expr) && return nothing      # (a global's value: a stand-in has no binding)
    return Const(a)
end
const TRIP_DONE = Dict{Int,Symbol}()  # (a frame the tripwire read: `finishinfer!` is reached twice per frame)
function tripwire!(me::CC.InferenceState, st::State)
    marks = get(st.marks, me, nothing)
    marks === TRIP_DONE && return nothing
    st.marks[me] = TRIP_DONE
    views = pop!(st.views, me, nothing)
    mi = CC.frame_instance(me)
    engine_frame(st, me) || return nothing
    TRIP_FRAMES[] += 1
    code = me.src.code
    nslots = length(me.src.slotnames)
    cur = Vector{Any}(undef, nslots)
    for (b, blk) in enumerate(me.cfg.blocks)
        vt = me.bb_vartables[b]
        vt === nothing && continue                 # (a block never reached)
        for i in 1:nslots
            cur[i] = vt[i].typ
        end
        for pc in blk.stmts
            x = code[pc]
            lhs = nothing
            x isa Expr && x.head === :(=) && (lhs = x.args[1]; x = x.args[2])
            T = me.ssavaluetypes[pc]
            if x isa Expr && x.head in TYPED_HEADS && !(T isa CC.NotFound)
                r = marks === nothing ? nothing : get(marks, pc, nothing)
                # `:nostandin`: the types the entry read, and the statement's result (a call at no stand-in returns none:
                # stand-ins exist only in the check); a statement no rule marked: its result and its operands' types
                any_ = trip_holds(st, T)::Bool
                # (a result at a statement the entry saw at no stand-in may hold the fresh stand-ins a settled own call reads
                # its abstract places at, open issue 325's rule, here or in a callee: those only)
                if any_ && r === :nostandin
                    got = IdSet{Any}()
                    trip_collect!(st, T, got)
                    all(y -> y in st.tabs.placed, got) && (any_ = false)
                end
                why = any_ ? T : nothing
                if !any_
                    if r === :nostandin && views !== nothing && haskey(views, pc)
                        for t in views[pc]
                            trip_holds(st, t)::Bool && (any_ = true; why = t; break)
                        end
                    else
                        for a in x.args
                            t = operand_type(me, a, cur)
                            t === nothing || !(trip_holds(st, t)::Bool) || (any_ = true; why = t; break)
                        end
                    end
                end
                any_ && (TRIP_STMTS[] += 1)
                hit = any_ && (r === nothing || r === :nostandin)
                if hit
                    push!(TRIP, (mi.def, pc, x.head, r, string(first(sprint(show, x), 200), " | holds: ", first(sprint(show, why), 300))))
                    n = frame_notes(st, me)
                    file, line = mi.def isa Method ? (mi.def.file, Int(mi.def.line)) : (:unknown, 0)
                    try
                        lin = Base.IRShow.buildLineInfoNode(me.src.debuginfo, nothing, pc)
                        isempty(lin) || ((file, line) = (lin[1].file, Int(lin[1].line)))
                    catch
                    end
                    push!(n.faults, BoundsFault(:notyet, Msg("not yet: a statement typed outside the engine's rules (the tripwire): ",
                                                             x.head, " at statement ", pc), Core, Symbol(file), line))
                end
            end
            lhs isa Core.SlotNumber && !(T isa CC.NotFound) && lhs.id <= nslots && (cur[lhs.id] = T)
        end
    end
    return nothing
end
"tripwire() -> (frames read, statements at a stand-in, hits): the tripwire's count in this process since `tripwire_reset!()`"
tripwire() = (TRIP_FRAMES[], TRIP_STMTS[], length(TRIP))
tripwire_reset!() = (empty!(TRIP); TRIP_FRAMES[] = 0; TRIP_STMTS[] = 0; nothing)
# The frames the verdict reads (open issue 341; the review of ne5, F3): the frames of every call the engine reads, by
# Julia's edges, and what a call's information names past them where the call is read (`FinalizerInfo`, which records
# no edge; the engine types `Core.finalizer` itself, `finalizer_call`, so that its call's edges are recorded). An
# operation's split over its candidates (`SplitCallInfo`, no edge) infers the members' methods, which the contract types
# the call by and the verdict does not read (each is checked as an entry of its own): kept apart, so that every frame the
# entry's pass inferred is accounted for (`reach_notes`).
function note_frame!(me::CC.InferenceState, st::State)
    key = frame_key(me)
    any(x -> x === key, st.pass) || push!(st.pass, key)
    n = frame_notes(st, me)
    extra = nothing
    if at_forwarding(st, CC.frame_instance(me))
        # (its call at the box is the operation's, split over its members)
        for info in me.stmt_info; CC.add_edges!(st.cands, info isa CC.SplitCallInfo ? info.info : info); end
        foreach(c -> push!(st.cands, c[2]), n.consts)
        empty!(n.consts)
        return nothing
    end
    for (pc, info) in enumerate(me.stmt_info)
        if info isa CC.FinalizerInfo
            extra === nothing && (extra = Any[])
            CC.add_edges!(extra, info.info)
        elseif info isa CC.SplitCallInfo
            CC.add_edges!(st.cands, info.info)
            for c in n.consts; c[1] == pc && push!(st.cands, c[2]); end
            filter!(c -> c[1] != pc, n.consts)
        end
    end
    extra === nothing || (st.tabs.reads[key] = extra; push!(n.reads, Core.svec(extra...)))
    return nothing
end
# An operation's method of the module at the box, which calls it at the box's value: what that runs is a member's method, held to
# the contract and an entry of its own, no part of the verdict of who calls at the box
function at_forwarding(st::State, @nospecialize(mi))
    mi isa Core.MethodInstance && mi.def isa Method || return false
    m = mi.def::Method
    within(m.module, st.root) || return false
    is_kept_forwarding(m) && return true
    is_default(m) || return false
    s, u = Base.unwrap_unionall(mi.specTypes), Base.unwrap_unionall(m.sig)
    length(s.parameters) == length(u.parameters) || return false
    for i in 2:length(s.parameters)
        has_open(u.parameters[i]) && is_box_type(s.parameters[i]) && return true
    end
    return false
end
# Julia's edges of an inference of a frame, complete once it is finished (`compute_edges!`): every inference of it, at
# constants and a limited one too. A frame of a cycle rests on every frame of it (a call inside a cycle has no code
# instance yet to name).
function note_edges!(me::CC.InferenceState, st::State, cycleid::Int)
    R = frame_notes(st, me).reads
    push!(R, Core.svec(me.edges...))
    if cycleid > 0
        for i in cycleid:length(me.callstack)
            me.callstack[i] === me || push!(R, frame_key(me.callstack[i]))
        end
    end
    return nothing
end
finish_frame!(me::CC.InferenceState, st::State) = (branch_needs_bool!(me, st); tripwire!(me, st); note_frame!(me, st))
function CC.finishinfer!(me::CC.InferenceState, interp::BoundsInterp, cycleid::Int, opt_cache::IdDict{_MI,Core.CodeInstance})
    TRACE[] && trace(:frame, CC.frame_instance(me).specTypes)
    finish_frame!(me, interp.st)
    # (Julia's own method goes on to the next one, with the cycle's results: the edges are noted there)
    return @invoke CC.finishinfer!(me::CC.InferenceState, interp::AbstractInterpreter, cycleid::Int, opt_cache::IdDict{_MI,Core.CodeInstance})
end
function CC.finishinfer!(me::CC.InferenceState, interp::BoundsInterp, cycleid::Int, opt_cache::IdDict{_MI,Core.CodeInstance},
                         cycle_results::IdDict{_MI,CC.InferenceResult})
    TRACE[] && trace(:frame, CC.frame_instance(me).specTypes)
    finish_frame!(me, interp.st)
    r = @invoke CC.finishinfer!(me::CC.InferenceState, interp::AbstractInterpreter, cycleid::Int,
                                opt_cache::IdDict{_MI,Core.CodeInstance}, cycle_results::IdDict{_MI,CC.InferenceResult})
    note_edges!(me, interp.st, cycleid)
    return r
end

# (The frame a lookup is made for, `st.sv`, is set by every transfer function of Julia's that reaches the method table:
# the generic function's call, `applicable`, `hasmethod`, `invoke`; `audit_mt.sh` in experiments' `ne2` lists them.)

# a test by methods at an open value is a fault (traits §14.1): `applicable` is typed by Julia before the table of
# builtins, by its own lookup at the stand-in, which finds no method there and folds the branch
function CC.abstract_applicable(interp::BoundsInterp, argtypes::Vector{Any}, sv::AbsIntState)
    st = interp.st
    st.sv = sv
    if any(a -> holds_standin_lat(st, a), argtypes)
        mark!(st, sv, :bymethods)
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
        mark!(st, sv, :bymethods)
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
        # the module's own function: the method named is read, as an arm of a call is
        ft = widenconst(arginfo.argtypes[2])
        T = length(arginfo.argtypes) >= 3 && arginfo.argtypes[3] isa Const ? arginfo.argtypes[3].val : nothing
        if T isa Type && T <: Tuple && !holds_standin(st, ft) && within(fn_module(ft), st.root)
            args = Any[arginfo.argtypes[2]; arginfo.argtypes[4:end]]
            atype = CC.argtypes_to_type(args)
            u = Base.unwrap_unionall(T)::DataType
            ms = matches(ask_lookup(st, Base.rewrap_unionall(Tuple{ft, u.parameters...}, T), 1))
            if !holds_standin(st, T) && ms isa Vector && length(ms) == 1 && Base.unwrap_unionall(atype) isa DataType
                mark!(st, sv, :own)
                row!(st, sv, :own, atype)
                prev = (st.invoked, st.reading, st.allow_inner)
                st.invoked = (ms[1]::Core.MethodMatch).method; st.reading = ft; st.allow_inner = false
                try
                    return @invoke CC.abstract_call_gf_by_type(interp::AbstractInterpreter, nothing, CC.ArgInfo(nothing, args), read_si(si), atype, sv, 1)
                finally
                    st.invoked, st.reading, st.allow_inner = prev
                end
            end
        end
        mark!(st, sv, :notyet)
        fault!(st, sv, :notyet, nothing, "not yet: invoke at an open value")
        return done(Any)
    end
    call = @invoke CC.abstract_invoke(interp::AbstractInterpreter, arginfo, own_frame(st, sv) ? read_si(si) : si, sv)
    engine_frame(st, sv) || return call
    return CC.Future{CC.CallMeta}(call, interp, sv) do call, interp, sv
        st.sv = sv
        info = call.info
        if info isa CC.InvokeCallInfo
            # another owner's method: the raise rule, as at a call (a method of the module's is read, its faults its frame's)
            m = info.match.method
            within(m.module, st.root) && return call
            known = known_args(st, Any[arginfo.argtypes[2]; arginfo.argtypes[4:end]])
            sig = info.match.spec_types             # (the arguments' type within the types given)
            split_raise_rule!(st, sv, m.module, sig, sig, 1, known, m)
            rt, exct, by = julia_known(st, sig, known, 1, m)
            # (what it runs is asked as at a call: the method the `invoke` names, and what Julia's code of it reaches)
            args = Any[arginfo.argtypes[4:end];]
            let mi = CC.specialize_method(m, sig, info.match.sparams)
                ci = is_julias(m.module) ? (try Base.invoke_in_typeinf_world(CC.typeinf_ext, NativeInterpreter(st.world), mi, CC.SOURCE_MODE_NOT_REQUIRED) catch; nothing end) : nothing
                asks!(st, sv, m.module, widenconst(arginfo.argtypes[2]), sig, Method[m], ci isa Core.CodeInstance ? Any[ci] : Any[], args, rt)
            end
            rt === Union{} && raise_rule!(st, sv, m.module, sig, sig, exct, by)
        elseif call.rt !== Union{}
            fault!(st, sv, :notyet, nothing, Msg("not yet: an invoke whose method is not known: ", CC.argtypes_to_type(arginfo.argtypes)))
        end
        return call
    end
end

# ------------------------------------------------------------------------- transfer function 2: the table of builtins

# (In Julia's code read, `read_call`, a refused builtin is no fault: that Julia's code may read a type's identity is its own
# affair, and the generalization's answer holds at every type under the bound. So with `return_type`, answered `Type`.)
# Default deny (the Fable review of the architecture, §5.3; the review of the new engine, A1). At a call whose argument
# types hold a stand-in, a builtin or an intrinsic is typed by this table only, never by Julia's transfer function at the
# stand-in's identity. Its rows:
# - uniform at every type: Julia's answer at the stand-ins is the answer at every type under the bound, in the
#   variables' terms: `tuple`, `typeof`, `svec`, `ifelse`, `throw`, `apply_type`; a field of a value of a known struct
#   (a type that holds a stand-in as a parameter, not one itself), `fieldtype` at such a struct's type. Where Julia's
#   answer at the stand-in is `Union{}` and the generalization's is not, the call raises at the stand-in and may return
#   under the bound: a fault, typed at the generalization;
# - a type test (`isa`, `===`, `<:`, `typeassert`): answered at the generalization (each stand-in a variable under its
#   bound), never folded at the stand-in; `===` between values whose types hold a stand-in is `Bool`; `typeassert`
#   narrows (`narrow_to!`); a test's branch narrows in `abstract_call_builtin` below;
# - a test by methods: a fault;
# - refused, everything else: a field, the layout or the size of a stand-in, `fieldtype` at it, reflection on a type
#   object that holds a stand-in, an intrinsic, any builtin not in the table. A fault, typed at the generalization.
# (A fault is noted in the module's own frames; a frame of the library's machinery read at a stand-in gets the
# generalization's answer, which holds at every type under the bound.)

const UNIFORM = Any[tuple, typeof, Core.svec, Core.ifelse, throw, Core.throw_methoderror, Core.donotdelete,
                    Core.compilerbarrier, Core.apply_type]
const STRUCT_FIELDS = Any[getfield, setfield!, isdefined, nfields, swapfield!, modifyfield!, replacefield!,
                          Core.setfieldonce!]
# a memory's elements, by its element type: the same at every type (its layout is behind them)
const MEMORY_FNS = Any[Core.memoryrefnew, Core.memoryrefget, Core.memoryrefset!, Core.memoryrefswap!, Core.memoryrefreplace!,
                       Core.memoryrefsetonce!, Core.memoryrefoffset, Core.memoryref_isassigned]
const BY_METHODS = Any[Core._hasmethod, applicable]

function CC.builtin_tfunction(interp::BoundsInterp, @nospecialize(f), argtypes::Vector{Any}, sv::Union{AbsIntState,Nothing})
    st = interp.st
    any(a -> holds_standin_lat(st, a), argtypes) && return builtin_table(interp, st, f, argtypes, sv)
    return @invoke CC.builtin_tfunction(interp::AbstractInterpreter, f, argtypes, sv)
end

# a lattice element with each stand-in a variable under its bound (the generalization)
gen_lat(st::State, @nospecialize(a)) =
    (a isa Core.TypeofVararg || !holds_standin_lat(st, a)) ? a : first(generalize(st, widenconst(a)))
gen_of(st::State, @nospecialize(a)) = a isa Core.TypeofVararg ? nothing : widenconst(gen_lat(st, a))
julias(interp, @nospecialize(f), argtypes::Vector{Any}, sv) =
    try @invoke CC.builtin_tfunction(interp::AbstractInterpreter, f, argtypes, sv) catch; Any end
at_generalization(interp, st::State, @nospecialize(f), argtypes::Vector{Any}, sv) =
    julias(interp, f, Any[gen_lat(st, a) for a in argtypes], sv)

# a value of a known struct: every member of its type a struct that holds a stand-in as a parameter, not one itself, and
# no type object (reflection on a variable is not uniform: at a type under the bound it may be a `Union`)
function known_struct(st::State, @nospecialize(a))
    a isa Core.TypeofVararg && return false
    t = widenconst(a)
    for c in Base.uniontypes(t)
        c = Base.unwrap_unionall(c)
        (c isa DataType && !isstandin(st, c) && c.name !== Type.body.name && !(c <: Type)) || return false
    end
    return true
end
# the type object of a known struct (`fieldtype(W{S}, 1)`): its type is `Type{X}` with `X` a struct that holds a stand-in
function known_type_object(st::State, @nospecialize(a))
    X = a isa Const ? a.val : (t = widenconst(a); t isa DataType && t.name === Type.body.name ? t.parameters[1] : nothing)
    return X isa DataType && !isstandin(st, X) && X.name !== Type.body.name && !(X <: Type) && isconcretetype(X)
end

function builtin_table(interp, st::State, @nospecialize(f), argtypes::Vector{Any}, sv)
    n = length(argtypes)
    st.table_hits += 1
    if f === isa && n == 2
        return test_answer(st, argtypes[1], argtypes[2])
    elseif f === (===) && n == 2
        return egal_answer(st, argtypes[1], argtypes[2])
    elseif f === (<:) && n == 2
        return subtype_answer(st, argtypes[1], argtypes[2])
    elseif f === typeassert && n == 2
        return assert_answer(st, sv, argtypes[1], argtypes[2])
    elseif any(x -> x === f, BY_METHODS)
        fault!(st, sv, :bymethods, Core, Msg("a test by methods, ", f, ", at an open value"))
        return Bool
    elseif any(x -> x === f, UNIFORM) || (f === Core.fieldtype && n >= 2 && known_type_object(st, argtypes[1])) ||
           (f === Core.memorynew && n >= 2 && known_type_object(st, argtypes[1])) ||
           (n >= 1 && (any(x -> x === f, STRUCT_FIELDS) || any(x -> x === f, MEMORY_FNS)) && known_struct(st, argtypes[1]))
        r = julias(interp, f, argtypes, sv)
        r === Union{} || return r
        g = at_generalization(interp, st, f, argtypes, sv)
        g === Union{} && return r
        julia_frame(st, sv) || fault!(st, sv, :builtin, Core, Msg(f, " raises at the stand-in and may return under the bound: ",
                                           Tuple{Any[widenconst(a) for a in argtypes if !(a isa Core.TypeofVararg)]...}))
        return g
    end
    # refused (default deny)
    obj = n >= 1 ? argtypes[1] : nothing
    why = f isa Core.IntrinsicFunction ? "an intrinsic reads the layout of a value whose type holds a stand-in" :
          (obj !== nothing && standin_value(st, obj) !== nothing) ? string("its fields, layout and size are the stand-in's own, not the same at every type under the bound") :
          (obj !== nothing && standin_typeobj(st, obj) !== nothing) ? "reflection on a type object that holds a stand-in (under the bound it may be any type, a Union among them)" :
          "a builtin outside the table of builtins at a stand-in (default deny)"
    julia_frame(st, sv) || fault!(st, sv, :builtin, Core, Msg(f, " at ", Tuple{Any[widenconst(a) for a in argtypes if !(a isa Core.TypeofVararg)]...}, ": ", why))
    return at_generalization(interp, st, f, argtypes, sv)
end

# In Julia's code read (`read_call`), code it was given may leave the types that name it: stored at a place whose type does
# not name it, it may run later, at types no check reads
const STORES = Any[setfield! => (1, 3), swapfield! => (1, 3), modifyfield! => (1, 4), replacefield! => (1, 4), Core.setfieldonce! => (1, 3),
                   Core.memoryrefset! => (1, 2), Core.memoryrefswap! => (1, 2), Core.memoryrefreplace! => (1, 3), Core.memoryrefsetonce! => (1, 2),
                   Core.memoryrefmodify! => (1, 3), Core.setglobal! => (0, 3), Core.swapglobal! => (0, 3), Core.setglobalonce! => (0, 3),
                   Core.replaceglobal! => (0, 4), Core.modifyglobal! => (0, 4), Core.svec => (0, 0), Core.finalizer => (0, 1)]
function escapes!(st::State, sv, @nospecialize(P), @nospecialize(v))
    v isa Core.TypeofVararg && (v = Base.unwrapva(v))
    for g in given_code(st, widenconst(v))
        names(P, g) && continue
        st.sv = sv
        fault!(st, sv, :notyet, Core, Msg("not yet: Julia's code keeps ", g, " at a place of type ", P, ", which does not name it, and may run it later"))
    end
    return nothing
end
function store_escapes!(st::State, sv, f::Core.Builtin, argtypes::Vector{Any})
    for (g, (o, v)) in STORES
        g === f || continue
        v == 0 && return foreach(a -> escapes!(st, sv, Core.SimpleVector, a), argtypes)
        length(argtypes) >= v || return any(a -> a isa Core.TypeofVararg, argtypes) ? foreach(a -> escapes!(st, sv, Any, a), argtypes) : nothing
        P = o == 0 ? Any : widenconst(argtypes[o])
        if o != 0 && length(argtypes) >= 2 && f in (setfield!, swapfield!, modifyfield!, replacefield!, Core.setfieldonce!)
            c = argtypes[2]
            P = P isa DataType && c isa Const ? (try fieldtype(P, c.val) catch; Any end) : Any
        end
        return escapes!(st, sv, P, argtypes[v])
    end
    return nothing
end

# `x === c`: false where no type under the bound holds the value `c` of a singleton type
function egal_answer(st::State, @nospecialize(a), @nospecialize(b))
    c = singleton_const(b) ? b : singleton_const(a) ? a : nothing
    # (a constant whose own type holds a stand-in, `Val{T}()`: no type under the bound has it as its value)
    (c === nothing || holds_standin(st, typeof((c::Const).val))) && return Bool
    g = gen_of(st, c === b ? a : b)
    g === nothing && return Bool
    return ask_meet(st, g, typeof((c::Const).val)) === Union{} ? Const(false) : Bool
end
singleton_const(@nospecialize(c)) = c isa Const && !(c.val isa Type) && Base.issingletontype(typeof(c.val))
# `isa(x, T)`: decided at the generalization only
function test_answer(st::State, @nospecialize(x), @nospecialize(T))
    T isa Const || return Bool
    T = T.val
    (T isa Type && !holds_standin(st, T)) || return Bool
    g = gen_of(st, x)
    g === nothing && return Bool
    ask_below(st, g, T) && return Const(true)
    ask_meet(st, g, T) === Union{} && return Const(false)
    return Bool
end
# `A <: B`: true where every type under the bound is below `B` (the generalization a subtype, a `UnionAll` reading ∀);
# else `Bool`
function subtype_answer(st::State, @nospecialize(a), @nospecialize(b))
    (a isa Const && b isa Const && a.val isa Type && b.val isa Type && !holds_standin(st, b.val)) || return Bool
    ask_below(st, first(generalize(st, a.val)), b.val) && return Const(true)
    return Bool
end
# `x::T`: the value narrowed to `T` at the generalization (a stand-in to a concrete type or a fresh stand-in under the
# type its bound meets `T` at); `Union{}` only where it raises at every type under the bound
function assert_answer(st::State, sv, @nospecialize(x), @nospecialize(Tl))
    (Tl isa Const && Tl.val isa Type) || return Any
    T = Tl.val
    xt = widenconst(x)
    if xt isa Union && any(u -> isstandin(st, u), Base.uniontypes(xt))
        return Union{Any[widenconst(assert_answer(st, sv, u, Tl)) for u in Base.uniontypes(xt)]...}
    end
    if holds_standin(st, T)
        # (it holds or raises, whatever type the stand-in is: after it the value is a `T`)
        ask_below(st, xt, T) && return x
        ask_meet(st, first(generalize(st, xt)), first(generalize(st, T))) === Union{} && return Union{}
        return asserted(st, xt, T)
    end
    if isstandin(st, xt)
        B = bound_of(st, xt)
        ask_below(st, B, T) && return x
        I = ask_meet(st, B, T)
        T isa DataType && (TW._istrait_type(T) || is_all(T)) && !isconcretetype(I) && I !== Union{} && return asserted(st, xt, T)
        vs = Any[narrow_to!(st, xt, J) for J in Base.uniontypes(I)]
        any(isnothing, vs) || return Union{vs...}
        fault!(st, sv, :notyet, Core, Msg("not yet: narrowing to ", I))
        return T
    end
    g = first(generalize(st, xt))
    ask_below(st, g, T) && return x
    I = ask_meet(st, g, T)
    (I === Union{} || isconcretetype(I)) && return I
    fault!(st, sv, :notyet, Core, Msg("not yet: an assertion of ", xt, " at ", T))
    return T
end

# (what an open value is after it is asserted a member of a trait: one value, some type under the trait; of an intersection, under
# which no stand-in stands, at the box, as an argument of that type is read)
function asserted(st::State, @nospecialize(S), @nospecialize(T))
    known = isstandin(st, S) ? st.bound[S] : is_box_type(S) ? S.parameters[1] : S isa DataType && TW._istrait_type(S) ? S : nothing
    (known !== nothing && T isa DataType && (is_all(T) || TW._istrait_type(T))) || return T
    # (a value known by another trait is a member of both; one whose signature no one stated is known to have the one asserted)
    members = X -> filter(Y -> !haskey(st.tabs.fresh, (Y, :unsigned)), Any[(is_all(X) ? (X.parameters[1]::DataType).parameters : (X,))...])
    B = known isa DataType && (is_all(known) || TW._istrait_type(known)) ? members(known) : Any[]
    T = isempty(B) || ask_below(st, T, known) ? T : Core.All{Tuple{B..., members(T)...}}
    return is_all(T) || !isstandin(st, S) ? Core.Dynamic{T} : something(narrow_to!(st, S, T), T)
end

# the types of a lattice element hold a stand-in (a `Conditional`'s by its branches' types)
lat_holds(st::State, @nospecialize(a)) = holds(st, a)

# A test's branch at a value whose type holds a stand-in: the `Conditional` is formed here, by the generalization, or not
# at all (Julia's `isa_condition` and `egal_condition` meet the stand-in's identity: `Union{}` at a type that holds it);
# `ifelse` joins its two values without meeting them with a branch's type
function CC.abstract_call_builtin(interp::BoundsInterp, f::Core.Builtin, arginfo::CC.ArgInfo, sv::AbsIntState)
    st = interp.st
    (; fargs, argtypes) = arginfo
    julia_frame(st, sv) && (store_escapes!(st, sv, f, argtypes[2:end]); answer_breaks!(st, sv, f, argtypes[2:end], fargs))
    f === isa && nargs(argtypes) == 3 && forwards_box(st, sv, argtypes[2]) && (st.table_hits += 1; return Const(false))
    r = member_test(st, sv, f, argtypes, fargs)
    r === nothing || (st.table_hits += 1; return r)
    if !any(a -> lat_holds(st, a), argtypes)
        rt = @invoke CC.abstract_call_builtin(interp::AbstractInterpreter, f, arginfo, sv)
        # (a test of a field's value narrows the field: `field_read`)
        (rt === Bool && (f === isa || f === (===)) && nargs(argtypes) == 3 && fargs isa Vector{Any}) || return rt
        c = f === isa ? isa_branch(st, sv, fargs[2], argtypes[2], argtypes[3], true) :
            something(egal_branch(st, sv, fargs[2], argtypes[2], argtypes[3], true), egal_branch(st, sv, fargs[3], argtypes[3], argtypes[2], true), Some(nothing))
        return c === nothing ? rt : c
    end
    if f === Core.ifelse && nargs(argtypes) == 4
        st.table_hits += 1
        return CC.tmerge(CC.typeinf_lattice(interp), argtypes[3], argtypes[4])
    end
    # (a test negated, as a loop's end is: the branches change places)
    if f === Core.Intrinsics.not_int && nargs(argtypes) == 2 && argtypes[2] isa CC.Conditional
        st.table_hits += 1
        c = argtypes[2]::CC.Conditional
        return CC.Conditional(c.slot, c.elsetype, c.thentype)
    end
    rt = CC.builtin_tfunction(interp, f, argtypes[2:end], sv)
    ((f === isa || f === (===)) && nargs(argtypes) == 3 && fargs isa Vector{Any} && !(rt isa Const)) || return rt
    c = f === isa ? isa_branch(st, sv, fargs[2], argtypes[2], argtypes[3]) :
        something(egal_branch(st, sv, fargs[2], argtypes[2], argtypes[3]), egal_branch(st, sv, fargs[3], argtypes[3], argtypes[2]), Some(nothing))
    return c === nothing ? rt : c
end
# a default body's first test, whether a member is a box, which `@trait` puts before the body (it ends where `_fwd` is read):
# the box forwards the operation, and what it runs is the member's
function forwards_box(st::State, sv, @nospecialize(x))
    m = frame_method(sv)
    t = widenconst(x)
    (m !== nothing && sv isa CC.InferenceState && within(m.module, st.root) && is_default(m) && (isstandin(st, t) || !isconcretetype(t))) || return false
    return sv.currpc < something(findfirst(TW._names_fwd, sv.src.code), 0)
end
# each member of the value's type apart: in the test's branch what of it `T` holds, in the other what `T` does not hold
function test_branch(st::State, sv, @nospecialize(farg), @nospecialize(x), @nospecialize(T), field_only::Bool = false)
    slot = field_only ? nothing : CC.ssa_def_slot(farg, sv)
    xt = widenconst(x)
    slot isa Core.SlotNumber || (slot = field_read(st, sv, farg, xt))
    slot === nothing && return nothing
    r = refined(st, Base.uniontypes(xt), T)
    r === nothing && return nothing
    then, other = r
    then === Union{} && return nothing
    return tested(slot, then, other === Union{} ? xt : other)
end
tested(slot, @nospecialize(then), @nospecialize(other)) =
    slot isa CC.MustAlias ? CC.form_mustalias_conditional(slot, then, other) : CC.Conditional(slot, then, other)
function isa_branch(st::State, sv, @nospecialize(farg), @nospecialize(x), @nospecialize(c), field_only::Bool = false)
    T = c isa Const ? c.val : (t = widenconst(c); t isa DataType && t.name === Type.body.name ? t.parameters[1] : nothing)
    T isa Type || return nothing
    holds_standin(st, T) && return TW._istrait_type(T) ? member_branch(st, sv, farg, x, T) : own_branch(st, sv, farg, x, T, field_only)
    r = c isa Const ? test_branch(st, sv, farg, x, T, field_only) : nothing
    # (at no open value Julia's own branch knows a type, not what a second trait says of a member of one)
    return r === nothing && TW._istrait_type(T) && (!field_only || TW._istrait_type(widenconst(x))) ? member_branch(st, sv, farg, x, T) : r
end
# A test against a variable's own type, `x isa T ? x : convert(T, x)`, which each store of Julia's makes: what passes is a `T`, though the
# value was known by another type (at the member that this type is); what fails is as before, less the values known to be of `T`
function own_branch(st::State, sv, @nospecialize(farg), @nospecialize(x), @nospecialize(T), field_only::Bool)
    (T isa DataType && isconcretetype(T)) || return nothing
    slot = field_only ? nothing : CC.ssa_def_slot(farg, sv)
    xt = widenconst(x)
    slot isa Core.SlotNumber || (slot = field_read(st, sv, farg, xt))
    slot === nothing && return nothing
    other = Union{}
    for u in Base.uniontypes(xt)
        u === T || (other = Union{other, u})
    end
    other === Union{} && return nothing
    return tested(slot, T, other)
end
# A test of an open value against a trait at a variable of the method, `cb isa Callback{U}`, or against a second trait: what passes is a member, as after
# the assertion
function member_branch(st::State, sv, @nospecialize(farg), @nospecialize(x), @nospecialize(T))
    slot, xt = CC.ssa_def_slot(farg, sv), widenconst(x)
    slot isa Core.SlotNumber || return nothing
    S = asserted(st, xt, T)
    return S === T ? nothing : tested(slot, S, xt)
end
egal_branch(st::State, sv, @nospecialize(farg), @nospecialize(x), @nospecialize(c), field_only::Bool = false) =
    singleton_const(c) && !holds_standin(st, typeof(c.val)) ? test_branch(st, sv, farg, x, typeof(c.val), field_only) : nothing

# **Two reads of a field that no code can write give one value:** a test of the first (`h.a === nothing`) says what the
# second is. So a test of a field read off a variable narrows that field of the variable, as a test of the variable
# narrows the variable: for a constant field (an immutable struct's, or one declared `const`), read by Base's own
# `getproperty` or by `getfield`, where the variable is not assigned between the read and the test. The variable's
# field, as Julia's `MustAlias` holds it (`ft`: the type read), or `nothing`.
function field_read(st::State, sv, @nospecialize(x), @nospecialize(ft))
    (sv isa CC.InferenceState && x isa Core.SSAValue) || return nothing
    code = sv.src.code
    s = code[x.id]
    while s isa Core.SSAValue
        x = s; s = code[x.id]
    end
    (Meta.isexpr(s, :call) && length(s.args) == 3) || return nothing
    known(@nospecialize a) = a isa Core.SSAValue ? (t = sv.ssavaluetypes[a.id]; t isa Const ? t.val : nothing) :
        a isa QuoteNode ? a.value : a isa GlobalRef ? (isdefinedglobal(a.mod, a.name) && isconst(a.mod, a.name) ? getglobal(a.mod, a.name) : nothing) : nothing
    f, o, name = known(s.args[1]), s.args[2], known(s.args[3])
    ((f === getproperty || f === getfield) && name isa Symbol) || return nothing
    while o isa Core.SSAValue; o = code[o.id]; end
    o isa Core.SlotNumber || return nothing
    B = sv.cfg.blocks[sv.currbb]
    first(B.stmts) <= x.id || return nothing
    # (its type at the read: of its last assignment in the block, or at the block's start)
    j = findlast(i -> Meta.isexpr(code[i], :(=)) && code[i].args[1] === o, first(B.stmts):sv.currpc-1)
    if j === nothing
        vt = sv.bb_vartables[sv.currbb]
        vt === nothing && return nothing
        v = vt[o.id].typ
    else
        j += first(B.stmts) - 1
        j > x.id && return nothing
        v = sv.ssavaluetypes[j]
    end
    v = CC.widenslotwrapper(v)
    T = widenconst(v)
    (T isa DataType && isconcretetype(T)) || return nothing
    i = CC.maybe_const_fldidx(v, name)
    (i === nothing || (f === getproperty && !reads_field(st, T))) && return nothing
    return CC.MustAlias(o, v, i, ft)
end
# (whether `x.f` is the field: no method of `getproperty` for the type but Base's own)
function reads_field(st::State, @nospecialize(T))
    ms = matches(under_bound(st, Tuple{typeof(getproperty), T, Symbol})[3])
    return ms isa Vector && length(ms) == 1 && (ms[1]::Core.MethodMatch).method === default_getproperty()
end

# A callee's answer about its arguments (`InterConditional`) is not carried to a caller whose argument types hold a
# stand-in: Julia meets it with the caller's type there, `Union{}` at a stand-in
function CC.from_interprocedural!(interp::BoundsInterp, @nospecialize(rt), sv::AbsIntState, arginfo::CC.ArgInfo,
                                  @nospecialize(maybecondinfo))
    # (a type but `Bool` is Julia's answer as it is: an `@invoke` with a type among its values is looked up by that type)
    rt isa Type && rt !== Bool && return rt
    st = interp.st
    if any(a -> lat_holds(st, a), arginfo.argtypes)
        # (but where one method takes every type under the bound: then each branch's type is the callee's own reading of the
        # argument, at the types it has here)
        (; fargs, argtypes) = arginfo
        if rt === Bool && maybecondinfo isa Tuple{Vector{Any},Vector{Any}} && fargs !== nothing && sv isa CC.InferenceState
            G = under_bound(st, CC.argtypes_to_type(argtypes))[3]
            if G isa Vector && length(G) == 1 && covers_bound(G)
                for i in eachindex(fargs)
                    slot = CC.ssa_def_slot(fargs[i], sv)
                    slot isa Core.SlotNumber || (slot = field_read(st, sv, fargs[i], widenconst(argtypes[i])))
                    t, e, a = widenconst(maybecondinfo[1][i]), widenconst(maybecondinfo[2][i]), widenconst(argtypes[i])
                    slot !== nothing && t !== e && t !== Union{} && e !== Union{} && ask_below(st, t, a) && ask_below(st, e, a) &&
                        return tested(slot, t, e)
                end
            end
        end
        return @invoke CC.from_interprocedural!(interp::AbstractInterpreter, rt, sv, arginfo, nothing)
    end
    r = @invoke CC.from_interprocedural!(interp::AbstractInterpreter, rt, sv, arginfo, maybecondinfo)
    (; fargs, argtypes) = arginfo
    if r === Bool && fargs !== nothing && (rt isa CC.InterConditional || maybecondinfo !== nothing)
        for i in eachindex(fargs)
            if maybecondinfo isa Tuple{Vector{Any},Vector{Any}}
                t, e = widenconst(maybecondinfo[1][i]), widenconst(maybecondinfo[2][i])
            elseif rt isa CC.InterConditional && rt.slot == i
                t, e = widenconst(rt.thentype), widenconst(rt.elsetype)
            else
                continue
            end
            a = field_read(st, sv, fargs[i], widenconst(argtypes[i]))
            a === nothing && continue
            t !== e && t !== Union{} && e !== Union{} && ask_below(st, t, a.fldtyp) && ask_below(st, e, a.fldtyp) && return tested(a, t, e)
        end
    end
    return r
end

# an assignment to a global of the module: Julia meets the value's type with the binding's (`Union{}` at a stand-in)
function CC.global_assignment_rt_exct(interp::BoundsInterp, sv::AbsIntState, saw_latestworld::Bool, g::GlobalRef,
                                      @nospecialize(newty))
    st = interp.st
    holds_standin_lat(st, newty) || return @invoke CC.global_assignment_rt_exct(interp::AbstractInterpreter, sv, saw_latestworld, g, newty)
    r = @invoke CC.global_assignment_rt_exct(interp::AbstractInterpreter, sv, saw_latestworld, g, newty)
    rg = @invoke CC.global_assignment_rt_exct(interp::AbstractInterpreter, sv, saw_latestworld, g, gen_lat(st, newty))
    if r.first === Union{} && rg.first !== Union{}
        fault!(st, sv, :builtin, Core, Msg("an assignment to ", g, " raises at the stand-in and may return under the bound: ", widenconst(newty)))
        return rg
    end
    return r
end
# Every other expression whose types hold a stand-in (the review of ne4, the entry's default deny): a `:new` of a known
# struct (a type that holds a stand-in as a parameter, not one itself) is Julia's answer, the struct's layout its own, a
# fault where it raises at the stand-in; a static parameter is the stand-in's environment, the same at every type under
# the bound; a definedness test, a bounds-check flag, a preserved root, an exception's value read: uniform; anything else
# at a stand-in not yet
const UNIFORM_HEADS = (:isdefined, :boundscheck, :gc_preserve_begin, :gc_preserve_end, :aliasscope, :popaliasscope,
                       :leave, :pop_exception, :the_exception, :throw_undef_if_not, :method, :thunk, :copyast, :meta,
                       :inbounds, :loopinfo, :code_coverage_effect, :latestworld)
function CC.abstract_eval_statement_expr(interp::BoundsInterp, e::Expr, sstate::CC.StatementState, sv::AbsIntState)
    h = e.head
    st = interp.st
    if h === :call
        # (the first call this statement's evaluation makes is its outermost: the entry claims it)
        st.claim = sv; st.claim_pc = sv isa CC.InferenceState ? sv.currpc : 0
        try
            return @invoke CC.abstract_eval_statement_expr(interp::AbstractInterpreter, e, sstate, sv)
        finally
            st.claim = nothing
        end
    end
    (h === :foreigncall || h === :cfunction) && return @invoke CC.abstract_eval_statement_expr(interp::AbstractInterpreter, e, sstate, sv)
    if h === :static_parameter
        r = @invoke CC.abstract_eval_statement_expr(interp::AbstractInterpreter, e, sstate, sv)
        # (the stand-in's environment, the same at every type under the bound)
        isready(r) && holds(st, r[].rt) && mark_stmt!(st, sv, :sparam)
        return r
    end
    ts = Any[]
    for a in e.args
        a isa Expr && continue
        push!(ts, try CC.abstract_eval_value(interp, a, sstate, sv) catch; Any end)
    end
    if h === :new && julia_frame(st, sv)
        X = CC.instanceof_tfunc(ts[1], true)[1]
        for i in 2:length(ts)
            escapes!(st, sv, (try fieldtype(X, i - 1) catch; Any end), ts[i])
        end
    end
    if !any(t -> holds(st, t), ts)
        mark_none!(st, sv, ts; stmt = true)
        return @invoke CC.abstract_eval_statement_expr(interp::AbstractInterpreter, e, sstate, sv)
    end
    st.sv = sv
    if h === :new || h === :splatnew
        mark_stmt!(st, sv, :new)
        T = ts[1]
        X = T isa Const ? T.val : (w = widenconst(T); w isa DataType && w.name === Type.body.name ? w.parameters[1] : nothing)
        ok = X isa DataType && !isstandin(st, X) && isconcretetype(X) && !(X <: Type)
        ok || julia_frame(st, sv) || fault!(st, sv, :builtin, Core, Msg("a ", h, " of ", X === nothing ? widenconst(T) : X,
                                                 ": a type that holds a stand-in and is no known struct (default deny)"))
        r = @invoke CC.abstract_eval_statement_expr(interp::AbstractInterpreter, e, sstate, sv)
        if ok && isready(r) && r[].rt === Union{}
            fault!(st, sv, :builtin, Core, Msg("a ", h, " of ", X, " raises at the stand-in and may return under the bound"))
            return CC.Future(CC.RTEffects(X, Any, CC.Effects()))
        end
        return r
    elseif h in UNIFORM_HEADS
        mark_stmt!(st, sv, :uniform)
        return @invoke CC.abstract_eval_statement_expr(interp::AbstractInterpreter, e, sstate, sv)
    end
    mark_stmt!(st, sv, :notyet)
    fault!(st, sv, :notyet, Core, Msg("not yet: a ", h, " expression whose types hold a stand-in"))
    return CC.Future(CC.RTEffects(Any, Any, CC.Effects()))
end
# a foreign call or a C function whose declared types hold a stand-in: its layout (refused)
function standin_in_declared(st::State, mi, ts, @nospecialize(rt), isret::Bool)
    holds_standin(st, try CC.sp_type_rewrap(rt, mi, isret) catch; Any end) && return true
    ts isa Core.SimpleVector || return false
    return any(t -> holds_standin(st, try CC.sp_type_rewrap(t, mi, false) catch; Any end), ts)
end
function CC.abstract_eval_foreigncall(interp::BoundsInterp, e::Expr, sstate::CC.StatementState, sv::AbsIntState)
    st = interp.st
    mark_stmt!(st, sv, :foreigncall)
    if own_frame(st, sv) && length(e.args) >= 3 && standin_in_declared(st, CC.frame_instance(sv), e.args[3], e.args[2], true)
        fault!(st, sv, :builtin, Core, Msg("a foreign call whose declared types hold a stand-in: its layout is the stand-in's own"))
    end
    if code_frame(st, sv)
        for a in e.args[6:end]
            t = try CC.abstract_eval_value(interp, a, sstate, sv) catch; Any end
            t = widenconst(t)
            t isa DataType && (t <: Function || t.name === Type.body.name) || continue
            (carries_code(st, t) || !isempty(given_code(st, t))) || continue
            st.sv = sv
            fault!(st, sv, :notyet, Core, Msg("not yet: a foreign call given code, ", t, ", which it may run where no check asks for it"))
        end
    end
    return @invoke CC.abstract_eval_foreigncall(interp::AbstractInterpreter, e, sstate, sv)
end
function CC.abstract_eval_cfunction(interp::BoundsInterp, e::Expr, sstate::CC.StatementState, sv::AbsIntState)
    st = interp.st
    mark_stmt!(st, sv, :foreigncall)
    if own_frame(st, sv) && length(e.args) >= 4 && standin_in_declared(st, CC.frame_instance(sv), e.args[4], e.args[3], true)
        fault!(st, sv, :builtin, Core, Msg("a C function whose declared types hold a stand-in: its layout is the stand-in's own"))
    end
    return @invoke CC.abstract_eval_cfunction(interp::AbstractInterpreter, e, sstate, sv)
end
# every arm of a split in the module's own code is read: Julia stops reading a call's methods once its result is `Any`
CC.bail_out_call(interp::BoundsInterp, state::CC.InferenceLoopState, sv::CC.InferenceState) =
    engine_frame(interp.st, sv) ? false : @invoke(CC.bail_out_call(interp::AbstractInterpreter, state, sv))
CC.bail_out_apply(interp::BoundsInterp, state::CC.InferenceLoopState, sv::CC.InferenceState) =
    engine_frame(interp.st, sv) ? false : @invoke(CC.bail_out_apply(interp::AbstractInterpreter, state, sv))

# The module's own function is read at the constants its caller knows wherever it knows one, not only where Julia estimates
# a gain in the result's type: its calls of other owners are typed at them.
CC.force_const_prop(interp::BoundsInterp, @nospecialize(f), method::Method) =
    within(method.module, interp.st.root) || @invoke CC.force_const_prop(interp::AbstractInterpreter, f, method)
# Julia's code read at an open value too: it is read for what it returns there, and a constant (a place in a tuple, a length)
# may say which of its branches runs.
function CC.maybe_get_const_prop_profitable(interp::BoundsInterp, result::CC.MethodCallResult, @nospecialize(f), arginfo::CC.ArgInfo,
                                            si::CC.StmtInfo, match::Core.MethodMatch, sv::AbsIntState)
    st = interp.st
    if result.edge !== nothing && is_julias(match.method.module) && holds_standin(st, match.spec_types) &&
       any(informs, arginfo.argtypes) && !(result.rt isa CC.LimitedAccuracy) && result.rt !== Union{}
        return CC.specialize_method(match)
    end
    return @invoke CC.maybe_get_const_prop_profitable(interp::AbstractInterpreter, result::CC.MethodCallResult, f, arginfo::CC.ArgInfo,
                                                      si::CC.StmtInfo, match::Core.MethodMatch, sv::AbsIntState)
end
# Not where Julia is still inferring the callee at its types, a recursive call (`edge`): below the attempt that frame's result
# would be `Any`, for "not known yet". (The caller's notes name the inference used, or those Julia gave up.)
function CC.const_prop_call(interp::BoundsInterp, mi::Core.MethodInstance, result::CC.MethodCallResult, arginfo::CC.ArgInfo,
                            sv::AbsIntState, concrete_eval_result::Union{Nothing,CC.ConstCallResult})
    st = interp.st; n = length(st.pass)
    result.edge === nothing && within((mi.def::Method).module, st.root) && return nothing
    r = @invoke CC.const_prop_call(interp::AbstractInterpreter, mi::Core.MethodInstance, result::CC.MethodCallResult, arginfo::CC.ArgInfo,
                                   sv::AbsIntState, concrete_eval_result::Union{Nothing,CC.ConstCallResult})
    pc = sv isa CC.InferenceState ? sv.currpc : 0
    for x in (r !== nothing && r.const_result isa CC.ConstPropResult ? Any[r.const_result.result] : st.pass[n+1:end])
        x isa CC.InferenceResult && push!(frame_notes(st, sv).consts, (pc, x))
    end
    return r
end

# ------------------------------------------------------------------------- transfer function 3: no evaluation at a stand-in

function CC.concrete_eval_eligible(interp::BoundsInterp, @nospecialize(f), result::CC.MethodCallResult,
                                   arginfo::CC.ArgInfo, sv::AbsIntState)
    any(a -> holds_standin_lat(interp.st, a), arginfo.argtypes) && return :none
    # (a call whose frame made a call of no known effects, an obligation: its effects are asserted, `@assume_effects`, not
    # proven. In a session, where the build's replacements of Base are in force, Julia never evaluates such a call for this
    # interpreter; where an image is written it would, and a check would answer otherwise there)
    CC.is_nonoverlayed(result.effects) || return :none
    return @invoke CC.concrete_eval_eligible(interp::AbstractInterpreter, f, result, arginfo, sv)
end

# ------------------------------------------------------------------------- transfer function 4: a refinement at a stand-in

# Julia keeps a branch's refinement only where the tested type is below the slot's type (`conditional_change`); a
# concrete stand-in has nothing below it. During a bounds check, a refinement of a stand-in to a type under its bound is
# kept. (Julia's transfer function for the interpreter, `conditional_change(interp, 𝕃ᵢ, …)`: its default is the lattice's
# rule, unchanged; this method adds the stand-in's case for the check's interpreter only.)
function narrow_ok(st::State, @nospecialize(oldtyp), @nospecialize(newtyp))
    (oldtyp isa Type && newtyp isa Type) || return false
    isstandin(st, oldtyp) && return all(n -> ask_below(st, is_box_type(n) ? n.parameters[1] : n, bound_of(st, oldtyp)), Base.uniontypes(newtyp))
    # (a value read at its box, narrowed to a member or to the box of a trait below)
    us = Base.uniontypes(oldtyp)
    any(is_box_type, us) && return all(n -> n in us || any(u -> is_box_type(u) && ask_below(st, is_box_type(n) ? n.parameters[1] : n, u.parameters[1]), us),
                                       Base.uniontypes(newtyp))
    TW._istrait_type(oldtyp) && return ask_below(st, newtyp, oldtyp)
    # a type that holds a stand-in, narrowed to a type within its generalization (`v isa Vector{Int}` at `Vector{S}`)
    return holds_standin(st, oldtyp) && !holds_standin(st, newtyp) && ask_below(st, newtyp, first(generalize(st, oldtyp)))
end
function CC.conditional_change(interp::BoundsInterp, 𝕃ᵢ::CC.AbstractLattice, currstate::CC.VarTable,
                               condt::CC.Conditional, then_or_else::Bool)
    c = @invoke CC.conditional_change(interp::AbstractInterpreter, 𝕃ᵢ, currstate, condt, then_or_else)
    c === nothing || return c
    vtype = currstate[condt.slot]
    oldtyp = vtype.typ
    newtyp = then_or_else ? condt.thentype : condt.elsetype
    # (a value that passed the test against a variable's own type is of it, whatever type it was known by: `own_branch`)
    is_own(st, @nospecialize(T)) = T isa DataType && isconcretetype(T) && holds_standin(st, T)
    (then_or_else && is_own(interp.st, newtyp)) || narrow_ok(interp.st, CC.ignorelimited(oldtyp), CC.ignorelimited(newtyp)) || return nothing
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
function place_seeds(tabs::WorldTables, @nospecialize(sig))
    ps = (sig::DataType).parameters
    for i in 2:length(ps)
        p = ps[i]
        v = get(tabs.places, p, nothing)
        v === nothing && (v = tabs.places[p] = !isempty(TW._open_places(Tuple{Nothing,p})))
        v && return TW._place_seeds(sig, 2)
    end
    return Tuple{Any,Any}[], TW.StandInVar[]
end

# What the frames an entry reaches noted: the entry's frame, then each frame of the check's owner its code's edges reach
# (a frame inferred for an earlier entry is read from Julia's cache under the owner, with what it noted then)
# (Julia's edge to an inference at constants names the instance, and the caller's notes the inference: where the callee is
# Julia's code read, what its frame at the types alone noted is not the call's)
function named_const(@nospecialize(e), consts)
    e isa Core.CodeInstance && is_julias((CC.get_ci_mi(e).def::Method).module) || return false
    return any(c -> isdefined(c[2], :ci_as_edge) && c[2].ci_as_edge === e, consts)
end
function push_edges!(work::Vector{Any}, edges, nt = nothing)
    for e in edges
        nt === nothing || !named_const(e, nt.consts) || continue
        e isa Core.CodeInstance ? push!(work, CC.get_ci_mi(e)) : e isa Core.MethodInstance || e isa CC.InferenceResult ? push!(work, e) : nothing
    end
end
# (of an inference at constants: the code instance that names its edges)
owned_ci(r::CC.InferenceResult, owner) = isdefined(r, :ci_as_edge) ? r.ci_as_edge : nothing
function owned_ci(mi::Core.MethodInstance, owner)
    ci = isdefined(mi, :cache) ? mi.cache : nothing
    while ci !== nothing
        ci.owner === owner && return ci
        ci = isdefined(ci, :next) ? ci.next : nothing
    end
    return nothing
end
const UNREACHED = Ref(0)   # the frames the pass inferred with faults that neither walk reaches (read by the verdict), in the process
# (`frames`: the frames the verdict rests on: the entry's, and those its pass inferred but for an operation's candidates)
function reach_notes(st::State, mi, fr, owner, read::Vector{Method} = Method[], frames::Vector{Any} = Any[])
    out = FrameNotes()
    seen = IdSet{Any}()
    work = Any[mi]
    fr isa CC.InferenceState && push_edges!(work, fr.edges, get(st.notes, mi, nothing))
    function walk!()
        while !isempty(work)
            x = pop!(work)
            x in seen && continue
            push!(seen, x)
            nt = get(st.notes, x, nothing)
            if nt !== nothing
                append!(out.faults, nt.faults); append!(out.residuals, nt.residuals)
                append!(out.obligations, nt.obligations); append!(out.record, nt.record)
                foreach(c -> push!(work, c[2]), nt.consts)
                push_edges!(work, nt.linked)
            end
            ci = x === mi ? nothing : owned_ci(x, owner)
            if (x === mi || ci !== nothing || any(y -> y === x, st.pass)) && x isa Core.MethodInstance && x.def isa Method &&
               within(x.def.module, st.root)
                any(y -> y === x.def, read) || push!(read, x.def)
            end
            ci === nothing || at_forwarding(st, x) || push_edges!(work, ci.edges, nt)
            r = get(st.tabs.reads, x, nothing)
            r === nothing || push_edges!(work, r)
        end
    end
    walk!()
    # every frame the entry's pass inferred is accounted for (default deny for frames): reached by the verdict's walk, or
    # by an operation's split's candidates and their edges; a frame neither reaches that noted a fault is read too, and
    # counted (`UNREACHED`)
    cseen = IdSet{Any}()
    cwork = Any[]
    push_edges!(cwork, st.cands)
    while !isempty(cwork)
        x = pop!(cwork)
        (x in seen || x in cseen) && continue
        push!(cseen, x)
        x isa CC.InferenceResult && push!(cwork, x.linfo)       # (a candidate at constants: the same one at its types)
        ci = owned_ci(x, owner)
        ci === nothing || push_edges!(cwork, ci.edges)
        nt = get(st.notes, x, nothing)
        nt === nothing || (foreach(c -> push!(cwork, c[2]), nt.consts); push_edges!(cwork, nt.linked))
    end
    for x in st.pass
        (x in seen || x in cseen) && continue
        nt = get(st.notes, x, nothing)
        (nt === nothing || isempty(nt.faults)) && continue
        UNREACHED[] += 1
        TRACE[] && trace(:unreached, (x, owned_ci(x, owner) === nothing ? "no code instance under the owner" : "cached",
                                      [f.kind for f in nt.faults]))
        push!(work, x)
    end
    walk!()
    push!(frames, mi)
    for x in st.pass
        (x in seen || !(x in cseen)) && push!(frames, x)
    end
    return out
end

"""
    check_bounds(M::Module; ms, root) -> BoundsReport

The bounds check of the module's entries (traits §14.3's entries, at their check signatures, traits §14.1). A verdict
per entry: `:pass`, `:refused`, or `:notyet` (refused: only constructs the engine does not handle yet). A method behind
a function barrier is read at the box in its caller's pass. Verdicts are kept per world. `keep`: where every entry
passes (`refusals`: whatever they are), what each verdict rests on is added to it (`Kept`). `builds`: whether each
call of an entry that passes is asked what a build asks of it (`settle_builds!`); a judge of results alone does not ask.
"""
function check_bounds(M::Module; ms::Vector{Method} = bounds_entries(M), root::Module = TW._package_root(M),
                      keep = nothing, refusals::Bool = false, at::Union{Nothing,TW.CheckSignature} = nothing, builds::Bool = true)
    t0 = time()
    PROGRESS[] = get(ENV, "FTA2_PROGRESS", "") == "1"; TRACE[] = get(ENV, "FTA2_TRACE", "") == "1"
    # (the build's replacements of Base defined before the world is taken: the review of ne4, D2)
    base = TW._build_base()
    world = Base.get_world_counter()
    C = cache_of(world)
    st = State(root, world, C.bound, IdDict{Any,Bool}(), C.gmemo, notes_of(world, root), C, nothing)
    owner = owner_of(world, root)
    st.mod = M; st.ms = IdSet{Any}(ms)
    out = BoundsVerdict[]
    checked = IdSet{Method}()
    A = Asking(world, base)
    try in_check(root, world) do
        for m in ms
            m in checked && continue
            push!(checked, m)
            for cs in (at === nothing ? check_signatures_of(m) : (at,))
                sig = cs.sig
                if sig === nothing
                    push!(out, BoundsVerdict(m, nothing, :notyet,
                        [BoundsFault(:notyet, Msg("not yet: a check signature (", join(cs.unhandled, "; "), ")"), m.module, m.file, Int(m.line))],
                        BoundsFault[], Obligation[], CallRow[], nothing, Method[], Any[]))
                    continue
                end
                hit = get(C.verdicts, (m, sig), nothing)
                if hit !== nothing
                    push!(out, hit); continue
                end
                seeds, pvars = place_seeds(C, sig)
                register!(st, cs.vars); register!(st, pvars); register_all!(st, sig)
                interp = pass_interp(st, base, Any[Mx => X for (X, Mx) in seeds])
                native = interp.native
                env = ccall(:jl_type_intersection_with_env, Any, (Any, Any), sig, m.sig)::Core.SimpleVector
                mi = CC.specialize_method(m, sig, env[2]::Core.SimpleVector)
                PROGRESS[] && (println(stderr, "[bounds] ", m.name, " at ", m.file, ":", m.line, " (", round(time() - t0; digits = 1), " s)"); flush(stderr))
                # (the entry's own frame: its notes start empty, as the frame is inferred again)
                haskey(st.notes, mi) && delete!(st.notes, mi)
                empty!(st.pass); empty!(st.cands); empty!(st.loose); st.sv = nothing
                st.interp = interp; empty!(st.clean); empty!(st.whole)
                # (an operation's method is read at the operation's types for its member where it states none of its own: the
                # membership says which)
                any(p -> p === Any, (Base.unwrap_unionall(m.sig)::DataType).parameters) && TW._serves_operation(m) &&
                    asked!(st, :signature, m)
                fr = nothing
                rt = try
                    fr = CC.typeinf_frame(interp, mi, false)
                    fr === nothing ? Any : widenconst(CC.ignorelimited(fr.result.result))
                catch e
                    TRACE[] && trace(:raised, (m, sprint(showerror, e, catch_backtrace())))
                    push!(get!(FrameNotes, st.notes, mi).faults,
                          BoundsFault(:notyet, Msg("not yet: the pass raised ", first(sprint(showerror, e), 200)), m.module, m.file, Int(m.line)))
                    Any
                end
                # what the frames the entry reaches noted, through the code's edges
                read = Method[]
                rests = Any[]
                n = reach_notes(st, mi, fr, owner, read, rests)
                # rule 10: the result within the declaration, at every entry (a result `Union{}`, every run raising, is within
                # it: its faults are the frames', a raise by the raise rule, open issue 340)
                # (which declared signature holds the entry is a question too, asked where none does). An operation's default body:
                # within the contract's result at its member too, `Self` the member itself
                st.sv = nothing
                drts = try
                    ps = Any[Base.unwrap_unionall(sig).parameters...]
                    ask_declared!(st, ps[1], sig)
                    Any[CC.declared_function_result(ps[1], sig), is_default(m) ? CC.declared_operation_result(interp, ps, sig) : nothing]
                catch e
                    push!(n.faults, BoundsFault(:notyet, Msg("not yet: the pass raised ", first(sprint(showerror, e), 200), " at the entry's declared result"),
                                                m.module, m.file, Int(m.line)))
                    Any[]
                end
                if isdefined(m, :generator) && !(Base.isdispatchtuple(sig) && !holds_standin(st, sig))
                    push!(n.faults, BoundsFault(:generated, Msg("a generated function at an open value, or at any number of them: its generator reads the type, ", m.name), m.module, m.file, Int(m.line)))
                end
                held!(st, n, m, sig, rt)
                for drt in drts
                    (drt === nothing || ask_below(st, rt, drt)) && continue
                    push!(n.faults, BoundsFault(:result, Msg("returns ", rt, ", outside the declared ", drt), m.module, m.file, Int(m.line)))
                end
                try
                    in_parts!(st, n, m, sig, rt, native, owner, read, rests)
                catch e
                    push!(n.faults, BoundsFault(:notyet, Msg("not yet: the pass raised ", first(sprint(showerror, e), 200), " at a part the method has of a declared signature"), m.module, m.file, Int(m.line)))
                end
                v = BoundsVerdict(m, sig, verdict_of(n.faults), unique(n.faults), unique(n.residuals), n.obligations, n.record, rt, read,
                                  append!(rests, st.loose))
                builds && (v = settle_builds!(A, st, v))
                builds || v.verdict !== :pass || (push!(out, v); continue)
                C.verdicts[(m, sig)] = v
                push!(out, v)
            end
        end
        keep isa Kept && (refusals || all(v -> v.verdict === :pass, out)) && foreach(v -> keep_entry!(keep, st, v), out)
    end finally end_asking!(A) end
    return BoundsReport(M, out, time() - t0, Any[])
end
# what holds while a package is checked, in one world
function in_check(@nospecialize(f), root::Module, world::UInt)
    active = CC.closed_active()
    outer = !haskey(DECIDING, root)
    outer && (DECIDING[root] = haskey(PASSED, root))
    mq = ccall(:jl_set_membership_query_world, UInt, (UInt,), world)
    try
        return f()
    finally
        outer && delete!(DECIDING, root)
        CC.closed_active!(active)
        ccall(:jl_set_membership_query_world, UInt, (UInt,), mq)
    end
end
# the interpreter of a pass. One owner per world: the module's own frames are kept across entries, as Julia keeps its code; what each frame noted
# is kept with it (the world's notes), and an entry's verdict is read from the frames it reaches.
function pass_interp(st::State, base, assumed::Vector{Any})
    cc = CC.ClosedCheck(base; package = true, hook = nothing, assumed, unopt = false, modular = true, root = st.root)
    CC.closed_active!(cc)
    foreach(a -> CC.note_used_type!(a.first, a.second), assumed)
    native = NativeInterpreter(st.world; inf_params = CC.InferenceParams(; force_enable_inference = true), closed = cc)
    # (Julia's lookups, kept per world as an inference session keeps them: one cached method table for every entry of the world, whose mode, the
    # package check's with the build's replacements of Base, is the same)
    return BoundsInterp(native, st, BoundsMT(get!(() -> CC.method_table(native), MTS, st.world), st), owner_of(st.world, st.root))
end
# **A method of a trait's operation at a type that is a member is held to the trait's contract where it is defined** (traits §5.10, §14.4; finding
# 711), whoever declared the membership, one type's or a family's (`Vector{T}`, `Ring{T}`): the callers rest on the contract alone. The entry's
# result lies within the contract's at the entry's own types (a further argument the contract leaves open, an iteration's state, is known here);
# and with the method in place the function keeps what else the contract asks of it: one method serves each call it states, its equations and
# what stands beside it hold (`TW.function_problems`). At a type of another package's (or Julia's) family a caller
# also knows the result of the method that serves the family, where the contract says less (the state of an iteration): it holds for this one too.
# **A method is held to a declared signature it meets in a part of its own too** (rule 10, traits §6.8): `isempty(::Union{Vec{Int}, Own})`
# serves the declared `isempty(::AbstractArray)::Bool` at a `Vec{Int}`. It is read at the part, whose result lies within the declared one there.
# A part that holds only types nobody has is none (`TW._nobodys`), until a membership makes one: a question of the verdict's. And to what its
# function means (`TW._owed_entry`): a conversion into `T` gives a `T`; a sum or a product of three values is within that of two at a time.
# And to another package's method at a trait, where it takes a member (`TW._trait_entries`).
function in_parts!(st::State, n::FrameNotes, m::Method, @nospecialize(sig), @nospecialize(rt), native, owner, read::Vector{Method}, rests::Vector{Any})
    is_kwcall(m) && return nothing
    outside!(@nospecialize(r), @nospecialize(d), at...) = ask_below(st, r, d) || push!(n.faults, BoundsFault(:result, Msg("returns ", r, at..., d), m.module, m.file, Int(m.line)))
    F = (Base.unwrap_unionall(m.sig)::DataType).parameters[1]
    for e in TW._entries_at(F)
        e = e::Core.SimpleVector
        s = typeintersect(m.sig, e[1])
        (s === Union{} || m.sig <: e[1]) && continue
        asked!(st, :nobodys, s)
        TW._nobodys(s) && continue
        asked!(st, :invoke, s)                              # (a part another method serves is that one's)
        TW._served_by_another(m, s, st.world) && continue
        for p in (TW.check_signature(m; sig = s).sig === nothing ? TW._split_bounds(s) : Any[s])
            cs = TW.check_signature(m; sig = p)
            if cs.sig === nothing
                push!(n.faults, BoundsFault(:notyet, Msg("not yet: the method at the part it has of the declared `", TW._callform(e[1]), "`, ", p), m.module, m.file, Int(m.line)))
                continue
            end
            r = result_at(st, m, cs.sig, cs.vars, native, owner, read, rests)
            d = CC.declared_result_at(e[1], e[2], cs.sig)
            outside!(r, d, " at ", cs.sig, ", a part of the declared `", TW._callform(e[1]), "`: outside its result ")
        end
    end
    for e in TW._trait_entries(m, m.sig)
        s = typeintersect(m.sig, (e::Core.SimpleVector)[1])
        s === Union{} && continue
        asked!(st, :nobodys, s)
        TW._nobodys(s) && continue
        cs = m.sig <: e[1] ? nothing : TW.check_signature(m; sig = s)
        at = cs === nothing ? sig : cs.sig
        at === nothing && continue
        r = cs === nothing ? rt : result_at(st, m, at, cs.vars, native, owner, read, rests)
        e = TW._owed_at(e, at, st.world)
        outside!(r, CC.declared_result_at(e[1], e[2], at), " at a type of the trait of ", e[4], ", whose own method (", basename(string(e[5])), ":", e[6], ") its callers read: outside ")
    end
    TW._owes(F) || return nothing
    e = TW._owed_entry(m.sig)
    e === nothing && return nothing
    if e[2] !== Any
        outside!(rt, CC.declared_result_at(e[1], e[2], sig), ", and a conversion into a type gives one of its values: outside ")
        return nothing
    end
    s = TW._at_three(sig)
    s === nothing && return nothing
    r = s === sig ? rt : result_at(st, m, s, TW.StandInVar[], native, owner, read, rests)
    d = result_at(st, which(TW._chain, Tuple{Any,Any,Any,Any,Vararg{Any}}), TW._chain_sig(s), TW.StandInVar[], native, owner, read, rests)
    d === Union{} || outside!(r, d, ", and a caller reads the call as that of two values at a time: outside ")
    return nothing
end
# (the method's result at another signature, by the entry's check; what it reads is the verdict's)
function result_at(st::State, m::Method, @nospecialize(sig), vars, native, owner, read::Vector{Method}, rests::Vector{Any})
    register!(st, vars); register_all!(st, sig)
    loose = copy(st.loose)
    env = ccall(:jl_type_intersection_with_env, Any, (Any, Any), sig, m.sig)::Core.SimpleVector
    mi = CC.specialize_method(m, sig, env[2]::Core.SimpleVector)
    haskey(st.notes, mi) && delete!(st.notes, mi)
    empty!(st.pass); empty!(st.cands); st.sv = nothing
    mtv = MTS[st.world]
    fr = CC.typeinf_frame(BoundsInterp(native, st, BoundsMT(mtv, st), owner), mi, false)
    reach_notes(st, mi, fr, owner, read, rests)
    st.sv = nothing
    prepend!(st.loose, loose)
    return fr === nothing ? Any : widenconst(CC.ignorelimited(fr.result.result))
end
in_identity(xs::Vector{Any}, @nospecialize(x)) = (for y in xs; y === x && return true; end; false)
function held!(st::State, n::FrameNotes, m::Method, @nospecialize(sig), @nospecialize(rt))
    ps = (Base.unwrap_unionall(sig)::DataType).parameters
    kft = ps[1]
    seen = Any[]
    for a in ps[2:end], p in Base.uniontypes(a)
        p isa DataType && p.name === Type.body.name && (p = p.parameters[1])
        (p isa DataType && isconcretetype(p) && !isstandin(st, p) && !in_identity(seen, p)) || continue
        push!(seen, p)
        qs = Any[]
        for x in ps; push!(qs, x === a ? (a isa DataType && a.name === Type.body.name ? a : p) : x); end
        s = Tuple{qs...}
        familys = missing                   # (asked once: a listing of the function's methods, of `+` 0.05 s)
        for (X, d) in memberships(st, p)
            es = Any[]
            CC.operation_entries!(es, kft, X, 0)
            why = Any[]
            for e in es
                r = CC.operation_entry_result(e::Core.SimpleVector, s)
                r === nothing || ask_within(st, rt, r) || push!(why, Msg("returns ", rt, ", outside the contract's ", r))
            end
            append!(why, function_problems(X, p, kft))
            isempty(why) && !isempty(es) && familys === missing && (familys = familys_result(st, m, s, p))
            r = familys
            if isempty(why) && !isempty(es) && r !== nothing && !ask_below(st, rt, r)
                push!(why, Msg("returns ", rt, ", outside ", r, ", what the family's own method returns and its callers know"))
            end
            for w in why
                push!(n.faults, BoundsFault(:result, Msg(p, " is a member of ", X, " (`", d.sig, "`, ", d.module, "), and with this method it does not keep the contract: ", w), m.module, m.file, Int(m.line)))
            end
            isempty(why) || break           # (a supertrait's says the same)
        end
    end
    return nothing
end
# (whether a set holds a type of the family's, `Measurement{T}` a `FloatLike`: asked at every type of its bound, which a kept verdict can name)
ask_within(st::State, @nospecialize(a), @nospecialize(b)) =
    (holds_standin(st, a) && !holds_standin(st, b) && has_open(b) && ask_below(st, first(generalize(st, a)), b)) || ask_below(st, a, b)
# the result of the method that serves a family of another package's where this one is not, as the family's callers know it: at the family,
# each type of this method's package any (`Ring{My}`: `Ring{T}`), so that no method of this package's is read. (`nothing`: the type is the package's own)
function familys_result(st::State, m::Method, @nospecialize(sig), @nospecialize(p))
    P = TW._package_root(m.module)
    (Base.isdispatchtuple(sig) && !within(p.name.module, P)) || return nothing
    f = nothing
    for mm in Base._methods_by_ftype(Tuple{sig.parameters[1], Vararg{Any}}, nothing, -1, st.world)::Vector
        x = (mm::Core.MethodMatch).method
        x !== m && !within(x.module, P) && sig <: x.sig && (f === nothing || Base.morespecific(x.sig, f.sig)) && (f = x)
    end
    f === nothing && return nothing
    vs = IdDict{Any,TypeVar}()
    gen = freed(sig, P, vs)
    for v in values(vs); gen = UnionAll(v, gen); end
    r = try Base.invoke_in_typeinf_world(CC.typeinf_type, NativeInterpreter(st.world), CC.specialize_method(mkmatch(typeintersect(gen, f.sig), f, true))) catch; nothing end
    return r === Union{} ? nothing : r
end
function freed(@nospecialize(t), P::Module, vs::IdDict{Any,TypeVar})
    t isa DataType || return t
    within(t.name.module, P) && return get!(() -> TypeVar(:T), vs, t)
    return isempty(t.parameters) ? t : t.name.wrapper{Any[freed(q, P, vs) for q in t.parameters]...}
end
# (`TW.function_problems`; its inference is Julia's, outside this check's)
function function_problems(@nospecialize(X), @nospecialize(p), @nospecialize(ft))
    active = CC.closed_active()
    CC.closed_active!(nothing)
    try return TW.function_problems(X, p, ft)::Vector{String} finally CC.closed_active!(active) end
end
const MTS = Dict{UInt,Any}()
"The verdict cache emptied, and the world's tables and the check's code with it (a fresh owner)."
reset!() = (empty!(CACHE); empty!(OWNER); empty!(NOTES); empty!(MTS); empty!(JULIAS); nothing)
# an entry that meets a construct the engine does not handle yet is not decided: its other faults may follow from it
verdict_of(fs) = isempty(fs) ? :pass : any(f -> f.kind === :notyet, fs) ? :notyet : :refused

# A package whose check passed, and its residuals' number, keyed by the package checked (its root module, as the check's
# `root`; the review of the new engine, RO1): another package's function is looked up by its own root
const RESIDUALS = IdDict{Module,Int}()
const PASSED = IdDict{Module,Bool}()
# The calls in its code whose types its check read from Julia's code, which declares nothing there, each with whether that code calls what the bound does not state
const OPEN_CALLS = IdDict{Module,Vector{Any}}()
function open_calls(vs, root::Module)
    out = Dict{Tuple{Method,Int},Bool}()
    for v in vs, c in v.record
        within(c.method.module, root) || continue
        k = (c.method, c.pc)
        c.kind === :lacks ? (out[k] = true) : c.kind === :residual && (Base.unwrap_unionall(c.sig)::DataType).parameters[1] !== typeof(convert) && get!(out, k, false)
    end
    return Any[(m, pc, l) for ((m, pc), l) in out]
end
# Rule 14's residuals of a check, for the second net of the packages after (rule 19, `composing.jl`): the entry, Julia's undeclared function
# and the call, each stand-in a variable of the entry; and a call of Julia's at an abstract type that is no set, to which any package can add
# a method that leaves it to dispatch
function net_residuals(r::BoundsReport)
    out = Any[]
    seen, by = IdDict{Any,Method}(), IdDict{Any,Vector{Any}}()      # (a call read many times; the function's residuals)
    for v in r.verdicts, c in v.record
        (c.kind in (:residual, :obligation) && !is_kwcall(v.method)) || continue
        F = (Base.unwrap_unionall(c.sig)::DataType).parameters[1]
        c.kind === :residual || (!Base.isdispatchtuple(c.sig) && !TW._names_set(c.sig) &&
            F isa DataType && is_julias(F.name.module)) || continue
        get(seen, c.sig, nothing) === v.method && continue
        seen[c.sig] = v.method
        pat = F isa DataType && isdefined(F, :instance) && F <: Function ? TW._generalize(c.sig) : nothing
        pat === nothing && continue
        had = get!(Vector{Any}, by, F)
        TW._has_residual(had, (v.method, F.instance, pat)) && continue
        x = (v.method, F.instance, pat, nothing)        # (its text is the pattern's, printed where a finding names it)
        push!(had, x); push!(out, x)
    end
    return out
end
# the faults of the entry `m` at the signature `cs`, which another package's types give it (the second net, rule 19): read as an entry where
# they leave a variable open, asked as a build asks it where they do not. (At a box a build asks at the members there are: where it says no, which it
# does of an operation with no member yet, the entry is read at the box)
function faults_at(m::Method, cs::TW.CheckSignature)
    if !CC.has_standin(cs.sig)
        fs = known_faults(m, cs.sig)
        (isempty(fs) || !names_box(cs.sig)) && return fs
    end
    return BoundsFault[f for v in check_bounds(m.module; ms = Method[m], at = cs).verdicts for f in v.faults]
end
const READ = IdDict{Module,IdSet{Method}}()     # the methods a package's check read: an obligation on another is not discharged
read_by_check(m::Method) = m in get(READ, TW._package_root(m.module), IdSet{Method}())
discharged(m::Method) = passed(m.module) && read_by_check(m)
passed(m::Module) = checked(TW._package_root(m)) === true
checked(P::Module) = (decide!(P); get(PASSED, P, nothing))           # (`nothing`: never)
residuals_of(m::Module) = (P = TW._package_root(m); decide!(P); get(RESIDUALS, P, 0))

# --- the verdict kept in the package's image (open issue 327) -----------------------------------------------------------

# A package's verdict is kept in its image as a binding of its root module (`__tw_bounds_check__`), and with each entry
# what its verdict rests on: questions, each with its answer. The rule: **a kept verdict holds in a world where each of
# these is answered as it was.** A check is a function of the entries' code, which the image holds, and of what it reads:
# - what its frames read, which is what Julia keeps as their edges (`note_edges!`), and the globals their sources name,
#   which Julia finds by reading the source (`scan_new_method!`): so what is kept is complete where Julia's own
#   invalidation is, whatever form a read has;
# - what the engine asks of its own, noted where it is asked (`Ask`): Julia knows of none of it.
# An edge at a stand-in is the lookup at its generalization, as the engine reads such a call. Julia's code that a verdict
# rests on is kept itself where an image holds it, since Julia ends it where it ends; code inferred in this process is
# replaced by what it rests on in turn. What cannot be named so makes the entry `sure = false`: it never holds.
# It is asked where a check asks for the package's pass (`decide!`), never at a load. An entry whose verdict does not hold is checked again
# there, as the edit path checks the entries a later method reaches; until then nothing of the package is passed. A package
# with no kept verdict (never checked, or checked with a control of the measurements on) is "not yet"; one its check refused
# stays refused.
struct KeptAsk
    kind::Symbol                # as an `Ask`'s
    a::Any
    b::Any
    answer::Any
end
struct KeptEntry
    method::Method
    read::Vector{Method}
    residuals::Int
    open::Vector{Any}           # its calls read from Julia's code (`open_calls`)
    rests::Vector{Int}          # into the package's `asks`
    sure::Bool                  # false: it rests on what no question names; never held
    fault::Any                  # its first fault, where the check that found it so refused it: a refusal holds as a pass does; else `nothing`
    worlds::Vector{UInt}        # the worlds of this process whose tables hold the frames it rests on (none: an image's verdict)
end
mutable struct Kept
    refused::Vector{Any}        # its checked modules whose check refused them, by name: a package passed where each did (finding 414)
    entries::Vector{KeptEntry}
    asks::Vector{KeptAsk}
    loose::Vector{Bool}         # of each question, whether something other than a frame's own typing asked it (`read_again!`)
    index::Any                  # while it is written: a question => its place, and what a code instance made here rests
                                # on; not kept
    framed::Bool                # and whether a frame's typing asks
end
Kept() = Kept(Any[], KeptEntry[], KeptAsk[], Bool[], IdDict{Any,Any}(), false)

const KEPT_LIMIT = 60           # the engine's limit of a lookup under the bound (its answers at a lower one follow from this)
# the methods a lookup found, in no order, and whether they are ambiguous; `nothing`: more than its limit, whatever they are
function lookup_answer(@nospecialize(ms))
    ms isa Vector || return nothing
    a = Any[ambiguous(ms)]
    for mm in ms
        mm isa Core.MethodMatch && push!(a, mm.method, mm.fully_covers)
    end
    return a
end
# the method an `invoke` at these types runs
function invoke_answer(@nospecialize(sig), world::UInt)
    mm = CC._findsup(sig, nothing, world)[1]
    return mm === nothing ? nothing : mm.method
end
# all that inference reads of a global, through its imports (Julia's own test of whether a changed binding ends code,
# `invalidate_code_for_globalref!`), and whether it is public (a function's owner-only status, which ends code too)
function global_answer(b::Core.Binding, world::UInt)
    _, (ib, ip) = CC.walk_binding_partition(b, Base.lookup_binding_partition(world, b), world)
    return (CC.abstract_eval_partition_load(nothing, ib, ip), Base.ispublic(b.globalref.mod, b.globalref.name))
end
function answer_of(kind::Symbol, @nospecialize(a), @nospecialize(b), world::UInt)
    kind === :lookup && return lookup_answer(lookup(a, KEPT_LIMIT, world; couldmode = b::Bool))
    kind === :member && return member_answer(lookup(a, KEPT_LIMIT, world))
    kind === :invoke && return invoke_answer(a, world)
    kind === :code && return (@atomic :acquire (a::Core.CodeInstance).max_world) == typemax(UInt)
    kind === :global && return global_answer(a::Core.Binding, world)
    kind === :subtype && return a <: b
    kind === :meet && return typeintersect(a, b)
    kind === :signature && return check_signature_of(a::Method).sig
    kind === :nobodys && return TW._nobodys(a)
    kind === :passed && return passed(a::Module)
    kind === :checked && return checked(a::Module)
    kind === :discharged && return discharged(a::Method)
    kind === :residuals && return residuals_of(a::Module) > 0
    error("no question of a kept verdict: ", kind)
end
function same_answer(@nospecialize(a), @nospecialize(b))
    a isa Type && b isa Type && return a == b
    (a isa Vector{Any} && b isa Vector{Any}) || return a === b
    (length(a) == length(b) && a[1] === b[1]) || return false
    for i in 2:2:length(a)
        any(j -> a[i] === b[j] && a[i+1] === b[j+1], 2:2:length(b)) || return false
    end
    return true
end
function check_signature_of(m::Method)
    cs = TW._served_check_signature(m, TW.check_signature(m))
    (cs.sig isa DataType && is_default(m)) || return cs
    # an operation's default body runs at a member, never at the box: read at a stand-in under the trait, and an argument
    # it states no type of at the operation's
    ps = Any[cs.sig.parameters...]
    F, ms = ps[1], (Base.unwrap_unionall(m.sig)::DataType).parameters
    r = findfirst(is_box_type, ps)
    es = Any[]
    given = Int[]                       # (the places the operation itself types by a box)
    r === nothing || CC.operation_entries!(es, F, ps[r].parameters[1], 0)
    for e in es
        S = Base.unwrap_unionall((e::Core.SimpleVector)[2])
        S isa DataType && length(S.parameters) == length(ps) || continue
        # (the operation's types in the trait's parameters, `u::Vector{T}` of `X{T}`: at the member's)
        X, Y = S.parameters[r], ps[r].parameters[1]
        named = X isa DataType && Y isa DataType && X.name === Y.name && length(X.parameters) == length(Y.parameters) ?
            Pair{TypeVar,Any}[v => y for (v, y) in zip(X.parameters, Y.parameters) if v isa TypeVar] : Pair{TypeVar,Any}[]
        for i in 2:length(ps)
            i != r && ms[i] === Any && S.parameters[i] isa Type || continue
            t = at_vars(S.parameters[i], named)
            t isa Type && !Base.has_free_typevars(t) && (ps[i] = t; is_box_type(t) && push!(given, i))
        end
    end
    for i in 2:length(ps)
        is_box_type(ps[i]) && !(i in given) || continue
        k = length(cs.vars) + 1
        T = TW.opaque_under(ps[i].parameters[1], k)
        T === nothing && continue
        push!(cs.vars, TW.StandInVar(k, "", :member, ps[i].parameters[1], T))
        ps[i] = T
    end
    return TW.CheckSignature(m, Tuple{ps...}, cs.vars, cs.unhandled)
end
# an operation's default body (the method `@trait` makes of it)
is_default(m::Method) = TW._is_trait_method(m) && !is_kept_forwarding(m) && !startswith(string(m.name), "#")

# --- the entries, a keyword method among them ---------------------------------------------------------------------------

# A method with keywords is two in Julia's method table: the method at its positional arguments, its keywords at their
# defaults, and a method of `Core.kwcall` that takes the keywords as a named tuple. The second is an entry where the first
# is, read at its keywords' declared types: at every keyword given, and at every one but one given, where its default is
# computed (a default may read the keywords before it).
struct Keywords
    names::Vector{Symbol}
    sig::Any                    # `Tuple{F, the keywords' declared types…, the positional arguments'…}` in the method's variables
    slurps::Bool                # `k...`: any other name
end
const KEYWORDS = IdDict{Method,Union{Nothing,Keywords}}()
is_kwcall(m::Method) = (u = Base.unwrap_unionall(m.sig); u isa DataType && length(u.parameters) >= 3 && u.parameters[1] === typeof(Core.kwcall))
# the method at the positional arguments that a `Core.kwcall` method's keywords belong to
function positional_method(km::Method)
    ps = (Base.unwrap_unionall(km.sig)::DataType).parameters
    S = Base.rewrap_unionall(Tuple{ps[3:end]...}, km.sig)
    ms = matches(lookup(S, 60, Base.get_world_counter()))
    ms isa Vector || return nothing
    for mm in ms
        (mm::Core.MethodMatch).method.sig == S && return mm.method
    end
    return nothing
end
keywords(km::Method) = get!(() -> (try _keywords(km) catch; nothing end), KEYWORDS, km)
function _keywords(km::Method)
    m = positional_method(km)
    m === nothing && return nothing
    npos = length((Base.unwrap_unionall(m.sig)::DataType).parameters) - 1
    F = (Base.unwrap_unionall(m.sig)::DataType).parameters[1]
    b = TW._defined_by(m)
    # (a method of a default positional argument: it passes the keywords on to the method written, which states them)
    while b !== nothing && (Base.unwrap_unionall(b.sig)::DataType).parameters[1] == F
        m, b = b, TW._defined_by(b)
    end
    b === nothing && return nothing
    ps = (Base.unwrap_unionall(b.sig)::DataType).parameters
    full = length((Base.unwrap_unionall(m.sig)::DataType).parameters) - 1
    n = length(ps) - 2 - full
    n >= 0 || return nothing
    slurps = any(x -> endswith(string(x), "..."), Base.kwarg_decl(m))
    return Keywords(Base.method_argnames(b)[2:1+n], Base.rewrap_unionall(Tuple{ps[2+n], ps[2:1+n]..., ps[3+n:2+n+npos]...}, b.sig), slurps)
end
# the signatures an entry is read at
function check_signatures_of(m::Method)
    is_kwcall(m) || return TW.CheckSignature[check_signature_of(m)]
    no(why) = TW.CheckSignature[TW.CheckSignature(m, nothing, TW.StandInVar[], String[why])]
    k = keywords(m)
    k === nothing && return no("a keyword method whose keywords are not known")
    k.slurps && return no("keywords of any name, `k...`: name them")
    n = length(k.names)
    out = TW.CheckSignature[]
    u = Base.unwrap_unionall(k.sig)::DataType
    for skip in 0:n
        ix = Int[i for i in 1:n if i != skip]
        cs = TW.check_signature(m; sig = Base.rewrap_unionall(Tuple{u.parameters[1], u.parameters[1 .+ ix]..., u.parameters[2+n:end]...}, k.sig))
        cs.sig === nothing && return TW.CheckSignature[cs]
        qs = (cs.sig::DataType).parameters
        l = length(ix)
        sig = Tuple{typeof(Core.kwcall), NamedTuple{(k.names[ix]...,), Tuple{qs[2:1+l]...}}, qs[1], qs[2+l:end]...}
        push!(out, TW.CheckSignature(m, sig, cs.vars, cs.unhandled))
    end
    return out
end
# A named tuple made of a tuple holds what is known of the tuple's elements, a constant beside a value of a union too (Julia's inference
# keeps none where the tuple's type is not concrete)
function named_of(@nospecialize(ft), argtypes::Vector{Any})
    nargs(argtypes) == 2 && (a = argtypes[2]) isa Core.PartialStruct && ft isa DataType && ft.name === Type.body.name || return nothing
    N, T = nt_names(ft.parameters[1]), a.typ
    (N !== nothing && ft.parameters[1] isa UnionAll && T isa DataType && T.name === Tuple.name && !isconcretetype(T) && length(N) == length(T.parameters) &&
     !(a.fields[end] isa Core.TypeofVararg)) || return nothing
    return Core.PartialStruct(NamedTuple{N, V} where {V <: T}, copy(a.undefs), copy(a.fields))
end
# A keyword method's test of the names it is given: the names of a named tuple's type, those of them the method does not
# state, and whether there are any; the same at every type of the values
function of_names(@nospecialize(ft), argtypes::Vector{Any})
    if ft === typeof(keys) && nargs(argtypes) == 2
        N = nt_names(widenconst(argtypes[2]))
        return N === nothing ? nothing : Const(N)
    elseif ft === typeof(Base.diff_names) && nargs(argtypes) == 3
        a, b = argtypes[2], argtypes[3]
        (a isa Const && b isa Const && a.val isa Tuple{Vararg{Symbol}} && b.val isa Tuple{Vararg{Symbol}}) || return nothing
        return Const(filter(x -> !(x in b.val), a.val))
    elseif ft === typeof(isempty) && nargs(argtypes) == 2 && widenconst(argtypes[2]) === Tuple{}
        return Const(true)
    end
    return nothing
end
# (its values' types: a tuple type, or the bound of its variable, `NamedTuple{K, <:Tuple{…}}`)
nt_types(@nospecialize(T)) = (t = (Base.unwrap_unionall(T)::DataType).parameters[2]; t isa TypeVar ? t.ub : t)
nt_names(@nospecialize(T)) = (b = Base.unwrap_unionall(T); b isa DataType && b.name === NT_NAME && b.parameters[1] isa Tuple ? b.parameters[1] : nothing)
# A keyword call states a name the method has, at a value of the keyword's declared type; outside, it raises before the
# method's body is reached
function keywords_fit!(st::State, sv, @nospecialize(fm), @nospecialize(atype), maxm::Int)
    sig = holds_standin(st, atype) ? first(generalize(st, atype)) : atype
    ms = matches(ask_lookup(st, sig, 2))
    (ms isa Vector && length(ms) == 1) || return nothing
    m = (ms[1]::Core.MethodMatch).method
    (is_julias(m.module) || !is_kwcall(m)) && return nothing
    k = keywords(m)
    ps = (Base.unwrap_unionall(sig)::DataType).parameters
    N = nt_names(ps[2])
    (k === nothing || N === nothing) && return nothing
    T = nt_types(ps[2])
    (T isa DataType && length(T.parameters) == length(N)) || return nothing
    ix = Int[]
    for (i, x) in enumerate(N)
        j = findfirst(==(x), k.names)
        j === nothing ? (k.slurps || (fault!(st, sv, :nomethod, fm, Msg("no keyword `", x, "`: ", atype)); return nothing)) : push!(ix, i)
    end
    D = Base.unwrap_unionall(k.sig).parameters
    n = length(k.names)
    given = Base.rewrap_unionall(Tuple{ps[3], T.parameters[ix]..., ps[4:end]...}, sig)
    want = Base.rewrap_unionall(Tuple{D[1], Any[D[1 + findfirst(==(N[i]), k.names)] for i in ix]..., D[2+n:end]...}, k.sig)
    ask_below(st, given, want) || fault!(st, sv, :nomethod, fm, Msg("a keyword outside its declared type: ", atype))
    return nothing
end
# The entries of a module's check: `package_entries`, the keyword method of each that has one, and the methods Julia's
# runtime calls on its own (a module's `__init__`, a `@ccallable` method)
function bounds_entries(M::Module; own::Bool = false)
    pms = TW._package_methods(M)
    es = TW.package_entries(M; own, methods = pms)
    has = IdSet{Any}(es)
    for (m, _) in pms
        ((own && m.module !== M) || m in has) && continue
        if is_kwcall(m)
            m0 = positional_method(m)
            m0 === nothing || !(m0 in has) || push!(es, m)
        elseif is_default(m)
            # (an operation's default body, read at a value known by the trait: a call typed by the contract rests on it)
            push!(es, m)
        elseif isdefined(m, :ccallable) || (m.name === :__init__ && isdefined(m.module, :__init__) && m.sig === Tuple{typeof(m.module.__init__)})
            push!(es, m)
        end
    end
    # (a trait's equations, `Base._equation_value`, are the library's code, which `@trait` writes in the module)
    return filter!(m -> in_table(m) && (is_kwcall(m) || !TW._is_machinery(m)), es)      # (a method withdrawn is none)
end
in_image(@nospecialize(x)) = ccall(:jl_object_in_image, UInt8, (Any,), x) != 0x00

# What an entry rests on, while it is collected: its questions' places, and whether they are all there
mutable struct Rests
    ix::BitSet
    sure::Bool
end
Rests() = Rests(BitSet(), true)
add!(R::Rests, S::Rests) = (union!(R.ix, S.ix); R.sure &= S.sure; nothing)
function keep_ask!(K::Kept, R::Rests, world::UInt, kind::Symbol, @nospecialize(a), @nospecialize(b) = nothing)
    k = (kind, a, b)
    i = get(K.index, k, nothing)                # (no closure over the types, as in `given_code`)
    if i === nothing
        push!(K.asks, KeptAsk(kind, a, b, answer_of(kind, a, b, world)))
        push!(K.loose, false)
        i = K.index[k] = length(K.asks)
    end
    K.framed || (K.loose[i] = true)
    push!(R.ix, i::Int)
    return K.asks[i].answer
end
unsure!(R::Rests, why::Symbol, @nospecialize(x)) = (TRACE[] && trace(:unsure, (why, x)); R.sure = false; nothing)
# Whether a type is a member of a variable's own type, `x isa T`: a stand-in is no set, and no membership is of it. (Asked at
# its generalization, `Type{X}` of an `X <: Tr`, it would be the question which members `Tr` has now, for `Tr` is such an
# `X`: any later member would end the verdict, finding 663.)
function at_standin_set(st::State, @nospecialize(sig))
    ps = (Base.unwrap_unionall(sig)::DataType).parameters
    length(ps) == 3 && ps[1] === typeof(Core.implements) || return false
    q = ps[2]
    return q isa DataType && q.name === Type.body.name && isstandin(st, q.parameters[1])
end
# Whether an open type is a member of a set, `x isa T` or `x isa Tr` at an `x` of an open type. **No verdict asks which members a
# trait has** (finding 663): what inference took from the lookup is whether none may be, some may, or all are, and a later
# member leaves the second as it is. (A set whose own parameters are open is no such question: a membership binds them.)
function membership(@nospecialize(sig))
    ps = (Base.unwrap_unionall(sig)::DataType).parameters
    (length(ps) == 3 && ps[1] === typeof(Core.implements) && ps[2] isa DataType && ps[2].name === Type.body.name) || return false
    return ps[2].parameters[1] isa TypeVar || !Base.has_free_typevars(ps[2])
end
member_answer(@nospecialize(ms)) = !(ms isa Vector) ? :some : covers_bound(ms) ? :all : isempty(matches(ms)) ? :none : :some
# (an edge whose lookup finds more methods than the limit asks nothing: its answer would never change)
function keep_lookup!(K::Kept, R::Rests, st::State, @nospecialize(sig), could::Bool; edge::Bool = true)
    sig === Union{} && return nothing       # (a call of no value, in code of Julia's that no run reaches)
    if holds_standin(st, sig)
        at_standin_set(st, sig) && return nothing
        sig, _, could = generalized(st, sig)
        holds_standin(st, sig) && return unsure!(R, :standin, sig)
    end
    membership(sig) && return (keep_ask!(K, R, st.world, :member, sig); nothing)
    a = keep_ask!(K, R, st.world, :lookup, sig, could)
    edge && a === nothing && unsure!(R, :limit, sig)
    return nothing
end
# The globals a method's source names (Julia keeps no edge to them: it scans the source, `scan_new_method!`), but for
# Julia's own methods, whose globals nothing replaces
function keep_globals!(K::Kept, R::Rests, st::State, @nospecialize(m))
    (m isa Method && !is_julias(m.module) && isdefined(m, :source) && m.source isa CC.MaybeCompressed) || return nothing
    K.framed = false
    S = get!(K.index, m) do
        S = Rests()
        CC.ReinferUtils.foreachgr(g -> keep_ask!(K, S, st.world, :global, convert(Core.Binding, g)), CC._uncompressed_ir(m))
        S
    end::Rests
    return add!(R, S)
end
# Julia's edges, each a question; `callee`: the callee an edge names (a code instance, or a method instance or a method,
# where Julia had no code of it to name). The forms are those Julia's own validation at a load reads (`verify_method` in the
# compiler's `reinfer.jl`).
function keep_edges!(callee, K::Kept, R::Rests, st::State, es::Core.SimpleVector)
    j = 1
    while j <= length(es)
        e = es[j]
        if e isa Core.CodeInstance || e isa Core.MethodInstance
            keep_lookup!(K, R, st, (e isa Core.CodeInstance ? CC.get_ci_mi(e) : e).specTypes, false)
            callee(e)
            j += 1
        elseif e isa Core.Binding
            keep_ask!(K, R, st.world, :global, e)
            j += 1
        elseif e isa Int                      # (the number of methods, the signature, a callee per method)
            keep_lookup!(K, R, st, es[j+1], false)
            foreach(k -> callee(es[k]), j+2:j+1+abs(e))
            j += 2 + abs(e)
        elseif e isa Type                     # (a signature at the method table, or an `invoke`'s and its callee)
            es[j+1] isa Core.MethodTable || callee(es[j+1])
            if es[j+1] isa Core.MethodTable || holds_standin(st, e)
                keep_lookup!(K, R, st, e, false)
            else
                keep_ask!(K, R, st.world, :invoke, e)
            end
            j += 2
        else
            unsure!(R, :edge, e)
            j += 1
        end
    end
    return nothing
end
# A method, not Julia's, whose source or whose declaration asserts that its result is consistent (`@assume_effects`): Julia
# may evaluate a call of it while it infers, and keeps no edge to what that read, a constant's changeable content among it.
# No question names it: an entry that reads such a method is never sure.
const ASSERTS = IdDict{Any,Any}()             # a method => whether it does; `:clean` => the code instances under which none does
function asserts(@nospecialize(m))
    (m isa Method && !is_julias(m.module)) || return false
    # (a generated method: what its code asserts is not in the method, and what its generator read left no edge)
    isdefined(m, :generator) && return true
    return get!(ASSERTS, m) do
        CC.decode_effects_override(m.purity).consistent ||
            (isdefined(m, :source) && m.source isa CC.MaybeCompressed &&
             any(f -> CC.decode_statement_effects_override(f).consistent, (CC._uncompressed_ir(m)::Core.CodeInfo).ssaflags))
    end::Bool
end
# the same of any code under a code instance, one of an image's too
function rests_on_assertion(ci::Core.CodeInstance)
    clean = get!(IdSet{Any}, ASSERTS, :clean)::IdSet{Any}
    seen = Any[]
    work = Any[ci]
    while !isempty(work)
        c = pop!(work)::Core.CodeInstance
        c in clean && continue
        push!(clean, c); push!(seen, c)
        if asserts(CC.get_ci_mi(c).def)
            foreach(x -> delete!(clean, x), seen)
            return true
        end
        # (an instance names a call inside a cycle: its code is reached from the cycle's other frames, its method is not)
        isdefined(c, :edges) && for e in c.edges
            e isa Core.CodeInstance && push!(work, e)
            e isa Core.MethodInstance && asserts(e.def) && return true
        end
    end
    return false
end
# What a code instance of Julia's rests on: itself where it lies in an image; else what its edges name, its callees with it. (Its own
# questions once, whoever reaches it.)
function code_rests!(K::Kept, st::State, ci::Core.CodeInstance)
    K.framed = false
    return get!(K.index, ci) do
        R, callees = Rests(), Any[]
        if (@atomic :acquire ci.max_world) != typemax(UInt)
            unsure!(R, :ended, ci)
        elseif in_image(ci)
            keep_ask!(K, R, st.world, :code, ci)
            rests_on_assertion(ci) && unsure!(R, :asserted, ci)
        else
            mi = CC.get_ci_mi(ci)
            asserts(mi.def) && unsure!(R, :asserted, ci)
            keep_lookup!(K, R, st, mi.specTypes, false)
            keep_globals!(K, R, st, mi.def)
            keep_edges!(K, R, st, ci.edges) do e
                # (a method instance: a call inside a cycle, whose code Julia ends with the callee's by a backedge on it)
                e isa Core.MethodInstance && asserts(e.def) && unsure!(R, :asserted, e)
                x = e isa Core.MethodInstance ? owned_ci(e, ci.owner) : e
                x isa Core.CodeInstance && push!(callees, x)
            end
        end
        (R, callees)
    end::Tuple{Rests,Vector{Any}}
end

own_policy_code(mm::Core.MethodMatch, world::UInt) = own_policy_code(CC.specialize_method(mm), world)
function own_policy_code(mi::Core.MethodInstance, world::UInt)
    facts = Base.invoke_in_typeinf_world(CC.mi_policy_facts, mi)::Bool
    nat = Base.invoke_in_typeinf_world(Core.kwcall, (; facts), NativeInterpreter, world)
    return try Base.invoke_in_typeinf_world(CC.typeinf_ext, nat, mi, CC.SOURCE_MODE_NOT_REQUIRED) catch; nothing end
end
# a result of Julia's the engine asked for (`julia_rtx`): its code
function julias_code_at(R::Rests, st::State, @nospecialize(sig))
    hit = get(JRT, sig, nothing)
    hit === nothing && return Any[]         # (more methods than the call's limit: its lookup is a question of its own)
    ms = matches(lookup(sig, KEPT_LIMIT, st.world))
    cis = hit[5]
    if ms isa Vector && length(cis) < length(ms)
        # (a method of another policy than the engine's native interpreter, a trait package's: its result was read
        # with no code instance; its own is asked for, under its own policy, as a member's check instance does)
        cis = Any[own_policy_code(mm::Core.MethodMatch, st.world) for mm in ms]
        all(ci -> ci isa Core.CodeInstance, cis) || (unsure!(R, :nocode, sig); return Any[])
    end
    return cis
end

function keep_entry!(K::Kept, st::State, v::BoundsVerdict)
    R = rests_of!(K, st, v.rests)
    fault = v.verdict === :pass ? nothing : (f = first(v.faults); Msg(f.kind, ": ", string(f.what), " at ", f.file, ":", f.line))
    push!(K.entries, KeptEntry(v.method, v.read, length(v.residuals), open_calls((v,), st.root), collect(Int, R.ix), R.sure, fault, UInt[st.world]))
    return nothing
end
# what frames rest on, and what was asked for no frame (those first: a question both ask is `loose`)
function rests_of!(K::Kept, st::State, rests::Vector{Any})
    R = Rests()
    st.notes = notes_of(st.world, st.root)
    owner = owner_of(st.world, st.root)
    seen = IdSet{Any}()
    isframe(x) = x isa Core.MethodInstance || x isa CC.InferenceResult
    for framed in (false, true)
        work = filter(x -> isframe(x) === framed, rests)
        while !isempty(work)
            x = pop!(work)
            x in seen && continue
            push!(seen, x)
            K.framed = framed
            if isframe(x)
                # (a frame: every inference of it in this world left its edges and the engine's questions in its notes)
                mi = x isa CC.InferenceResult ? x.linfo : x
                keep_globals!(K, R, st, mi.def)
                asserts(mi.def) && unsure!(R, :asserted, mi)
                nt = get(st.notes, x, nothing)
                nt === nothing || (append!(work, nt.reads); foreach(c -> push!(work, c[2]), nt.consts))
            elseif x isa Vector{Any}
                append!(work, x)
            elseif x isa Core.CodeInstance
                S, callees = code_rests!(K, st, x)
                add!(R, S); append!(work, callees)
            elseif x isa Core.SimpleVector
                keep_edges!(K, R, st, x) do e
                    if e isa Core.CodeInstance && e.owner !== owner
                        push!(work, e)
                    elseif e isa Core.CodeInstance
                        push!(work, CC.get_ci_mi(e), e.edges)
                    elseif e isa Core.MethodInstance
                        push!(work, e)
                    end
                end
            else
                q = x::Ask
                if q.kind === :lookup
                    keep_lookup!(K, R, st, q.a, q.b::Bool; edge = false)
                elseif q.kind === :julia
                    append!(work, julias_code_at(R, st, q.a))
                elseif q.kind === :known
                    # (at what the caller knows, `julia_known`: the inference's own code instances, whose edges can be more than those at the
                    # types, where Julia may find too many methods and keep none)
                    (q.a::KnownRow).sure || unsure!(R, :noinference, q.a.known)
                    append!(work, q.a.cis)
                elseif (q.kind === :subtype || q.kind === :meet) && (holds_standin(st, q.a) || holds_standin(st, q.b))
                    unsure!(R, q.kind, (q.a, q.b))
                else
                    keep_ask!(K, R, st.world, q.kind, q.a, q.b)
                end
            end
        end
    end
    return R
end

# the entries that are methods of this world (`dispatch_status`: the method is the one its own signature selects)
selects_itself(m::Method) = (m.dispatch_status & CC.ReinferUtils.METHOD_SIG_LATEST_WHICH) != 0x00
in_table(m::Method) = selects_itself(m) || TW._method_in_table(m)
# the entries whose verdict does not hold in the latest world, and the questions answered otherwise there
function ended_entries(K::Kept, es::Vector{KeptEntry} = K.entries)
    world = Base.get_world_counter()
    mq = ccall(:jl_set_membership_query_world, UInt, (UInt,), world)
    held = fill(0x02, length(K.asks))         # (asked once, and only where an entry rests on it)
    function same(i::Int)
        held[i] === 0x02 || return held[i] === 0x01
        q = K.asks[i]
        # (an `invoke` at a method's own signature: Julia's own bit says whether it still runs that method)
        h = (q.kind === :invoke && q.answer isa Method && q.a === q.answer.sig && selects_itself(q.answer)) ||
            same_answer(q.answer, answer_of(q.kind, q.a, q.b, world))
        held[i] = h
        return h
    end
    return try
        KeptEntry[e for e in es if !(all(map(same, e.rests)) && e.sure)], findall(==(0x00), held)
    finally
        ccall(:jl_set_membership_query_world, UInt, (UInt,), mq)
    end
end

# What is kept of a package: what its checks in this process found, or its image's (a copy: the image's object is not changed)
const KEPT = IdDict{Module,Kept}()
function kept_of(P::Module)
    haskey(KEPT, P) && return KEPT[P]
    Base.invokelatest(isdefinedglobal, P, :__tw_bounds_check__) || return nothing
    r = Base.invokelatest(getglobal, P, :__tw_bounds_check__)
    r isa Base.RefValue{Any} && r[] isa Kept || return nothing
    k = r[]::Kept
    es = KeptEntry[KeptEntry(e.method, e.read, e.residuals, e.open, e.rests, e.sure, e.fault, UInt[]) for e in k.entries]
    return KEPT[P] = Kept(copy(k.refused), es, copy(k.asks), copy(k.loose), nothing, false)
end
# The verdict of a check of `M`, beside what is kept of its package already: another checked module's, or an edit's, whose entries
# replace those they were. The image being written keeps it (but not where a control of the measurements is on, which weakens a rule).
function keep_verdict!(M::Module, r::BoundsReport, K::Kept)
    root, name = TW._package_root(M), fullname(M)
    K.index = nothing
    old = kept_of(root)
    if old === nothing
        old = KEPT[root] = K
        if ccall(:jl_generating_output, Cint, ()) != 0 && isempty(get(ENV, "FTA2_CONTROL", ""))
            try
                Core.eval(root, :(const __tw_bounds_check__ = $(Ref{Any}(K))))
            catch
                # (a root whose definition has ended: nothing is kept, and the package is "not yet" from its image)
            end
        end
    else
        replace_entries!(old, K)
    end
    filter!(!=(name), old.refused)
    passes(r) || push!(old.refused, name)
    empty!(DECIDED)             # (another's pass may have waited for this one)
    return settle!(root, old, holds(old))
end
# what the process's tables say of a package
function settle!(P::Module, K::Kept, ok::Bool)
    es = filter(e -> in_table(e.method), K.entries)
    READ[P] = IdSet{Method}(m for e in es for m in e.read)
    RESIDUALS[P] = sum(e -> e.residuals, es; init = 0)
    OPEN_CALLS[P] = Any[c for e in es for c in e.open]
    PASSED[P] = ok
    return nothing
end
# **An answer that changes nothing ends no verdict** (finding 1026: a package that sorts at an open element rests on what methods `isless` has, and each new type
# brings one). The frames that asked the questions `qs`, which this world answers otherwise, are read again, each alone, where the tables of the world that made the
# verdicts hold them. Where each comes to the result it had and notes what it noted, with what it reaches, its callers read what they read before: the verdicts of
# `ended` hold, and rest on what these frames ask now. A question asked for no frame, or by Julia's own code, is not settled so.
const READ_AGAIN = 64           # (more frames than these: the entries are read)
const AGAIN = Dict{Tuple{UInt,Module},Vector{Tuple{Any,State}}}()          # a world and a package => the frames read again there, and where they were read first
function read_again!(root::Module, K::Kept, ended::Vector{KeptEntry}, qs::Vector{Int})::Bool
    all(i -> K.asks[i].kind in (:lookup, :member) && !K.loose[i], qs) && all(e -> e.sure && !isempty(e.worlds), ended) || return false
    world = Base.get_world_counter()
    sigs, found = IdSet{Any}(K.asks[i].a for i in qs), IdSet{Any}()
    frames = Tuple{Any,State}[]
    add!(x, st0) = any(f -> same_frame(f[1], x), frames) || push!(frames, (x, st0))
    ws = unique(UInt[w for e in ended for w in e.worlds])
    foreach(w -> foreach(f -> add!(f...), get(AGAIN, (w, root), Tuple{Any,State}[])), ws)
    for w in ws
        C = cache_of(w)
        st0 = State(root, w, C.bound, IdDict{Any,Bool}(), C.gmemo, notes_of(w, root), C, nothing)
        foreach(((x, nt),) -> asks_any!(found, st0, sigs, nt.reads) && add!(x, st0), st0.notes)
    end
    length(found) == length(sigs) && length(frames) <= READ_AGAIN || return false
    C = cache_of(world)
    st = State(root, world, C.bound, IdDict{Any,Bool}(), C.gmemo, notes_of(world, root), C, nothing)
    # (a seed's stand-in is a check's own)
    all(e -> all(cs -> cs.sig !== nothing && isempty(first(place_seeds(C, cs.sig))), check_signatures_of(e.method)), ended) || return false
    for t in unique(t -> objectid(t.tabs), State[t for (_, t) in frames])
        merge!(st.bound, t.bound); merge!(C.fresh, t.tabs.fresh); union!(C.placed, t.tabs.placed)
    end
    K2 = Kept()
    R = in_check(root, world) do
        interp = pass_interp(st, TW._build_base(), Any[])
        new = Any[frame_again(interp, st, t, x) for (x, t) in frames]
        any(isnothing, new) ? nothing : rests_of!(K2, st, new)
    end
    (R === nothing || !R.sure) && return false
    n, gone = length(K.asks), BitSet(qs)
    append!(K.asks, K2.asks); append!(K.loose, K2.loose)
    for (i, e) in enumerate(K.entries)
        any(x -> x === e, ended) || continue
        K.entries[i] = KeptEntry(e.method, e.read, e.residuals, e.open, append!(filter(!in(gone), e.rests), (n + j for j in R.ix)), true, e.fault,
                                 push!(filter(w -> !haskey(AGAIN, (w, root)), e.worlds), world))
    end
    AGAIN[(world, root)] = frames
    replace_entries!(K, Kept())
    return true
end
same_frame(@nospecialize(a), @nospecialize(b)) =
    a === b || a isa CC.InferenceResult && b isa CC.InferenceResult && a.linfo === b.linfo && same_known(a.argtypes, b.argtypes)
# whether what a frame read asks one of the lookups `sigs` (as `rests_of!` keeps them); those it asks are added to `found`
function asks_any!(found::IdSet{Any}, st::State, sigs::IdSet{Any}, reads)
    any_ = false
    for x in reads
        if x isa Vector{Any} || x isa Core.SimpleVector
            any_ |= asks_any!(found, st, sigs, x)
            continue
        end
        T = x isa Ask ? (x.kind === :lookup ? x.a : nothing) : x isa Core.CodeInstance ? CC.get_ci_mi(x).specTypes : x isa Core.MethodInstance ? x.specTypes : x
        T isa Type && T !== Union{} || continue
        T in sigs || (holds_standin(st, T) && T <: Tuple && (T = first(generalized(st, T))) in sigs) || continue
        push!(found, T); any_ = true
    end
    return any_
end
# a frame of another world read in this one: its key here, where it says what it said there; else `nothing`
function frame_again(interp::BoundsInterp, st::State, st0::State, @nospecialize(x))
    mi = (x isa CC.InferenceResult ? x.linfo : x)::Core.MethodInstance
    ci = owned_ci(x, owner_of(st0.world, st0.root))
    ci === nothing && return nothing
    c = x isa CC.InferenceResult ? CC.InferenceResult(mi, copy(x.argtypes), x.overridden_by_const) : CC.InferenceResult(mi, CC.typeinf_lattice(interp))
    mi in st0.tabs.arms && push!(st.tabs.arms, mi)
    delete!(st.notes, mi)
    empty!(st.pass); empty!(st.cands); empty!(st.loose); empty!(st.clean); empty!(st.whole); st.sv = nothing; st.interp = interp
    fr = CC.InferenceState(c, :no, interp)
    fr === nothing && return nothing
    CC.typeinf(interp, fr)
    CC.is_inferred(fr) && isempty(st.loose) || return nothing
    c.ci_as_edge = CC.codeinst_as_edge(interp, fr, nothing)
    was = x isa CC.InferenceResult ? (x.result, x.exc_result, x.ipo_effects) : (CC.cached_return_type(ci), ci.exctype, CC.decode_effects(ci.ipo_purity_bits))
    (same_known(was[1], c.result) && was[2] == c.exc_result && was[3] === c.ipo_effects) || return nothing
    y = x isa CC.InferenceResult ? c : mi
    a, b = noted(st0, x, ci), noted(st, y, c.ci_as_edge)
    return length(a) == length(b) && all(u -> any(==(u), b), a) ? y : nothing
end
# what a frame and those it reaches noted that a caller, or the verdict, reads
function noted(st::State, @nospecialize(x0), ci0::Core.CodeInstance)
    owner = owner_of(st.world, st.root)
    out, seen, work = Any[], IdSet{Any}(), Any[x0]
    note!(@nospecialize(u)) = any(==(u), out) || push!(out, u)
    while !isempty(work)
        x = pop!(work)
        x in seen && continue
        push!(seen, x)
        nt = get(st.notes, x, nothing)
        if nt !== nothing
            for (k, fs) in ((:fault, nt.faults), (:residual, nt.residuals)), f in fs; note!((k, f.kind, f.what, f.file, f.line)); end
            foreach(o -> note!((:obligation, o.sig, o.caller)), nt.obligations)
            for (k, ls) in ((:lacks, nt.lacks), (:beyond, nt.beyond)), l in ls; note!((k, l[1], l[2])); end
            foreach(c -> push!(work, c[2]), nt.consts)
            push_edges!(work, nt.linked)
        end
        x isa Core.MethodInstance && x.def isa Method && within(x.def.module, st.root) && note!((:reads, x.def))
        ci = x === x0 ? ci0 : owned_ci(x, owner)
        ci === nothing || at_forwarding(st, x) || push_edges!(work, ci.edges, nt)
        r = get(st.tabs.reads, x, nothing)
        r === nothing || push_edges!(work, r)
    end
    return out
end
# whether nothing of the package is refused
holds(K::Kept) = isempty(K.refused) && !any(e -> e.fault !== nothing && in_table(e.method), K.entries)
# (the questions of the entries replaced go with them)
function replace_entries!(old::Kept, K::Kept)
    asks, loose, at = KeptAsk[], Bool[], Dict{Tuple{Bool,Int},Int}()
    moved(e, new::Bool) = KeptEntry(e.method, e.read, e.residuals, e.open, Int[get!(at, (new, i)) do
        push!(asks, (new ? K : old).asks[i]); push!(loose, (new ? K : old).loose[i]); length(asks)
    end for i in e.rests], e.sure, e.fault, e.worlds)
    es = KeptEntry[moved(e, false) for e in old.entries if !any(x -> x.method === e.method, K.entries)]
    append!(es, KeptEntry[moved(e, true) for e in K.entries])
    old.entries, old.asks, old.loose = es, asks, loose
    return nothing
end

# **A package's pass is a claim about one world, and is asked again where it is used**, whether its image holds it or a check of this
# process made it (findings 370, 415, 427): where a check asks for it (`passed`, `checked`, `discharged`, `residuals_of`), once in a world, and
# after those it rests on itself. The entries whose verdict does not hold in this world are checked again in it, and what that finds is kept, a
# refusal too: it holds until an answer changes. One whose verdict rests on that of the package being checked, which has none yet, is not passed
# meanwhile: asked now it would be refused for want of it, and that answer kept for this world (finding 907).
const DECIDED = IdDict{Module,Tuple{UInt,Bool}}()         # the world its pass was decided in, and whether it was, or waits
const DECIDING = IdDict{Module,Bool}()        # the packages being checked or decided, and whether their last verdict is there to read
const WHY = IdDict{Module,Any}()              # why a package's kept pass does not hold, for the obligation's fault
why_ended(fm::Module) = (w = get(WHY, TW._package_root(fm), nothing); w === nothing ? "" : w)
function decide!(P::Module)::Bool             # (false: it waits for the package being checked)
    haskey(DECIDING, P) && return DECIDING[P]
    world = Base.get_world_counter()
    d = get(DECIDED, P, nothing)
    d !== nothing && d[1] === world && return d[2]
    K = kept_of(P)
    DECIDING[P] = haskey(PASSED, P)
    sure = true
    try
        if K === nothing
        elseif !all(decide!, owners_asked(K))
            delete!(PASSED, P)
            sure = false
        elseif !isempty(K.refused)
            settle!(P, K, false)
        else
            PASSED[P] = false                 # (nothing of it is passed until every entry's verdict holds)
            # (an entry replaced or deleted since is no entry in this world, and what it read is not read)
            ended, qs = ended_entries(K, filter(e -> in_table(e.method), K.entries))
            if !isempty(ended) && !read_again!(P, K, ended, qs)
                K2 = Kept()
                check_bounds(P; ms = Method[e.method for e in ended], root = P, keep = K2, refusals = true)
                RECHECKED[] += length(ended)
                replace_entries!(K, K2)
            end
            i = findfirst(e -> e.fault !== nothing && in_table(e.method), K.entries)
            WHY[P] = i === nothing ? nothing : Msg(" (its pass does not hold with what was defined since, and checked again it is refused: ", K.entries[i].fault, ")")
            settle!(P, K, i === nothing)
        end
        DECIDED[P] = (world, sure)
    finally
        delete!(DECIDING, P)
    end
    return sure
end
# the packages whose verdicts a package's own rests on
function owners_asked(K::Kept)
    Ps = IdSet{Module}()
    for q in K.asks
        q.kind in (:passed, :checked, :residuals) ? push!(Ps, TW._package_root(q.a::Module)) :
            q.kind === :discharged && push!(Ps, TW._package_root((q.a::Method).module))
    end
    return Ps
end
const RECHECKED = Ref(0)                      # the entries checked again since a verdict of theirs ended, in the process

# (the knobs are read from the process's environment at each check, `check_bounds`, not from the image: a value read
# while the library's image was written would stay in it)
const PROGRESS = Ref(false)
# a line per frame and per lookup under the bound (the first 400 of each, then every 1000th): where a pass does not end
const TRACE = Ref(false)
const TRACE_N = Dict{Symbol,Int}()
function trace(kind::Symbol, @nospecialize(x))
    n = TRACE_N[kind] = get(TRACE_N, kind, 0) + 1
    (n <= 400 || n % 1000 == 0) && (println(stderr, "[", kind, " ", n, "] ", first(string(x), 400)); flush(stderr))
    return nothing
end
# a fault's text in the words of the method checked: a stand-in by the name of the variable it stands for
function in_its_words(m::Method, s::String)
    for v in check_signature_of(m).vars
        v.standin isa Type && (s = replace(s, string(v.standin) => v.name))
    end
    return s
end
function show_refusal(io::IO, r::BoundsReport)
    print(io, "the check of ", r.mod, " refused ", count(v -> v.verdict !== :pass, r.verdicts),
          " of ", length(r.verdicts), " methods", isempty(r.surface) ? "" : string(", and ", length(r.surface), " of its surface's declarations"))
    foreach(f -> TW._show_surface_fault(io, f), r.surface)
    for v in r.verdicts, f in v.faults
        print(io, "\n  ", v.method.name, ": ", f.kind, ": ", in_its_words(v.method, string(f.what)), " (", f.file, ":", f.line, ")")
    end
end
# the assumptions the verdicts rest on (`@assume`), and those the check does not need: each where it is written
function assumed_places(r::BoundsReport)
    at(kind) = unique(Any[(c.method, c.pc) for v in r.verdicts for c in v.record if c.kind === kind])
    used = at(:assumed)
    return used, filter(x -> !(x in used), at(:assumed_settled))
end
function assumed_text((m, pc))
    code = isdefined(m, :generator) ? Any[] : (Base.uncompressed_ast(m)::Core.CodeInfo).code
    ss = pc <= length(code) ? TW._sites_in(code[pc]) : TW.AssumptionSite[]
    return isempty(ss) ? string(m.name, " (", m.file, ":", m.line, ")") : string(ss[1].text, " (", ss[1].file, ":", ss[1].line, ")")
end
# what a module's verdicts are given: its assumptions, its calls read from Julia's code, and those of them that call
# what the bound does not state; the same of the packages it uses
function given_of(r::BoundsReport)
    count_open(cs) = (d = Dict{Any,Bool}(); foreach(((m, pc, l),) -> d[(m, pc)] = l | get(d, (m, pc), false), cs); (length(d), count(values(d))))
    own = (length(first(assumed_places(r))), count_open(open_calls(r.verdicts, TW._package_root(r.mod)))...)
    root = TW._package_root(r.mod)
    roots = unique(Any[TW._package_root(m) for m in TW._used_modules(r.mod) if !within(m, root)])
    carried = (count(a -> !within(a.mod, r.mod), TW.assumptions(r.mod)), count_open(c for P in roots for c in get(OPEN_CALLS, P, ()))...)
    return own, carried
end
function given_text(own, carried)
    (a, m, k) = own .+ carried
    of(x) = x == 0 ? "" : string(" (", x, " of the packages it uses)")
    x = String[]
    a == 0 || push!(x, string(a, a == 1 ? " assumption" : " assumptions", of(carried[1])))
    m == 0 || push!(x, string(m, m == 1 ? " call" : " calls", " read from Julia's code", of(carried[2]), k == 0 ? "" :
        string(", ", k, " of them with no method at some type", of(carried[3]))))
    return isempty(x) ? "" : string(", given ", join(x, " and "))
end
function Base.show(io::IO, ::MIME"text/plain", r::BoundsReport)
    used, idle = assumed_places(r)
    own, carried = given_of(r)
    if passes(r)
        t = given_text(own, carried)
        print(io, r.mod, ": fully typed", t, "; ", length(r.verdicts), " entries")
    else
        show_refusal(io, r)
        all(iszero, own .+ carried) || print(io, "\n  beside these", given_text(own, carried))
    end
    foreach(x -> print(io, "\n  assumed: ", assumed_text(x)), used)
    foreach(x -> print(io, "\n  lacks: ", x), unique(string(f.what, " (", f.file, ":", f.line, ")") for v in r.verdicts for f in v.residuals if f.kind === :lacks))
    foreach(x -> print(io, "\n  not needed, the check settles the call: @assume ", assumed_text(x)), idle)
end

# At a module's end and while an image is written, the check's code is not recorded for the image, and at the check's end
# every code instance under the check's owners is ended and taken out of its instance's cache, with any code at a
# stand-in a reading left (one walk over the methods for both). The verdict cache reads its frames from those code
# instances, so it goes with them. What stays: the method instances at stand-ins the check made (no code), as the present
# check's trace (traits T-194): `ODECore` 223 of 968 (E-655's `left-odecore`). In a session the check's code stays, for
# the verdict cache (traits §14.1's invariant holds for the image).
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
            standin = CC.has_standin(mi.specTypes) && TW._at_standin(mi.specTypes)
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

# The reach of a module's check (`_record_entry_reach!`): each function the entries' own code
# calls, by the key a later method is looked up by (`_edit_keys`), with the entries that call it. A method defined after
# the module's end is checked again where its key is reached (traits §14.3).
function record_reach!(M::Module, r::BoundsReport)
    R = IdDict{Any,Vector{Method}}()
    foreach(v -> v.verdict === :pass && note_reach!(R, v, TW._package_root(M)), r.verdicts)         # (what the check refused itself, no later method breaks)
    TW._record_entry_reach!(M, R)
    return nothing
end
function note_reach!(R::IdDict{Any,Vector{Method}}, v::BoundsVerdict, root::Module)
    for row in v.record
        row.kind === :store && continue
        u = Base.unwrap_unionall(row.sig)
        (u isa DataType && !isempty(u.parameters)) || continue
        F = u.parameters[1]
        keys_ = Any[TW._reach_lookup_key(F), TW._property_key(row.sig, root)]
        F === typeof(Core.kwcall) && length(u.parameters) >= 3 && push!(keys_, TW._reach_lookup_key(u.parameters[3]))
        for key in keys_
            key === nothing && continue
            es = get!(() -> Method[], R, key)
            any(x -> x === v.method, es) || push!(es, v.method)
        end
    end
    return nothing
end

# Rule 10's judge (`TraitWorld._judge_results`, traits §6.8): each method read at the check signature of a meeting with a declared signature, as an
# entry is at its own. A row: the request's number, the signature, the result, the number of faults (of a method that only raises there: whether
# one makes it). `reach`: the functions its code calls, a later method of which has it judged again
function read_meetings!(rows::Vector{Any}, reqs::Vector{Tuple{Int,Method,TW.CheckSignature}}, reach)
    R = IdDict{Any,Vector{Method}}()
    TW._outside_the_image() do
        for (i, m, cs) in reqs
            for v in check_bounds(m.module; ms = Method[m], at = cs, builds = false).verdicts
                push!(rows, (i, v.sig, v.rt, length(v.faults)))
                note_reach!(R, v, TW._package_root(m.module))
            end
        end
        ccall(:jl_generating_output, Cint, ()) == 0 || drop_code!()
    end
    reach === nothing || TW._merge_reach!(reach, R)
    return nothing
end

# The code of `M`'s methods made before its check passed (a member's check, the check's own questions of Julia's inference) holds the mode's question where
# it leaves a call to run time (`fully_typed_fault`): it is ended, and made without it where it is next asked for.
function end_asking_code!(M::Module)
    world = Base.get_world_counter()
    Base.visit(Core.methodtable) do m
        (m isa Method && m.module === M && ccall(:jl_method_asks_at_run, Cint, (Any,), m) == 0) || return
        for mi in Base.specializations(m)
            ci = mi isa Core.MethodInstance && isdefined(mi, :cache) ? mi.cache : nothing
            while ci isa Core.CodeInstance
                next = isdefined(ci, :next) ? ci.next : nothing
                e = CC.decode_effects(ci.ipo_purity_bits)
                if ci.owner === nothing && !(CC.is_nortsite(e) && CC.is_nodyncall(e))
                    CC.closed_end_code!(ci, world); CC.closed_unlink_code!(ci)
                end
                ci = next
            end
        end
    end
    return nothing
end

# The faults of the module's surface (rules 5, 6, 8 and 12), with the results the check found. **A constructor states its result by its
# name** (rule 5, finding 584): `T(…)` needs no written result where each reading of it returns a `T`; any other needs one.
function surface_faults(M::Module, r::BoundsReport)
    vs = IdDict{Method,Vector{BoundsVerdict}}()
    foreach(v -> push!(get!(Vector{BoundsVerdict}, vs, v.method), v), r.verdicts)
    named(v) = (Base.unwrap_unionall(v.sig)::DataType).parameters[1].parameters[1]
    constructs(m) = haskey(vs, m) && all(v -> v.sig !== nothing && v.rt <: named(v), vs[m])
    return TW._surface_faults(M; own = true, constructs) do m
        x = haskey(vs, m) && vs[m][1].sig !== nothing ? m : nothing
        if x !== nothing && vs[m][1].rt === Union{} && !isempty(Base.kwarg_decl(m))      # (a keyword without a default: only the call that gives it returns)
            i = findfirst(k -> is_kwcall(k) && positional_method(k) === m, collect(Method, keys(vs)))
            i === nothing || (x = collect(Method, keys(vs))[i])
        end
        x === nothing || vs[x][1].sig === nothing ? nothing : (first(check_signatures_of(x)), vs[x][1].rt)
    end
end

# Full typing is settled for the methods a check that passed read. One of the module's that no entry reaches is not public and serves none that
# is: a call of it from outside the module asks when it runs, as the call of any method in the mode that no check read (finding 1025).
function settle_methods!(M::Module, r::BoundsReport, ms::Vector{Method})
    read = IdSet{Method}(m for v in r.verdicts for m in v.read)
    foreach(v -> push!(read, v.method), r.verdicts)
    for m in union!(IdSet{Method}(ms), read)
        # (what `@trait` writes, an operation's own methods and a kept form's, is the library's code, which leaves nothing unsettled)
        m.module === M && ccall(:jl_set_method_checked, Cvoid, (Any, Cint), m, m in read || TW._is_trait_method(m))
    end
end

# (a measurement's knob, X-5: where `JULIA_TW_PACKAGE_CHECK` is set, a line with the check's time and Julia's compile time in it;
# `JULIA_TW_TRACE_COMPILE=1` prints each method Julia compiles during the check, with
# its time, as `@trace_compile` does)
function check_at_end(M::Module, mode::Int)
    knob = haskey(ENV, "JULIA_TW_PACKAGE_CHECK")
    trace = get(ENV, "JULIA_TW_TRACE_COMPILE", "") == "1"
    knob && Base.cumulative_compile_timing(true)
    c0 = knob ? Base.cumulative_compile_time_ns() : (UInt64(0), UInt64(0))
    t0 = time()
    trace && ccall(:jl_force_trace_compile_timing_enable, Cvoid, ())
    # rule 10's pending list (the methods of declared functions defined while the module was open, the review of ne5, F6):
    # taken, and each judged as an entry of this check
    ms = bounds_entries(M)
    for m in TW._take_pending!(M)
        any(x -> x === m, ms) || push!(ms, m)
    end
    K = Kept()
    r = try
        TW._outside_the_image() do
            r = check_bounds(M; ms, keep = K)
            append!(r.surface, first(surface_faults(M, r)))
            r
        end
    finally
        trace && ccall(:jl_force_trace_compile_timing_disable, Cvoid, ())
    end
    t1 = time()
    TW._outside_the_image(() -> (keep_verdict!(M, r, K); TW._record_residuals!(M, net_residuals(r))))
    # a method defined after the module's end is checked by this engine (the definition hook, `_package_check_edit`)
    TW._outside_the_image(() -> record_reach!(M, r))
    lock(TW._RULE10_LOCK); try TW._PACKAGE_CHECKED[M] = true finally unlock(TW._RULE10_LOCK) end
    ccall(:jl_generating_output, Cint, ()) == 0 || drop_code!()
    if knob
        c1 = Base.cumulative_compile_time_ns()
        Base.cumulative_compile_timing(false)
        println(stderr, "[package check] ", M, ": ", length(r.verdicts), " methods in ", round(t1 - t0; digits = 2),
                " s, of which compiling ", round((c1[1] - c0[1]) / 1e9; digits = 2), " s (recompiling ",
                round((c1[2] - c0[2]) / 1e9; digits = 2), " s); the drop ", round(time() - t1; digits = 2), " s")
    end
    idle = last(assumed_places(r))
    isempty(idle) || @warn string(M, ": assumptions the check does not need (it settles the call): ", join(assumed_text.(idle), "; "))
    if passes(r)
        # full typing is settled here: the code of the module's methods asks nothing when it runs (compiler §2.7)
        ccall(:jl_set_module_checked, Cvoid, (Any,), M)
        ms = Method[]
        Base.visit(m -> (m isa Method && m.module === M && push!(ms, m); nothing), Core.methodtable)
        settle_methods!(M, r, ms)
        end_asking_code!(M)
        own, carried = given_of(r)
        all(iszero, own .+ carried) || @info string(M, ": fully typed", given_text(own, carried))
        return nothing
    end
    mode == 2 && throw(TW.PackageCheckError(r))
    @warn sprint(showerror, TW.PackageCheckError(r))
    return nothing
end

# A method `m` defined after the end of the checked module `M`, which changes the entries `again` (`_package_check_edit`):
# they are checked again in the new world. The owner's own edit is refused in enforce mode (the method
# goes); another module's method (a pirate, traits §12.2) is refused where its module is in
# `@enforce_fully_typed`, else reported to it.
function check_edit(M::Module, m::Method, again::Vector{Method}, mode::Int)
    root = TW._package_root(M)
    old = kept_of(root)
    # (an entry whose questions are all answered as they were is as it was: what the edit did not change is not read again)
    if old !== nothing
        kept = filter(e -> e.method !== m && any(x -> x === e.method, again), old.entries)
        ended, qs = ended_entries(old, kept)
        !isempty(ended) && TW._outside_the_image(() -> read_again!(root, old, ended, qs)) && empty!(ended)
        filter!(x -> !any(e -> e.method === x, kept) || any(e -> e.method === x, ended), again)
        RECHECKED[] += length(ended)
        isempty(again) && return nothing
    end
    K = Kept()
    r = TW._outside_the_image(() -> check_bounds(M; ms = again, root, keep = K, refusals = true))
    if passes(r) || !(mode == 2 && m.module === M && ccall(:jl_generating_output, Cint, ()) == 0)       # (refused, the method goes)
        old === nothing || (replace_entries!(old, K); settle!(root, old, holds(old)))
        empty!(DECIDED)
    end
    if passes(r)
        settle_methods!(M, r, Method[m])
        return nothing
    end
    if m.module !== M
        msg = string("the method ", m, " at ", m.file, ":", m.line, " (", m.module, "), defined after the end of ", M,
                     ", changes what ", M, "'s checked entries run (traits §14.3, §12.2): ", m.module, " answers for it, not ", M,
                     ":\n", sprint(showerror, TW.PackageCheckError(r)))
        TW._method_mode(m) == 2 && throw(TW.DeclarationError(msg))
        TW._runtime_site(() -> @warn msg maxlog = 1 _id = Symbol(msg))
        return nothing
    end
    if mode == 2
        ccall(:jl_generating_output, Cint, ()) == 0 && Base.delete_method(m)
        throw(TW.PackageCheckError(r))
    end
    TW._runtime_site(() -> @warn sprint(showerror, TW.PackageCheckError(r)))
    return nothing
end

include("rows.jl")
include("bounds_builds.jl")

end # module Bounds

using .Bounds: check_bounds, BoundsReport, BoundsVerdict, check_fully_typed, FullyTypedModuleReport, program_report, promised
export check_bounds, BoundsReport, program_report, promised
