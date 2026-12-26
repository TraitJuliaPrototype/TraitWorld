# **At types it knows, a check asks a call what a build asks of it** (part of the module `Bounds`). A verdict types the calls an entry makes into
# other owners' code; whether that code dispatches at run time (finding 567), or calls what no method takes, no result says. So each such call
# is asked as a build asks it: the closed check from it alone, with the build's replacements of Base. A no is the entry's fault, in a session as
# while an image is written. The answers are kept with the world's verdicts: a call is asked once in a world.

"A call that no method takes: its signature, how certain it is (`certain`), and the method and line that make it."
const NoneTakes = Tuple{Any,Symbol,String}
"What a build says of a call of another owner's code: `:builds` with 0 errors, `:fails`, or `:unbacked` (only a program's types say)."
struct Answer
    state::Symbol
    why::String                             # the first call that does not build, and its place; or why only a program can say
    none::Vector{NoneTakes}                 # the calls in its code that no method takes
end
Answer(state::Symbol, why) = Answer(state, why, NoneTakes[])
# The question, for the calls of one check: one state of the closed check for them all, for they reach the same code of Julia's
mutable struct Asking
    C::WorldTables
    world::UInt
    base::Any
    keep::Any
    used::Bool                              # it has answered: a yes holds with the members counted before it, a no is asked again without them
end
Asking(world::UInt, base) = Asking(cache_of(world), world, base, nothing, false)
const ASKED = Ref(0)                        # the closed checks run, in the process
end_asking!(A::Asking) = (A.keep === nothing || TW._in_compiler(CC.closed_drop!, A.world, A.keep, A.world); A.keep = nothing; A.used = false; nothing)

# the calls at one type per argument that a call at unions makes; `nothing`: more than 16, or a type that is not one
# (no comprehension over the types, and no `[c; u]`: each is compiled again for every type)
function concrete_calls(@nospecialize(sig))
    sig isa DataType || return nothing
    out = Any[Any[]]
    for p in sig.parameters
        p isa Core.TypeofVararg && return nothing
        us = Base.uniontypes(p)
        length(out) * length(us) > 16 && return nothing
        next = Any[]
        for c in out, u in us; push!(next, push!(copy(c::Vector{Any}), u)); end
        out = next
    end
    for i in eachindex(out)
        out[i] = Tuple{(out[i]::Vector{Any})...}
        Base.isdispatchtuple(out[i]) || return nothing
    end
    return out
end

function answer!(A::Asking, @nospecialize(sig))
    return get!(A.C.ahead, sig) do
        CC.has_standin(sig) && return Answer(:unbacked, "at a type the entry leaves open")
        names_box(sig) && return Answer(:unbacked, "at a value known only by its trait")
        # (at a type that is not concrete, `Any` in most: the method that covers it, at that type, as a build compiles it)
        none, worst = NoneTakes[], Answer(:builds, "")
        for c in something(concrete_calls(sig), Any[sig])
            a = ask_build(A, c)
            append!(none, a.none)
            a.state === :fails && return a
            a.state === :builds || (worst = a)
        end
        return Answer(worst.state, worst.why, none)
    end::Answer
end

# the closed check from one call, its method the one a build runs (its replacement of Base's where it has one)
function ask_build(A::Asking, @nospecialize(sig))
    world, base = A.world, A.base
    mm = base === nothing ? nothing : first(CC._findsup(sig, base, world))
    mm === nothing && (mm = first(CC._findsup(sig, nothing, world)))
    mm === nothing && return Answer(:unbacked, "no one method takes it", taken_by_none(sig) ? NoneTakes[(sig, :ends, "")] : NoneTakes[])
    ASKED[] += 1
    # (a program's build knows the errors it can raise, compiler §7.6, and Base's replacements for a build rest on that)
    if A.keep === nothing
        A.keep = TW._empty_program_check(base, world)
        # (no report is made of it: as a build, it records no call; the record's own test reads them, `JULIA_RECORD_SHADOW`)
        CC.record_shadow_path() === nothing && (A.keep.mode = CC.CompileMode(A.keep.mode; record = :none))
    end
    mi = CC.specialize_method(mm::Core.MethodMatch)
    errors, parents = try
        TW._with_build_settings(() -> TW._in_compiler(Core.kwcall, world, (; keep = A.keep), CC.closed_check, Any[mi], world, base))
    catch e
        end_asking!(A)
        return Answer(:fails, string("the closed check raised ", first(sprint(showerror, e), 200)))
    end
    V = CC.TrimVerifier
    # what a build accepts: a call that only raises, a call no method takes (it raises as a session does), a member's result it asserts
    i = findfirst(((warn, e),) -> !(warn || e isa V.DeclaredWider || e isa V.NoMethod), errors)
    if i !== nothing && A.used
        end_asking!(A)
        return ask_build(A, sig)
    end
    A.used = true
    i === nothing || return Answer(:fails, failing_call(errors[i].second, parents))
    none = NoneTakes[(Tuple{e.types...}, certain(e), frame_place(V.verify_create_stackframes(e.site.codeinst, e.site.stmtidx, parents))) for (_, e) in errors if e isa V.NoMethod]
    sets = sets_read(A.keep, mi, world)
    return isempty(sets) ? Answer(:builds, "", none) : Answer(:unbacked, string("it splits over the members of ", join(sets, ", ")), none)
end
# the sets whose members the code of a call reads (no trait's: any program's errors print)
function sets_read(keep::CC.ClosedCheck, mi::Core.MethodInstance, world::UInt)
    read = keep.tables.members_read
    isempty(read) && return String[]
    sets = String[]
    for ci in TW._reached_codes(keep, mi, world)
        r = get(read, CC.get_ci_mi(ci), nothing)
        r === nothing && continue
        for X in keys(r); X === Exception || X === AbstractString || X === CC.ClosedRaised || push!(sets, string(X)); end
    end
    return sort!(unique!(sets))
end
frame_place(fs) = isempty(fs) ? "" : string(" in ", fs[1].func, " at ", fs[1].file, ":", fs[1].line)
function failing_call(@nospecialize(e), parents)
    V = CC.TrimVerifier
    e isa V.CallMissing || return first(sprint(show, e), 300)
    call = replace(sprint(io -> V.verify_print_stmt(io, e.codeinfo, e.sptypes, e.stmtidx)), r"\s+" => " ")
    fs = V.verify_create_stackframes(e.codeinst, e.stmtidx, parents)
    return string(first(call, 200), frame_place(fs))
end
# How certain a call that no method takes is to raise: `:checked`, in the code of a package whose check passed, which found the call served at the
# bound or named it; `:ends`, every run of the frame that makes it ends there; `:maybe`, it may stand on a branch that no run takes (finding 362)
function certain(e)
    m = e.owner
    m isa Method && !is_julias(m.module) && passed(m.module) && return :checked
    V, ci, i = CC.TrimVerifier, e.site.codeinst, e.site.stmtidx
    cx = V.NoMethodContext(Any[], false, false, IdDict{Core.CodeInstance,Core.CodeInfo}(ci => e.site.codeinfo),
                           IdDict{Core.CodeInstance,Vector{Any}}(), IdDict{Core.CodeInstance,Vector{Vector{V.LineInfoNode}}}())
    ats = V.verify_all_scopes(cx, ci)[i]
    d = something(findlast(s -> V.verify_scope_method(s.method) !== nothing, ats), 1)
    ends = d == 1 ? ci.rettype === Union{} : V.verify_call_only_raises(cx, ci, i, d - 1, V.verify_scope_method(ats[d].method))
    return ends ? :ends : :maybe
end

# The calls into other owners' code an entry that passes makes, each with its row: its obligations, the declared and the library's functions
# it calls at types it knows whose method is not the package's own (a declaration types the call and says nothing of a
# build), and the calls its check left at an open value (rule 14's residuals), which no check at its types can answer.
# A call in Julia's own code, read at an open value, is not among them: it may stand on a branch that no type takes there, and the call that is read
# says what the pass is given. A declared call at an open value, or at one known by its trait, is none either: a method of the value's type answers it, an entry of its own
# package or Julia's, where a program names the type.
function calls_out(v::BoundsVerdict, world::UInt)
    root = TW._package_root(v.method.module)
    out = Pair{Any,CallRow}[]; open = IdSet{Any}(); had = IdSet{Any}()
    # (a store into a field by its name runs that field's conversion, a row of its own, `asks!`: the store's code at its types has every field's)
    named = Set{Tuple{Method,Int}}((r.method, r.pc) for r in v.record if r.kind === :store)
    stores = filter(r -> r.sig <: Tuple && callee_type(r.sig) === typeof(setproperty!), v.record)
    foreach(r -> (r.method, r.pc) in named && all(q -> q.sig !== r.sig || (q.method, q.pc) in named, stores) && push!(had, r.sig), stores)
    add(@nospecialize(s), r) = s in had || (push!(had, s); push!(out, s => r))
    for r in v.record
        is_julias(r.method.module) && continue
        if r.kind === :residual || r.kind === :assumed || r.kind === :obligation || r.kind === :store
            add(r.sig, r)
        elseif r.kind === :declared || r.kind === :library || r.kind === :own
            F = (Base.unwrap_unionall(r.sig)::DataType).parameters[1]
            if CC.has_standin(r.sig) || names_box(r.sig) || TW._names_set(r.sig)
                (r.kind === :declared || TW._is_operation_fn(F)) && push!(open, F)
                continue
            end
            r.kind === :own && continue             # (read in this check, or an entry with a row of its own)
            mm = first(CC._findsup(r.sig, nothing, world))
            mm === nothing || within((mm::Core.MethodMatch).method.module, root) || add(r.sig, r)
        end
    end
    foreach(o -> is_julias(o.caller.module) || add(o.sig, CallRow(o.caller, 0, :obligation, o.sig)), v.obligations)
    return out, length(open)
end
# the calls an entry makes, each with its answer
function asked_calls(A::Asking, v::BoundsVerdict)
    out, n = calls_out(v, A.world)
    # An entry whose own types are known is what a build compiles: where a call alone does not build, at its types, the entry whole may, which knows
    # more of the value (a constant, what a constructor there put in a field). A call at a type that is not concrete may be made at a value the entry
    # caught, which a build knows to be one of the errors the program raises (compiler §7.6): there the entry is asked first
    # (a value at an intersection that no box is a member of, `All{Function, Callable{A, S}}`, is known by its trait as a box's is)
    by_trait = names_box(v.sig) || any(is_all, (Base.unwrap_unionall(v.sig)::DataType).parameters)
    one = by_trait ? all(p -> Base.isdispatchelem(p) || is_all(p), (Base.unwrap_unionall(v.sig)::DataType).parameters) : Base.isdispatchtuple(v.sig)
    known = one && !by_trait
    whole = Ref{Any}(missing)
    function at(@nospecialize(s))
        wide = one && !Base.isdispatchtuple(s) && concrete_calls(s) === nothing && !CC.has_standin(s) && !names_box(s)
        wide || (a = answer!(A, s); known && a.state === :fails || return a)
        whole[] === missing && (whole[] = by_trait ? Answer(:unbacked, "at a value known only by its trait") : answer!(A, v.sig))
        w = whole[]::Answer
        return w.state === :fails ? answer!(A, s) : Answer(w.state, w.why, wide ? NoneTakes[] : w.none)
    end
    return Any[(s, at(s), r) for (s, r) in out], n
end
row_line(r::CallRow) = r.pc == 0 ? Int(r.method.line) : line_of(r.method, r.pc)
function line_of(m::Method, pc::Int)
    isdefined(m, :source) || return Int(m.line)
    n = Base.IRShow.buildLineInfoNode((CC._uncompressed_ir(m)::Core.CodeInfo).debuginfo, nothing, pc)
    return isempty(n) ? Int(m.line) : Int(n[1].line)
end
# The entry's verdict with what a build says of its calls. A call that no method takes is a fault where it is certain and names a type that is not
# Julia's; at Julia's types alone Julia's code raises as it does in a session (finding 362), but in another checked package's code called at
# those very types (`isless` of two `Nothing` at a `Vector{Nothing}`). One that is not certain is named (`:lacks`).
function settle_builds!(A::Asking, st::State, v::BoundsVerdict)
    v.verdict === :pass || return v
    asked, _ = asked_calls(A, v)
    for (s, a, r) in asked
        F = callee_type(s)
        at(kind, owner, what) = BoundsFault(kind, what, owner, r.method.file, row_line(r))
        a.state === :fails && push!(v.faults, at(:dispatch, fn_module(F), Msg(CallText(s), " does not build: ", a.why)))
        # (what the answer rests on is what the session's own code of the call rests on)
        mm = CC.has_standin(s) ? nothing : first(CC._findsup(s, nothing, A.world))
        beyond = mm !== nothing && !is_julias((mm::Core.MethodMatch).method.module) && !of_library(mm.method)
        beyond && (ci = own_policy_code(mm, A.world)) isa Core.CodeInstance && push!(v.rests, ci)
        ls = Tuple{Any,Bool}[]
        for (c, how) in a.none
            sure = how !== :maybe
            how === :checked || (names_open(st, c, true) && (!all_julias(c) || (sure && beyond && of_call(s, c)))) || continue
            add_lack!(ls, c, sure)
        end
        isempty(ls) && continue
        kind, what = lacks_text(F, ls)
        push!(kind === :lacks ? v.residuals : v.faults, at(kind, fn_module(F), what))
        kind === :lacks && push!(v.record, CallRow(r.method, r.pc, :lacks, F))
    end
    isempty(v.faults) && return v
    return BoundsVerdict(v.method, v.sig, :refused, unique(v.faults), v.residuals, v.obligations, v.record, v.rt, v.read, v.rests)
end

# The faults of the entry `m` at types that are all known: what a build of it there refuses, and a call no method takes where it is certain and
# the package's to answer for, or at a type that is not Julia's (as `settle_builds!` reads an entry's calls)
function known_faults(m::Method, @nospecialize(sig))
    A = Asking(Base.get_world_counter(), TW._build_base())
    a = try (names_box(sig) ? ask_build(A, sig) : answer!(A, sig)) finally end_asking!(A) end
    at(kind, what) = BoundsFault(kind, what, m.module, m.file, Int(m.line))
    fs = BoundsFault[at(:nomethod, Msg("no method takes ", CallText(c), where_)) for (c, how, where_) in a.none if how === :checked || how === :ends && !all_julias(c)]
    a.state === :fails && push!(fs, at(:dispatch, Msg("it does not build: ", a.why)))
    return unique!(fs)
end

"An entry's verdict and what a build of it rests on: `state` is `:builds` or `:unbacked` of an entry that passes, else the verdict."
struct AheadEntry
    verdict::BoundsVerdict
    state::Symbol
    asked::Vector{Pair{Any,Answer}}   # each distinct call on another owner's code: its signature and the answer
    by_members::Int                   # the operations and declared functions it calls at a value it leaves open: the
                                      # member's method answers for itself, in a row of its package's or, Julia's, in none
end
"""
    FullyTypedModuleReport

What [`check_fully_typed`](@ref) returns: the module, its fully typed mode (`:off`, `:warn`, `:enforce`), its check (`check`: a verdict per entry,
each with its faults and with what it rests on, and the faults of the module's surface, rules 5, 6, 8 and 12), each entry with whether it builds
ahead (`entries`), and the methods exempt from rule 5 (Julia's untyped default constructors, checked at their callers; a method whose result
is what a function given to it returns).
"""
struct FullyTypedModuleReport
    mod::Module
    mode::Symbol
    check::BoundsReport
    entries::Vector{AheadEntry}
    exempt::Vector{String}
    asked::Int                # the closed checks run for it (the calls not asked before in this world)
end
TW.isfullytyped(r::FullyTypedModuleReport) = passes(r.check)
function ahead_entry(A::Asking, v::BoundsVerdict)
    v.verdict === :pass || return AheadEntry(v, v.verdict, Pair{Any,Answer}[], 0)
    asked, n = asked_calls(A, v)
    return AheadEntry(v, any(x -> x[2].state === :unbacked, asked) ? :unbacked : :builds, Pair{Any,Answer}[Pair{Any,Answer}(s, a) for (s, a, _) in asked], n)
end

"""
    check_fully_typed(M::Module; ms) -> FullyTypedModuleReport

The check of a fully typed module, as a report: it refuses nothing. For any module, a plain one too.
- **Rule 5:** each method of a function or type the package owns and exports or declares `public` lies in a declared
  signature: by `@declare`, a trait's contract, its struct's definition (the typed default constructor), or the
  implicit form (a written result over a rule 6 signature). Julia's untyped default constructor is exempt, and checked
  at its callers. The fix-it proposes a declaration for each that has none (`propose_declaration`).
- **Rule 6:** each declared signature of the package's functions, and each public method with a written result, is
  built from concrete types, traits, types with a contract and `where` variables (`is_declared_type`).
- **Rule 7:** each entry (the public methods, the methods of other packages' functions; `ms`: these) checked at its check signature (`check_bounds`).
- **Rule 8:** the fields of the exported types, and of the package's types their fields hold, follow rule 6.
- **Rule 12:** a module in a fully typed mode runs under `no_pirates`.

A pass says what it rests on: the assumptions (`@assume`), and the calls whose types the check read from Julia's code, which declares nothing
there. An entry that passes builds ahead (`:builds`) where every call it makes into other owners' code builds with 0 errors; it is `:unbacked`
where a call is at a type the entry leaves open, or over a trait's members, which only a program's build answers. An entry is not asked for the
entries it calls, which have their own row.
"""
function check_fully_typed(M::Module; ms::Vector{Method} = bounds_entries(M))
    n0 = ASKED[]
    r = check_bounds(M; ms)
    fs, exempt = surface_faults(M, r)
    append!(r.surface, fs)
    A = Asking(Base.get_world_counter(), TW._build_base())
    es = try AheadEntry[ahead_entry(A, v) for v in r.verdicts] finally end_asking!(A) end
    return FullyTypedModuleReport(M, (:off, :warn, :enforce)[TW._module_mode(M) + 1], r, es, exempt, ASKED[] - n0)
end

# The calls in the checked packages' code among the methods `ms` whose types their packages' checks read from Julia's code (rule 14's residuals),
# each its method and statement, and whether that code calls what some type under the bound has no method for: what a program's pass is given
function read_calls(ms::IdSet{Method})
    out = Dict{Tuple{Method,Int},Bool}()
    for P in unique!(Any[TW._package_root(m.module) for m in ms])
        K = is_julias(P) ? nothing : kept_of(P)
        K === nothing && continue
        for e in K.entries, (m, pc, l) in e.open
            m in ms && (out[(m, pc)] = l | get(out, (m, pc), false))
        end
    end
    return sort!(Any[(m, pc, l) for ((m, pc), l) in out]; by = x -> (string(x[1].file), line_of(x[1], x[2]), x[2]))
end
read_place((m, pc, l)) = string(m.name, " (", basename(string(m.file)), ":", line_of(m, pc), l ? "; it calls what some type has no method for)" : ")")
function show_reads(io::IO, xs)
    isempty(xs) || print(io, "\n  read from Julia's code, which declares nothing there: ", join((read_place(x) for x in first(xs, 6)), ", "),
                         length(xs) > 6 ? string(", and ", length(xs) - 6, " more") : "")
end

const AHEAD_STATES = (:builds => "passes and builds",
                      :unbacked => "passes, rests on what only a program's build answers", :notyet => "not yet", :refused => "refused")
# why an entry's state is what it is, in one line
function ahead_reason(e::AheadEntry)
    e.state === :builds && return ""
    if e.state === :notyet || e.state === :refused
        fs = e.verdict.faults
        f = fs[something(findfirst(x -> e.state === :refused || x.kind === :notyet, fs), 1)]
        return string(f.kind === :notyet ? "" : string(f.kind, ": "), f.what, " (", basename(string(f.file)), ":", f.line, ")")
    end
    ps = filter(p -> p.second.state === e.state, e.asked)
    sig, a = first(ps)
    more = length(ps) == 1 ? "" : string("; and ", length(ps) - 1, " more")
    return string(TW._callform(sig), ": ", a.why, more)
end
entry_name(m::Method) = string(m.name, " at ", basename(string(m.file)), ":", m.line)

function show_states(io::IO, es)
    for (s, text) in AHEAD_STATES
        xs = filter(e -> e.state === s, es)
        isempty(xs) && continue
        print(io, "\n  ", length(xs), " ", text)
        if s === :builds
            n = count(e -> e.by_members > 0, xs)
            n == 0 || print(io, " (", n, " of them call an operation or a declared function at an open value: the member's method answers for itself)")
            continue
        end
        for e in xs
            print(io, "\n    ", entry_name(e.verdict.method), "\n      ", first(replace(ahead_reason(e), r"\s+" => " "), 400))
        end
    end
end
function Base.show(io::IO, m::MIME"text/plain", r::FullyTypedModuleReport)
    print(io, "check_fully_typed, mode ", r.mode, ": ")
    show(io, m, r.check)
    show_reads(io, open_calls(r.check.verdicts, TW._package_root(r.mod)))
    show_states(io, filter(e -> e.verdict.verdict === :pass, r.entries))
    isempty(r.exempt) || print(io, "\n  exempt from rule 5, checked at their callers: ", join(r.exempt, "; "))
end

# --- a program ----------------------------------------------------------------------------------------------------------

"""
`program_report(main, argtypes)`: what a program's build rests on. `check`: its own closed check (`fully_typed`), which
alone decides whether it builds. `entries`: the entries of the checked modules it reaches, each with its verdict.
`unchecked`: the modules it reaches with no check, and the number of their methods.
"""
struct ProgramReport
    check::TW.FullyTypedReport
    entries::Vector{AheadEntry}
    unchecked::Vector{Pair{Module,Int}}
end
"""
    promised(r::ProgramReport) -> Bool

Whether the packages' checks promise what the program's build found: its own code is fully typed, every package it
reaches is checked, and every entry it reaches passes and builds. Where it is false, the program may still build: its
own check says so (`isfullytyped(r.check)`), at its types only.
"""
promised(r::ProgramReport) = TW.isfullytyped(r.check) && isempty(r.unchecked) && all(e -> e.state === :builds, r.entries)

# an entry read at several signatures (a keyword method): one row, at the worst of its states
function worst_entries(es::Vector{AheadEntry})
    rank(s) = findfirst(==(s), (:builds, :unbacked, :notyet, :refused))
    best = IdDict{Method,AheadEntry}(); order = Method[]
    for e in es
        m = e.verdict.method
        old = get(best, m, nothing)
        old === nothing && push!(order, m)
        (old === nothing || rank(e.state) > rank(old.state)) && (best[m] = e)
    end
    return AheadEntry[best[m] for m in order]
end

"""
    program_report(main, argtypes; modules = Module[]) -> ProgramReport

The program's own closed check, and beside it the entries of the checked modules its build infers, each with its verdict
(`check_fully_typed`). A module is checked where it is in a fully typed mode (`@warn_not_fully_typed`, `@enforce_fully_typed`);
`modules` names others to check for this report. The two are independent: 0 errors come from the program's check alone, and say nothing of the packages'
entries at other types.
"""
function program_report(@nospecialize(main), @nospecialize(argtypes::Tuple); modules::Vector{Module} = Module[])
    sig = Base.signature_type(main, argtypes)
    check = TW.fully_typed_by_type(sig)
    world = Base.get_world_counter()
    ms = Base._methods_by_ftype(sig, 1, world)
    (ms isa Vector && length(ms) == 1) || throw(ArgumentError(string(TW._callform(sig), " selects no one method")))
    reached = IdSet{Method}()
    for ci in TW._reached_codes(TW._LAST_ANSWER[]::CC.ClosedCheck, CC.specialize_method(ms[1]::Core.MethodMatch), world)
        m = CC.get_ci_mi(ci).def
        m isa Method && push!(reached, m)
    end
    mods = Module[]; plain = IdDict{Module,Int}()
    program = TW._package_root(Base.unwrap_unionall(sig).parameters[1].name.module)
    for m in reached
        M = m.module
        is_julias(M) && continue
        if TW._module_mode(M) != 0 || any(x -> x === M, modules)
            any(x -> x === M, mods) || push!(mods, M)
        else
            TW._package_root(M) === program || (plain[M] = get(plain, M, 0) + 1)
        end
    end
    sort!(mods; by = string)
    es = AheadEntry[]; seen = IdSet{Method}()
    for M in mods
        # (a module's whole check: an entry's verdict is read among its module's entries)
        for e in worst_entries(check_fully_typed(M).entries)
            m = e.verdict.method
            (m in reached && !(m in seen)) || continue
            push!(seen, m); push!(es, e)
        end
    end
    return ProgramReport(check, es, sort!(collect(Pair{Module,Int}, plain); by = p -> (-p.second, string(p.first))))
end
function Base.show(io::IO, ::MIME"text/plain", r::ProgramReport)
    n = length(r.check.refusals)
    print(io, "program_report: ", TW._callform(r.check.sig), "\n  its own check, at its types: ", n, " error", n == 1 ? "" : "s")
    print(io, "\n  ", length(r.entries), " entries of checked modules reached:")
    show_states(io, r.entries)
    for (P, k) in r.unchecked
        print(io, "\n  ", P, ": no check; ", k, " methods reached")
    end
    b = count(e -> e.state === :builds, r.entries)
    print(io, promised(r) ? "\n  the packages' checks promise a build with 0 errors" :
              string("\n  the packages' checks do not promise this build: ", b, " of ", length(r.entries),
                     " entries pass and build; the errors above are the program's own check's, at its types only"))
end
