# Whether a passed entry builds ahead (move 5, stage 1; part of the module `Bounds`). A verdict types the calls an entry
# makes into other owners' code and does not say whether that code dispatches at run time (finding 567). Here each such
# call at concrete types is asked as a build asks it: the closed check from it alone. The answers are kept with the world's
# verdicts, so each call is asked once in a world.
#
# They are asked in a session, never while an image is written: the answer needs the build's replacements of Base's
# methods, which no process that writes an image reads (`_build_base`). So an image keeps the verdict and not the answer.

"Whether another owner's code called at `sig` builds with 0 errors: `:builds`, `:fails`, or `:unbacked` (only a program's types say)."
struct Answer
    state::Symbol
    why::String               # the first call that does not build, and its place; or why only a program can say
end
"An entry's verdict and what a build of it rests on: `state` is `:builds`, `:fails` or `:unbacked` of an entry that passes, else the verdict."
struct AheadEntry
    verdict::BoundsVerdict
    state::Symbol
    asked::Vector{Pair{Any,Answer}}   # each distinct call on another owner's code: its signature and the answer
    by_members::Int                   # the operations and declared functions it calls at a value it leaves open: the
                                      # member's method answers for itself, in a row of its package's or, Julia's, in none
end
"`builds_ahead(M)`: each entry of `M`, its verdict, and for one that passes whether it builds ahead."
struct AheadReport
    mod::Module
    entries::Vector{AheadEntry}
    check_seconds::Float64
    ask_seconds::Float64
    asked::Int                # the closed checks run for it (the calls not asked before in this world)
end

const ASKED = Ref(0)

# the calls at one type per argument that a call at unions makes; `nothing`: more than 16, or a type that is not one
function concrete_calls(@nospecialize(sig))
    sig isa DataType || return nothing
    out = Any[Any[]]
    for p in sig.parameters
        p isa Core.TypeofVararg && return nothing
        us = Base.uniontypes(p)
        length(out) * length(us) > 16 && return nothing
        out = Any[Any[c; u] for c in out for u in us]
    end
    sigs = Any[Tuple{c...} for c in out]
    return all(Base.isdispatchtuple, sigs) ? sigs : nothing
end

function answer!(C::WorldTables, @nospecialize(sig), world::UInt, base)
    return get!(C.ahead, sig) do
        CC.has_standin(sig) && return Answer(:unbacked, "at a type the entry leaves open")
        names_box(sig) && return Answer(:unbacked, "at a value known only by its trait")
        # (at a type that is not concrete, `Any` in most: the method that covers it, at that type, as a build compiles it)
        for c in something(concrete_calls(sig), Any[sig])
            a = ask_build(c, world, base)
            a.state === :builds || return a
        end
        return Answer(:builds, "")
    end::Answer
end

# the closed check from one call, its method the one a build runs (its replacement of Base's where it has one)
function ask_build(@nospecialize(sig), world::UInt, base)
    mm = base === nothing ? nothing : first(CC._findsup(sig, base, world))
    mm === nothing && (mm = first(CC._findsup(sig, nothing, world)))
    mm === nothing && return Answer(:unbacked, "no one method takes it")      # (the check's own fault where none does)
    ASKED[] += 1
    # (a program's build knows the errors it can raise, compiler §7.6, and Base's replacements for a build rest on that)
    keep = CC.ClosedCheck(base)
    CC.closed_errors!(keep.tables)
    errors, parents, members, _ = try
        TW._with_build_settings(() -> CC.closed_check(Any[CC.specialize_method(mm::Core.MethodMatch)], world, base; keep))
    catch e
        return Answer(:fails, string("the closed check raised ", first(sprint(showerror, e), 200)))
    finally
        CC.closed_drop!(keep, world)
    end
    filter!(p -> !(p.first in (Exception, AbstractString, CC.ClosedRaised)), members)      # no trait's: any program's errors print
    V = CC.TrimVerifier
    for (warn, e) in errors
        # what a build accepts: a call that only raises, a call no method takes (it raises as a session does), a member's
        # result it asserts
        (warn || e isa V.DeclaredWider || e isa V.NoMethod) && continue
        return Answer(:fails, failing_call(e, parents))
    end
    isempty(members) || return Answer(:unbacked, string("it splits over the members of ", join(sort!([string(p.first) for p in members]), ", ")))
    return Answer(:builds, "")
end
function failing_call(@nospecialize(e), parents)
    V = CC.TrimVerifier
    e isa V.CallMissing || return first(sprint(show, e), 300)
    call = replace(sprint(io -> V.verify_print_stmt(io, e.codeinfo, e.sptypes, e.stmtidx)), r"\s+" => " ")
    fs = V.verify_create_stackframes(e.codeinst, e.stmtidx, parents)
    return string(first(call, 200), isempty(fs) ? "" : string(" in ", fs[1].func, " at ", fs[1].file, ":", fs[1].line))
end

# The calls into other owners' code an entry that passes makes: its obligations, the declared and the library's functions
# it calls at types it knows whose method is not the package's own (a declaration types the call and says nothing of a
# build), and the calls its check left at an open value (rule 14's residuals), which no check at its types can answer.
# A declared call at an open value, or at one known by its trait, is not among them: a method of the value's type answers it, an entry of its own
# package or Julia's, where a program names the type.
function calls_out(v::BoundsVerdict, world::UInt)
    root = TW._package_root(v.method.module)
    out = Any[]; open = IdSet{Any}()
    add(@nospecialize(s)) = any(x -> x === s, out) || push!(out, s)
    foreach(o -> add(o.sig), v.obligations)
    for r in v.record
        if r.kind === :residual || r.kind === :assumed
            add(r.sig)
        elseif r.kind === :declared || r.kind === :library || r.kind === :own
            F = (Base.unwrap_unionall(r.sig)::DataType).parameters[1]
            if CC.has_standin(r.sig) || names_box(r.sig) || TW._names_set(r.sig)
                (r.kind === :declared || TW._is_operation_fn(F)) && push!(open, F)
                continue
            end
            r.kind === :own && continue             # (read in this check, or an entry with a row of its own)
            mm = first(CC._findsup(r.sig, nothing, world))
            mm === nothing || within((mm::Core.MethodMatch).method.module, root) || add(r.sig)
        end
    end
    return out, length(open)
end

function ahead_entry(C::WorldTables, v::BoundsVerdict, world::UInt, base)
    v.verdict === :pass || return AheadEntry(v, v.verdict, Pair{Any,Answer}[], 0)
    out, n = calls_out(v, world)
    asked = Pair{Any,Answer}[Pair{Any,Answer}(s, answer!(C, s, world, base)) for s in out]
    # a call at a type that is not concrete may be made at a value the entry caught, which a build knows to be one of the
    # errors the program raises (compiler §7.6): the call alone cannot say that, the entry whole does
    if Base.isdispatchtuple(v.sig) && any(p -> p.second.state === :fails && !Base.isdispatchtuple(p.first), asked)
        whole = answer!(C, v.sig, world, base)
        whole.state === :fails ||
            (asked = Pair{Any,Answer}[p.second.state === :fails && !Base.isdispatchtuple(p.first) ? Pair{Any,Answer}(p.first, whole) : p for p in asked])
    end
    has(s) = any(p -> p.second.state === s, asked)
    return AheadEntry(v, has(:fails) ? :fails : has(:unbacked) ? :unbacked : :builds, asked, n)
end

"""
    builds_ahead(M::Module) -> AheadReport

The bounds check of `M`'s entries (`check_bounds`), and for each entry that passes whether it builds ahead: every call it
makes into other owners' code at types it knows is asked as a build of its own. `:builds`: all of them build with 0
errors, and none is left to a program. `:fails`: one does not, named with the call that a build refuses; the entry still
passes, and runs in a session. `:unbacked`: a call at a type the entry leaves open, or over a trait's members: only a
program's build answers it. An entry is not asked for the entries it calls, which have their own row.
"""
function builds_ahead(M::Module; ms::Vector{Method} = bounds_entries(M))
    r = check_bounds(M; ms)
    t0 = time(); n0 = ASKED[]
    base = TW._build_base()
    world = Base.get_world_counter()
    C = cache_of(world)
    es = AheadEntry[ahead_entry(C, v, world, base) for v in r.verdicts]
    return AheadReport(M, es, r.seconds, time() - t0, ASKED[] - n0)
end

const AHEAD_STATES = (:builds => "passes and builds", :fails => "passes, does not build ahead",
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
    return string(TW._callform(sig), e.state === :fails ? " does not build: " : ": ", a.why, more)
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
function Base.show(io::IO, ::MIME"text/plain", r::AheadReport)
    print(io, "builds_ahead: ", r.mod, ", ", length(r.entries), " entries")
    show_states(io, r.entries)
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
    rank(s) = findfirst(==(s), (:builds, :unbacked, :fails, :notyet, :refused))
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
(`builds_ahead`). A module is checked where it is in a fully typed mode (`@warn_not_fully_typed`, `@enforce_fully_typed`);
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
        for e in worst_entries(builds_ahead(M).entries)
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

function sole_test(M::Module, r)
    ts = Float64[]
    say(x...) = open(io -> println(io, "SOLE ", x...), ENV["SOLE_TEST"], "a")
    for (n, base) in (("laid", TW._laid_base()), ("none", nothing))
        world = Base.get_world_counter(); C = WorldTables(); t0 = time(); n0 = ASKED[]
        for v in r.verdicts
            e = ahead_entry(C, v, world, base)
            say(n, "|", M, "|", entry_name(v.method), "|", e.state, "|", first(replace(ahead_reason(e), r"\\s+" => " "), 300))
        end
        say(n, " time|", M, "|", round(time() - t0; digits = 2), " s, asked ", ASKED[] - n0, ", check ", round(r.seconds; digits = 2))
    end
end
