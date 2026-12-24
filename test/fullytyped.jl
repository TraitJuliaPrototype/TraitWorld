# Concreteness and fully typed mode (traits §14; compiler §2.7; W-114): the report `fully_typed` with
# root causes through layers; `@enforce_fully_typed` and `@warn_not_fully_typed` on a method and on a
# trait module; a trait's and a method's concrete parts.
using TraitWorld, Test

struct Holder
    data::AbstractVector                       # the root cause below
end
sink(x) = x
total(h::Holder) = sum(sink, h.data)           # a call at an abstract type
twice(x::Int) = 2x
nested(h::Holder) = deeper(h)
deeper(h::Holder) = first(h.data) + 1          # a run-time site one layer down
getdata(h::Holder) = h.data

@trait Lengthy begin
    llen(x::Lengthy)::Int
end
struct Rope; n::Int; end
llen(r::Rope) = r.n
@implement Lengthy Rope
usesop(xs::Vector{Lengthy}) = llen(xs[1]) + 1      # an operation on a value known by its trait: declared
describe1(x::Lengthy) = llen(x) > 1 ? "long" : "short"
passes(xs::Vector{Lengthy}) = describe1(xs[1])     # a value known by its trait passed to a method at the trait
@enforce_fully_typed epasses(xs::Vector{Lengthy}) = describe1(xs[1])
# an operation at an element of `Vector{Any}`: a build branches over its methods, so the mode raises nothing (traits §14)
@enforce_fully_typed eany(xs::Vector{Any}) = llen(xs[1])
# a call on an operation's result of an abstract type, at a box: the result is the root cause (traits §14)
@trait Datum begin
    ddata(d::Datum)::AbstractVector
end
struct DVec; v::Vector{Float64}; end
ddata(d::DVec) = d.v
@implement Datum DVec
@enforce_fully_typed dsum(d::Datum) = sum(ddata(d))

@enforce_fully_typed etotal(h::Holder) = sum(sink, h.data)
@enforce_fully_typed etwice(x::Int) = 2x
@enforce_fully_typed eabs(h::Holder) = h.data
@enforce_concrete_only result cabs(h::Holder) = h.data
@enforce_concrete_only result cabs2(x::Int) = 2x
@warn_not_fully_typed wtotal(h::Holder) = sum(sink, h.data)

module Strict
using TraitWorld
@enforce_fully_typed @trait_module
import ..Holder
mtotal(h::Holder) = sum(h.data)
mgood(x::Int) = x + 1
end

@trait KVec{T} begin
    @enforce_concrete_only T Self
    T = eltype(Self)
    klen(v::KVec)::Int
end
klen(v::Vector) = length(v)

@trait Soft{T} begin
    @warn_on_abstract T
    T = eltype(Self)
    slen(v::Soft)::Int
end
slen(v::Vector) = length(v)

@enforce_concrete_only T firstof(v::Vector{T}) where {T} = v[1]
@warn_on_abstract T wfirstof(v::Vector{T}) where {T} = v[1]

# a trait whose members are compiled once in a session: a build compiles for the type where the call knows it
module OnceLib
using TraitWorld
@trait_module
@trait Model begin
    @default_dynamic
    rate(m::Model, u::Float64)::Float64
end
struct Kept{K}; k::K; end
# the trait's default as generated methods (W-151): a plain member is boxed by the forwarder
inner(m::Model, u::Float64) = Kept(m)
outer(m::Model, u::Float64) = inner(m, u)            # passes the kept form on
withkw(m::Model, u::Float64; scale = 1.0) = Kept(m)  # a keyword method: its forwarder passes the keywords on
end
struct Decay; k::Float64; end
OnceLib.rate(d::Decay, u::Float64) = -d.k * u
@implement OnceLib.Model Decay
const DECAY = Decay(1.0)
once_outer() = OnceLib.outer(DECAY, 1.0)
once_kw() = OnceLib.withkw(DECAY, 1.0; scale = 2.0)

@testset "fully typed mode" begin
    # a trait with a `Dynamic` default: in a session its methods are compiled once, and a call that passes
    # the argument on is made when it runs; a build compiles for the type the call knows (compiler §7.6)
    @test once_outer() isa OnceLib.Kept{Dynamic{OnceLib.Model}}            # the box, by the forwarder
    @test once_kw() isa OnceLib.Kept{Dynamic{OnceLib.Model}}
    @test isfullytyped(fully_typed(once_outer, ())) && isfullytyped(fully_typed(once_kw, ()))
    r = fully_typed(total, (Holder,))
    @test !isfullytyped(r)
    s = sprint(show, MIME"text/plain"(), r)
    @test occursin("`h.data` is an `AbstractVector`: field `data` of `Holder` is declared so", s)
    @test isfullytyped(fully_typed(twice, (Int,)))
    # through a layer: the site in the callee, its cause there
    r2 = fully_typed(nested, (Holder,))
    @test !isfullytyped(r2) && any(x -> x.code.def.name === :deeper, r2.sites)
    # an abstract result: its cause
    r3 = fully_typed(getdata, (Holder,))
    @test isfullytyped(r3) && occursin("field `data`", join(r3.result_cause))
    # operations on a value known by its trait count as declared
    @test isfullytyped(fully_typed(usesop, (Vector{Lengthy},)))
    # fully typed is exactly what a closed build compiles (traits §14, §16): a value known by its trait
    # passed to a method at the trait is resolved by the members, as the build resolves it
    @test isfullytyped(fully_typed(passes, (Vector{Lengthy},)))
    @test epasses(Lengthy[Rope(3)]) == "long"       # the mode raises only where a build would refuse
    @test eany(Any[Rope(3)]) == 3 && eany(Any[Dynamic{Lengthy}(Rope(2))]) == 2
    @test dsum(DVec([1.0, 2.0])) == 3.0              # at a member the result is the member's
    e = try dsum(Dynamic{Datum}(DVec([1.0]))) catch e; e end
    @test e isa NotFullyTypedError
    m = sprint(showerror, e)
    @test occursin("`ddata(d)` is an `AbstractVector`", m) && !occursin("Tuple{", m)   # a call, not the tuple type

    h = Holder([1, 2])
    @test_throws NotFullyTypedError etotal(h)
    @test etwice(3) == 6
    @test eabs(h) == [1, 2]                          # a result of an abstract type is no fault of the mode
    @test_throws AbstractTypeError cabs(h)           # a method that asks for a concrete result
    @test cabs2(3) == 6
    e = try etotal(h) catch e; e end
    @test occursin("field `data` of `Holder`", sprint(showerror, e))
    @test (@test_logs (:warn, r"@warn_not_fully_typed") wtotal(h)) == 3
    @test (@test_logs wtotal(h)) == 3                          # once per signature

    # the module's option
    @test_throws NotFullyTypedError Strict.mtotal(h)
    @test Strict.mgood(1) == 2
end

@testset "concrete parts" begin
    @test_throws ImplementError @eval @implement KVec Vector{Any}
    @eval @implement KVec Vector{Float64}
    @test klen([1.0]) == 1
    # Self is the forwarding field's type where the member forwards (traits §4.4)
    @eval struct LooseBox; data::AbstractVector{Float64}; end
    @eval struct TightBox; data::Vector{Float64}; end
    e = try @eval(@implement KVec LooseBox by data); nothing catch err; err end
    @test e isa ImplementError && occursin("Self is AbstractVector{Float64}", sprint(showerror, e))
    @eval @implement KVec TightBox by data
    @test klen(TightBox([1.0, 2.0])) == 2
    @test_logs (:warn, r"not concrete") @eval @implement Soft Vector{Any}
    @test firstof([1.0]) == 1.0
    @test_throws TraitUseError firstof(Any[1])
    @test (@test_logs (:warn, r"not concrete") wfirstof(Any[1])) == 1
    @test (@test_logs wfirstof(Any[2])) == 2                    # once per method and type
    @test TraitWorld.is_concrete_part(Vector{Union{Int, Missing}})
    @test !TraitWorld.is_concrete_part(Dict{String, Any})
    @test TraitWorld.is_concrete_part(Vector{Dynamic{Lengthy}})
    @test TraitWorld.is_concrete_part(Vector{Lengthy})            # a trait as a parameter's value
end

# A record built in a trait module from a value the code does not know (a field typed `Any`; an operation's result
# declared `::Any`): the record's constructor at that argument is no fact signature (facts §3: an abstract argument
# type, at a function that is not owner-only), so a session leaves the call to run time and its result is `Any`
# (facts §4.2); a declared result narrows it. The front ends of the ODE and the nonlinear solve are of this shape
# (open issue 250).
module FRec
using TraitWorld
@trait_module
export Rec, Prob, front, front_declared
struct Rec{T}; u::Vector{T}; sys::Any; end
struct Prob; sys::Any; end
withsys(u::Vector{T}, @nospecialize(sys)) where {T} = Rec{T}(u, sys)
withsys_declared(u::Vector{T}, @nospecialize(sys)) where {T} = Rec{T}(u, sys)::Rec{T}
front(u::Vector{Float64}, p::Prob) = withsys(u, p.sys)
front_declared(u::Vector{Float64}, p::Prob) = withsys_declared(u, p.sys)
end
@testset "a record built from a value the code does not know" begin
    @test Base.infer_return_type(FRec.front, (Vector{Float64}, FRec.Prob)) === Any
    @test Base.infer_return_type(FRec.front_declared, (Vector{Float64}, FRec.Prob)) === FRec.Rec{Float64}
    @test FRec.front([1.0], FRec.Prob(:s)) isa FRec.Rec{Float64}
    @test !Core.Compiler.is_fact_sig(Tuple{Type{FRec.Rec{Float64}}, Vector{Float64}, Any})
end

# Concreteness for a module (traits §14, T-101): `@enforce_concrete_only @trait_module` makes each trait the module
# declares ask for concrete parts, as a trait's `@enforce_concrete_only` without names does; a trait that names its
# own keeps them
module MConc
using TraitWorld
@enforce_concrete_only @trait_module
@trait MCVec{T} begin
    T = eltype(Self)
    mclen(v::MCVec)::Int
end
mclen(v::Vector) = length(v)
@trait MCOwn{T} begin
    @warn_on_abstract T
    T = eltype(Self)
    molen(v::MCOwn)::Int
end
molen(v::Vector) = length(v)
end
@testset "concreteness for a module" begin
    @test_throws ImplementError Core.eval(MConc, :(@implement MCVec Vector{Any}))
    Core.eval(MConc, :(@implement MCVec Vector{Float64}))
    @test Base.invokelatest(<:, Vector{Float64}, MConc.MCVec)
    @test_logs (:warn,) match_mode = :any Core.eval(MConc, :(@implement MCOwn Vector{Any}))   # its own: a warning
end

# The report lists apart the calls a build resolves and a session leaves to run time (traits §14, T-122), and the
# calls that select a pirate's method (facts §11.3's lint)
# (two packages of their own: at Main's top level, as the strict tests declare theirs)
let q = quote
        module PirOwner
        pf(x) = 0
        end
        module PirOther
        import ..PirOwner
        PirOwner.pf(x::Int) = 1    # neither the function's owner nor the type's: a pirate
        end
    end
    Core.eval(Main, Expr(:toplevel, q.args...))
end
usespf(x::Int) = Main.PirOwner.pf(x)
@testset "the report: session-only calls, pirates" begin
    r = fully_typed(eany, (Vector{Any},))         # an operation at a value typed Any: a build branches, a session dispatches
    @test isfullytyped(r) && !isfullytyped(r; session = true) && length(r.session_sites) == 1
    @test occursin("dispatched when it runs in a session", sprint(show, MIME"text/plain"(), r))
    @test isfullytyped(fully_typed(usesop, (Vector{Lengthy},)); session = true)
    rp = fully_typed(usespf, (Int,))
    @test isfullytyped(rp; session = true) && length(rp.pirates) == 1
    @test occursin("pirate's method", sprint(show, MIME"text/plain"(), rp))
    @test isempty(fully_typed(twice, (Int,)).pirates)
    @test length(verify_main(usespf, (Int,)).pirates) == 1
end

# A call in the latest world is the call in a closed build (compiler §7.6, C-103), as the build script's rebinding of
# `Base.invokelatest` makes it: the check agrees, and a session leaves it to run time (traits §14, T-109 (1))
latestcall(x::Int) = Base.invokelatest(twice, x)
@testset "a call in the latest world" begin
    r = fully_typed(latestcall, (Int,))
    @test isfullytyped(r) && !isfullytyped(r; session = true)
end

# The build script's settings of functions (`max_args`) are read and applied for the check's duration, then restored
# (traits §16, T-109 (1))
@testset "the build's settings, for the check" begin
    if !isempty(TraitWorld.build_base_report().files)
        st = TraitWorld._BUILD_BASE_STATE
        @test count(s -> s.field === :max_args, st.settings) == 11
        tn = typeof(println).name
        before = getfield(tn, :max_args, :monotonic)
        during = TraitWorld._with_build_settings(() -> getfield(tn, :max_args, :monotonic))
        @test during == Int32(10) && getfield(tn, :max_args, :monotonic) == before
    end
end

# A recursion cycle through plain code: the plain member passes a value typed `Any` to a function with one method that
# specializes, and adds the fully typed member's result. A build resolves the cycle: a call at an abstract type that one
# method takes runs that method, compiled at the call's own types (compiler §7.6). So the code is fully typed when closed
# and the mode does not raise; the report lists apart the calls the session's code leaves to run time, read from the
# record of that code (traits §14, T-100's cycle part). `f`, by facts, and the plain `g` are inferred as one cycle, so
# `f`'s call of `g` is typed (compiler §2.4), and one call is left: `g`'s of `hh`, at a value it knows only as `Any`.
module CyclePlain71
const P = parentmodule(@__MODULE__)
@noinline hh(x) = x
g(v::Vector{Any}, n::Int) = n <= 0 ? 0 : hh(v[1])::Int + P.CycleTyped71.f(v, n - 1)
end
module CycleTyped71
using TraitWorld
import ..CyclePlain71
@enforce_fully_typed f(v::Vector{Any}, n::Int) = n <= 0 ? 0 : CyclePlain71.g(v, n - 1)
end
@testset "a recursion cycle through plain code" begin
    @test CycleTyped71.f(Any[1], 3) == 1
    r = fully_typed(CycleTyped71.f, (Vector{Any}, Int))
    @test isfullytyped(r) && !isfullytyped(r; session = true)
    @test Base.return_types(CycleTyped71.f, (Vector{Any}, Int)) == Any[Int]
    # the session's one site is `g`'s own call at a value typed `Any`, found through `f`'s settled call of `g`
    s = only(r.session_sites)
    @test s.kind === :dispatch && s.code.def === only(methods(CyclePlain71.g)) && endswith(s.call, "CyclePlain71.hh(::Any)")
    @test !any(c -> occursin("of a value of type Module", c), s.cause)
end

# The record's query cut at its bound says so, with the records it did not read; the verdict stays the build's (open
# issue 259). The query follows only the calls below which a fault lies: two records down here
walkleaf1(x::Int) = x + 1
walkleaf2(x::Int) = x * 2
walkroot(x::Int) = walkleaf1(x) + walkleaf2(x)
qleaf(x::Int) = Any[x][1] + 1
qmid(x::Int) = qleaf(x) * 2
qroot(x::Int) = qmid(x) + 1
@testset "the record's query cut at its bound" begin
    q = TraitWorld._record_sites(Tuple{typeof(qroot), Int}, Base.get_world_counter(); bound = 1)
    @test !q.complete && q.unread >= 1
    q = TraitWorld._record_sites(Tuple{typeof(qroot), Int}, Base.get_world_counter())
    @test q.complete && any(s -> s.code.def.name === :qmid, q.sites)
    r = fully_typed(walkroot, (Int,))
    @test isfullytyped(r) && r.complete && r.unread == 0
end

# The closed check kept per entry between calls: an edit of a function the entry calls, or of the entry itself, is
# seen by the next call, with the same kept check (open issue 258)
keptleaf(x::Int) = x + 1
keptroot(x::Int) = keptleaf(x) * 2
@testset "the closed check kept between calls" begin
    @test isfullytyped(fully_typed(keptroot, (Int,)))
    n = length(TraitWorld._CHECKS_KEPT)
    @eval keptleaf(x::Int) = Any[x][1] + 1
    @test !isfullytyped(fully_typed(keptroot, (Int,)))
    @eval keptroot(x::Int) = keptleaf(x) * 3
    @test !isfullytyped(fully_typed(keptroot, (Int,)))
    @eval keptleaf(x::Int) = x + 2
    @test isfullytyped(fully_typed(keptroot, (Int,)))
    @test length(TraitWorld._CHECKS_KEPT) == n
end

# A call no method takes at the types it knows is a fault of its own kind, "no method" (traits §14): code that can
# only raise `MethodError` there is not fully typed. A union's rest and a raise on purpose are none
nomethod_int(x::Int) = x + "a"
nomethod_rest(x::Int) = (i = findfirst(==(x), [1, 2, 3]); i + 1)
nomethod_throw(x::Int) = x > 0 ? x : throw(ArgumentError("negative"))
@testset "a call no method takes" begin
    r = fully_typed(nomethod_int, (Int,))
    @test !isfullytyped(r) && isempty(r.sites) && length(r.nomethods) == 1
    @test occursin("+", r.nomethods[1].call) && occursin("String", r.nomethods[1].call)
    @test occursin("no method", sprint(show, MIME"text/plain"(), r))
    @test isfullytyped(fully_typed(nomethod_rest, (Int,)))
    @test isfullytyped(fully_typed(nomethod_throw, (Int,)))
end

# A call that raises at the types and constants it is given, and that can return at others its method takes, is refused in the
# program's own code (traits §14), with what it raises; a raise on purpose, and one that the function catches, are none
struct RaisingPoint
    x::Int
    y::Int
end
raising_need(x::Int) = x > 0 ? x : throw(ArgumentError("a positive number"))
raising_end(code) = code == 0 ? "ok" : exit(code)
@testset "a call that can only raise" begin
    for (f, text) in ((() -> RaisingPoint(1, 2).z, "`RaisingPoint(1, 2).z` raises FieldError: type RaisingPoint has no field `z`"),
                      (() -> raising_need(-1), "`raising_need(-1)` raises ArgumentError: a positive number"),
                      (() -> sqrt(-1.0), "`sqrt(-1.0)` raises DomainError with -1.0"), (() -> (1, 2)[3], "raises BoundsError"))
        r = fully_typed(f, ())
        @test !isfullytyped(r) && length(r.raising) == 1 && isempty(r.sites) && occursin(text, sprint(show, MIME"text/plain"(), r))
    end
    for f in (() -> error("todo"), () -> nomethod_throw(1), () -> raising_end(2), () -> (try raising_need(-1) catch; 0 end), () -> [1, 2][3])
        @test isfullytyped(fully_typed(f, ()))
    end
    @test fully_typed(x -> x > 0 ? raising_need(-1) : x, (Int,)).raising[1].call == "raising_need(-1)"
end

# A package's check (traits §14): a trait with no member yet passes no code vacuously. An operation's call at it is
# typed by its declared result, and the code after it is checked; a program's check takes the call as raising
@trait Unmet begin
    unmetval(x::Unmet)::Float64
end
unmet_hole(v) = Base.inferencebarrier(v) + 1
unmet_use(x::Unmet) = unmet_hole(unmetval(x))
unmet_ok(x::Unmet) = unmetval(x) + 1.0
@testset "a package's check at a trait with no member" begin
    r = fully_typed(unmet_use, (Dynamic{Unmet},); package = true)
    @test !isfullytyped(r) && r.package && any(s -> occursin("+", s.call), r.sites)
    @test !any(s -> occursin("unmetval", s.call), r.sites)
    @test isfullytyped(fully_typed(unmet_ok, (Dynamic{Unmet},); package = true))
    @test isfullytyped(fully_typed(unmet_use, (Dynamic{Unmet},)))
end
