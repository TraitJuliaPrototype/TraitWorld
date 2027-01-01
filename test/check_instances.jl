# A member's check as instances of its calls (traits §5.10; W-190's R0 and R1): each checked call keeps a check
# instance under the owner `:member_check`, whose edge is the serving instance; Julia ends it at every change of what
# serves the call, and the library judges the call again. A definition found after it changes a checked call's result
# outside the declared one is deleted and refused; a membership is taken back; a deletion warns.
using TraitWorld, Test

function thrown(ex)
    try
        Core.eval(@__MODULE__, ex)
        return nothing
    catch e
        while e isa LoadError; e = e.error; end
        return e
    end
end
latest(f, args...) = Base.invokelatest(f, args...)
checkci(sig) = TraitWorld._valid_check_instance(sig, Base.get_world_counter())

@trait Sz begin
    sz(x::Sz)::Int
end

# A1: a method below the serving method's body
struct S1 end
helper1(x) = 1
sz(s::S1) = helper1(s)
@implement Sz S1

@testset "the check instance of a checked call" begin
    ci = checkci(Tuple{typeof(sz), S1})
    @test ci isa Core.CodeInstance && ci.owner === :member_check && ci.rettype === Int
    @test latest(sz, S1()) === 1                          # it never runs: the call runs the method's own code
end

@testset "a method below the body: found after its definition" begin
    e = thrown(:(helper1(::S1) = "one"))
    @test e isa ImplementError
    @test occursin("found after its definition", sprint(showerror, e))
    @test latest(sz, S1()) === 1                          # the refused method does not exist
    @test thrown(:(helper1(::S1) = 2)) === nothing         # within the declared result
    @test latest(sz, S1()) === 2
end

# the two-line order: a helper below the body that calls a function with no method yet (a name not yet defined is a
# global the call reads, typed `Any`: refused at once)
function helper2 end
struct S2 end
inner2(x) = 1
sz(s::S2) = inner2(s)
@implement Sz S2
@testset "the two-line order" begin
    @test thrown(:(inner2(s::S2) = helper2(s))) === nothing     # a call with no method infers Union{}: within
    @test thrown(:(helper2(x) = "two")) isa ImplementError      # it now changes the call: found, refused
    @test_throws MethodError latest(sz, S2())                   # helper2 does not exist
end

# A2: an abstract call whose one match does not cover it
abstract type AF end
struct F1 <: AF end
struct F2 <: AF end
struct S3; x::AF; end
h3(::F1) = 1
sz(s::S3) = h3(s.x)
@implement Sz S3
@testset "an abstract call: a method that covers it" begin
    @test thrown(:(h3(::AF) = "s")) === nothing             # an Int at an F1 still: not proved, and no fault (compiler §7.1)
    @test thrown(:(h3(::F1) = "s")) isa ImplementError      # never an Int: found through the abstract call, refused
    @test thrown(:(h3(::F2) = 2)) === nothing
end

# a more specific method of the operation, and the serving method deleted with a wider method behind it
struct S4 end
sz(x) = "any"
sz(s::S4) = 1
@implement Sz S4
@testset "the serving method deleted: warned" begin
    m = which(sz, (S4,))
    @test_logs (:warn, r"deletion") match_mode=:any Base.delete_method(m)
    @test latest(sz, S4()) == "any"
end

# a later membership that makes a method at another trait serve the call (A6)
@trait Lab
h6(x) = 1
h6(x::Lab) = "lab"
struct S6 end
sz(s::S6) = h6(s)
@implement Sz S6
@testset "a later membership: taken back" begin
    @test thrown(:(@implement Lab S6)) isa ImplementError
    @test !(S6 <: Lab)
    @test latest(sz, S6()) === 1
end

# a supertrait's operation at a member of the subtrait (S0), through its check instance
@trait SzSup begin
    supsz(x::SzSup)::Int
end
@trait SzSub <: SzSup
struct S7 end
helper7(x) = 1
supsz(s::S7) = helper7(s)
@implement SzSub S7
@testset "a supertrait's operation, below the body" begin
    @test thrown(:(helper7(::S7) = "x")) isa ImplementError
    @test latest(supsz, S7()) === 1
end

# inside a trait module: the method's own policy (facts)
module TM
using TraitWorld
@trait_module
import ..Sz, ..sz
struct S8 end
helper8(x) = 1
public helper8                      # others may add methods: the test's own method is no pirate
TraitWorld.@implement Sz S8 begin
    sz(s::S8) = helper8(s)
end
end
@testset "inside a trait module" begin
    @test thrown(:(TM.helper8(::TM.S8) = "x")) isa ImplementError
    @test latest(sz, TM.S8()) === 1
end
