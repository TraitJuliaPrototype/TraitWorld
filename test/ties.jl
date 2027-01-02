# A tie of two packages' methods, broken by whoever loads both (traits §12.2, rule 17): a method that takes only calls that
# were ambiguous is no pirate; one that takes any other call is judged as before. (Each module is a package of its own only
# at the top level of Main: modules inside one module count as one package.)
using TraitWorld, Test

Core.eval(Main, :(module TieCore
using TraitWorld
@enforce_fully_typed @trait_module            # its code is compiled by facts: a pirate that ends it is reported
export Mat, entry, mul, gram, size2, open2
@trait Mat begin
    entry(m::Mat)::Float64
end
@declare mul(a, b)::Float64
mul(a::Mat, b::Mat) = entry(a) * entry(b)
gram(a::Mat, b::Mat)::Float64 = mul(a, b) + 1.0
function size2 end
function open2 end
end))
Core.eval(Main, :(module TieShut               # (a tie of its own: a checked module is refused for it at its end, as gate n457 asks)
using TraitWorld
export shut
@owner_only shut
shut(::Int, ::Any)::Int = 1
shut(::Any, ::Int)::Int = 2
end))
# a package: a module at the top level of Main
package(name, body) = Core.eval(Main, Expr(:toplevel, Expr(:module, true, name, Expr(:block, :(using TraitWorld), :(using ..TieCore), :(import ..TieCore), body.args...))))
glue(name, body) = package(name, quote using ..TieDiag, ..TieSparse, ..TieX, ..TieY; @enforce_fully_typed @trait_module; $(body.args...) end)
function refused(name, body)
    try glue(name, body); nothing catch e; while e isa LoadError; e = e.error; end; e end
end
latest(f, args...) = Base.invokelatest(f, args...)
package(:TieDiag, quote
    export DiagA, DiagB
    struct DiagA; d::Float64; end; struct DiagB; d::Float64; end
    @implement Mat DiagA begin entry(m) = m.d end
    @implement Mat DiagB begin entry(m) = m.d end
    TieCore.mul(a::DiagA, b::Mat) = a.d * entry(b)
    TieCore.size2(a::DiagA, b::Mat) = 1
end)
package(:TieX, quote export Tx; @trait Tx; TieCore.open2(::Tx) = :x end)
package(:TieY, quote export Ty; @trait Ty; TieCore.open2(::Ty) = :y end)
rule17 = @test_logs (:warn, r"Any module that loads both may define that method") match_mode=:any package(:TieSparse, quote
    export SparseB, SparseC
    struct SparseB; nz::Float64; end; struct SparseC; nz::Float64; end
    @implement Mat SparseB begin entry(m) = m.nz end
    @implement Mat SparseC begin entry(m) = m.nz end
    TieCore.mul(a::Mat, b::SparseB) = b.nz * entry(a)
    TieCore.size2(a::Mat, b::Union{SparseB,SparseC}) = 2
end)
using Main.TieDiag, Main.TieSparse, Main.TieX, Main.TieY, Main.TieCore
Core.eval(Main.TieDiag, :(using ..TieSparse; TieCore.size2(a::DiagA, b::SparseC) = 12))       # an owner's narrower method, in the tie

@testset "the tie itself" begin
    g(a, b) = gram(a, b)
    @test_throws MethodError g(DiagA(2.0), SparseB(3.0))                                       # compiled with "ambiguous"
    n = length(TraitWorld.PIRATE_REPORTS)
    @test refused(:TieGlue1, :(begin TieCore.mul(a::DiagA, b::SparseB) = a.d * b.nz end)) === nothing
    @test latest(g, DiagA(2.0), SparseB(3.0)) == 7.0
    @test length(TraitWorld.PIRATE_REPORTS) == n
    # its own package writes it again; another package may not, for the call works now
    @test (Core.eval(Main.TieGlue1, :(TieCore.mul(a::DiagA, b::SparseB) = 10.0)); latest(g, DiagA(2.0), SparseB(3.0)) == 11.0)
    @test refused(:TieGlue2, :(begin TieCore.mul(a::DiagA, b::SparseB) = 0.0 end)) isa OwnershipError
end

@testset "any other call is judged as before" begin
    @test refused(:TieGlue3, :(begin TieCore.mul(a::Union{DiagA,DiagB}, b::SparseB) = 0.0 end)) isa OwnershipError   # wider by a call that works
    @test refused(:TieGlue4, :(begin TieCore.size2(a::DiagA, b::SparseC) = 0 end)) isa OwnershipError                # a call that works
    @test refused(:TieGlue5, :(begin TieCore.size2(a::DiagA, b::SparseB, c) = 0 end)) isa OwnershipError             # a call with no method
    @test refused(:TieGlue6, :(begin import ..TieShut; TieShut.shut(::Int, ::Int) = 0 end)) isa OwnershipError    # an owner-only function
    # a narrower method in the tie keeps its call
    @test refused(:TieGlue7, :(begin TieCore.size2(a::DiagA, b::Union{SparseB,SparseC}) = 3 end)) === nothing
    @test latest(size2, DiagA(1.0), SparseB(1.0)) == 3 && latest(size2, DiagA(1.0), SparseC(1.0)) == 12
end

@testset "a tie of two traits" begin
    @test refused(:TieGlue8, :(begin TieCore.open2(::Core.All{Tx,Ty}, ::Any) = 0 end)) isa OwnershipError
    @test refused(:TieGlue9, :(begin TieCore.open2(::Core.All{Tx,Ty}) = :both end)) === nothing
    package(:TieType, quote using ..TieX, ..TieY; export TieS; struct TieS end; @implement Tx TieS; @implement Ty TieS end)
    @test latest(open2, latest(Main.TieType.TieS)) === :both
end

@testset "strict mode" begin
    TraitWorld.strict!(true)
    try
        package(:TieD2, quote using ..TieSparse; export DiagC; struct DiagC; d::Float64; end
            @implement Mat DiagC begin entry(m) = m.d end; TieCore.mul(a::DiagC, b::Mat) = a.d * entry(b) end)
        g2(a, b) = gram(a, b)
        C = Main.TieD2.DiagC
        @test_throws MethodError latest(g2, latest(C, 2.0), SparseB(3.0))
        # a plain module: no scope refuses a pirate, strict mode does where it wins at a fact
        package(:TiePlain1, quote using ..TieD2, ..TieSparse; TieCore.mul(a::DiagC, b::SparseB) = 6.0 end)
        @test latest(g2, latest(C, 2.0), SparseB(3.0)) == 7.0
        @test_throws PirateError package(:TiePlain2, quote using ..TieD2, ..TieSparse; TieCore.mul(a::DiagC, b::SparseB) = 0.0 end)
    finally
        TraitWorld.strict!(false)
    end
end
