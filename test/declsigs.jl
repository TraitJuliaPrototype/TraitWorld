# Declared signatures (traits §6.5, §6.8; compiler §6.8): the declaration and its nesting, a method checked against it
# by its definer's mode, the fully typed caller typed by it, `check_declared`, the implicit form.
using TraitWorld, Test

function thrown(ex, mod)
    try
        Core.eval(mod, ex)
        return nothing
    catch e
        while e isa LoadError; e = e.error; end
        return e
    end
end
latest(f, args...) = Base.invokelatest(f, args...)

module DQ
using TraitWorld
@trait DShape begin
    darea(s::DShape)::Float64
end
@trait DEq
@declare dname(s::DShape)::String
@declare deq(a::A, b::B)::Bool where {A <: DEq, B <: DEq}
@declare deq(a, b)::Union{Bool, Missing}
deq(a, b) = missing
end

module DM
using TraitWorld
@enforce_fully_typed @trait_module
import ..DQ
struct S1; a::Float64; end
DQ.darea(s::S1) = s.a
@implement DQ.DShape S1
struct S2; a::Float64; end
DQ.darea(s::S2) = s.a
@implement DQ.DShape S2
DQ.dname(s::S1) = "one"
end

module DP
using TraitWorld
import ..DQ
struct T1; a::Float64; end
DQ.darea(s::T1) = s.a
DQ.dname(s::T1) = 1
@implement DQ.DShape T1
end

module DC
using TraitWorld
import ..DQ
@enforce_fully_typed use(v::Vector{DQ.DShape}) = DQ.dname(v[1])
plain(v::Vector{DQ.DShape}) = DQ.dname(v[1])
end

@testset "declared signatures" begin
    @test length(declared_signatures(DQ.deq)) == 2
    @test thrown(:(@declare deq(a::DEq, b::Int)::Int), DQ) isa DeclarationError
    @test thrown(:(@declare dname(s::DShape)::Symbol), DQ) isa DeclarationError
    @test thrown(:(DQ.dname(s::S2) = 2), DM) isa DeclarationError
    @test latest(DQ.dname, DP.T1(1.0)) == 1
    @test latest(Base.return_types, DC.use, (Vector{DQ.DShape},)) == [String]
    # plain code reads no declaration: plain inference, over the methods it can list
    @test latest(Base.return_types, DC.plain, (Vector{DQ.DShape},)) != [String]
    @test latest(DC.use, DQ.DShape[DM.S1(1.0)]) == "one"
    e = try latest(DC.use, DQ.DShape[DP.T1(1.0)]); nothing catch err; err end
    @test e isa TypeError && e.func === :declared
    r = check_declared(DP)
    @test length(r.faults) == 1 && r.faults[1].kind === :disjoint
    @test isempty(check_declared(DM).faults)
end
