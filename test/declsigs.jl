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

## Base's declared signatures (traits §6.5, §10.4; the design's rules 21 and 22): `==` by two declared signatures, `Bool`
## at two `Base.Equatable`s and a `Base.BoolLike` otherwise; a type joins `Equatable` by its owner's membership, checked
## against the declarations that name the set
@static if isdefined(Base, :Equatable)
module DB
using TraitWorld
struct Money; cents::Int; end
Base.:(==)(a::Money, b::Money) = a.cents == b.cents
@implement Base.Equatable Money
struct Fuzzy; x::Float64; end
Base.:(==)(a::Fuzzy, b::Fuzzy) = isnan(a.x) ? missing : a.x == b.x
@trait Priced begin
    price(p::Priced)::Money
end
struct Item; m::Money; end
price(i::Item) = i.m
@implement Priced Item
@enforce_fully_typed same(a::Vector{Money}, i::Int) = a[i] == a[1] ? 1 : 0
@enforce_fully_typed eqany(a::Vector{Priced}, b::Vector{Priced}) = a[1] == b[1]
end
@testset "Base's declared signatures: ==, Equatable, BoolLike" begin
    @test Base.Equatable isa Type && Int <: Base.Equatable && Bool <: Base.BoolLike && Missing <: Base.BoolLike
    ds = declared_signatures(==)
    @test length(ds) == 2 && any(d -> d.rt === Bool, ds) && any(d -> d.rt === Base.BoolLike, ds)
    @test DB.Money <: Base.Equatable
    # a type whose == may return `missing` is no Equatable: refused at its membership, naming the method
    e = thrown(:(@implement Base.Equatable Fuzzy), DB)
    @test e isa ImplementError && occursin("outside Bool", sprint(showerror, e))
    @test !(DB.Fuzzy <: Base.Equatable)
    @test DB.same([DB.Money(1), DB.Money(1)], 2) == 1
    # a box of a trait that is no Equatable: `==` has the general declaration's result, `BoolLike`
    @test Base.infer_return_type(DB.eqany, (Vector{DB.Priced}, Vector{DB.Priced})) <: Base.BoolLike
end
end
