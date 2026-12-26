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

## Rule 10 at the check signature (traits §6.8, §14.1): a declared result that names a variable is judged for that
## variable, at the same stand-ins in the method and the declaration; a type test's branch at its narrowed stand-in; a
## fault at an erasing method's kept forms reported once, at the method as written
module DV
using TraitWorld
function vconv end; function vwrap end; function vpick end; function vapply end
@declare vconv(::Type{T}, x)::T where {T}
@declare vwrap(::Type{T}, x)::Vector{T} where {T}
@declare vpick(::Type{T}, x)::T where {T}
@declare vapply(f::Callable{Tuple{T}, S}, ::Type{S}, x::T)::S where {T, S}
end
module DW
using TraitWorld
import ..DV
struct Mine end
DV.vconv(::Type{T}, ::Mine) where {T} = 1                         # outside T but at T = Int
DV.vwrap(::Type{T}, ::Mine) where {T} = Any[1]                    # outside Vector{T} but at T = Any
struct Yours end
DV.vconv(::Type{T}, y::Yours) where {T} = convert(T, y)           # only raises at the stand-in, by a "no method": not within
DV.vpick(::Type{T}, ::Mine) where {T} = T <: Integer ? 1 : error("no")   # outside T where T is an Integer but Int
end
@testset "rule 10 at the check signature" begin
    r = check_declared(DW)
    bad = Dict(string(v.method.name, "/", nameof(v.method.sig.body.parameters[3])) => v for v in r.faults)
    @test r.within == 0 && length(r.faults) == 4
    @test bad["vconv/Mine"].kind === :disjoint && bad["vwrap/Mine"].kind === :disjoint &&
          bad["vpick/Mine"].kind === :disjoint
    # `Union{}` at the stand-in is within only where it raises on purpose (traits §6.8)
    engine = isdefined(TraitWorld, :Bounds) && TraitWorld.Bounds.use_bounds()        # (not settled there: `Any`; and it names no branch)
    @test bad["vconv/Yours"].kind === (engine ? :wider : :vacuous)
    bad = Dict(string(v.method.name) => v for v in r.faults if v.kind === :disjoint)
    msg = TraitWorld._verdict_message(bad["vconv"])
    @test occursin("returns Int64, outside T", msg)
    engine || @test occursin("where T is a subtype of Integer", TraitWorld._verdict_message(bad["vpick"]))
    Core.eval(DV, :(vapply(f::Callable{Tuple{T}, S}, ::Type{S}, x::T) where {T, S} = 1))   # outside S, at each kept form
    r = check_declared(DV)
    @test length(r.faults) == 1 && r.faults[1].kind === :disjoint
    m = TraitWorld._verdict_message(r.faults[1])
    @test occursin(r"vapply\(f::(Core\.)?Callable\{Tuple\{T\}, S\}", m) && occursin("outside S", m)
end
