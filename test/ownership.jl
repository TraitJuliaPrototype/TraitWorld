# Ownership and pirates (traits §12.1, §12.2; W-114): a membership is declared by the trait's owner or
# the type's owner, or by a joint owner either names; a scope that declares `no_pirates` refuses a
# pirate at its definition. Each module directly under `Main` is an owner of its own.
using TraitWorld, Test

@eval Main module OwnTrait
using TraitWorld
@trait Greets begin
    greet(x::Greets)::String
end
end
@eval Main module OwnType
using TraitWorld
@joint_owners OwnJoint
struct P end
struct Q end
end
@eval Main module OwnThird
using TraitWorld
import ..OwnTrait, ..OwnType
OwnTrait.greet(::OwnType.P) = "hi"
end
@eval Main module OwnJoint
using TraitWorld
import ..OwnTrait, ..OwnType
OwnTrait.greet(::OwnType.Q) = "hello"
end
@eval Main module PirateScope
using TraitWorld
@trait_module
struct Mine end
end

@testset "ownership" begin
    @test TraitWorld.owner(Main.OwnType) === Main.OwnType
    @test TraitWorld.owner(Base) === :Julia && TraitWorld.owner(TraitWorld.CC) === :Julia
    # a third package's membership of a foreign trait for a foreign type is a pirate's (traits §12.1,
    # §12.2), and behaves as a pirate's method: refused in a scope that declares no_pirates, followed with
    # a warning elsewhere (under strict mode too, where it changes no code compiled by facts: test/strict.jl)
    @test_throws OwnershipError Core.eval(Main.PirateScope, :(@implement Main.OwnTrait.Greets Main.OwnType.P))
    @test !Base.invokelatest(<:, Main.OwnType.P, Main.OwnTrait.Greets)
    @test_logs (:warn, r"a pirate's membership") Core.eval(Main.OwnThird, :(@implement OwnTrait.Greets OwnType.P))
    @test Base.invokelatest(<:, Main.OwnType.P, Main.OwnTrait.Greets)
    # the type's owner may
    Core.eval(Main.OwnType, :(import ..OwnTrait; @implement OwnTrait.Greets P))
    @test Main.OwnType.P() isa Main.OwnTrait.Greets
    # a joint owner the type's owner names may
    Core.eval(Main.OwnJoint, :(@implement OwnTrait.Greets OwnType.Q))
    @test Main.OwnType.Q() isa Main.OwnTrait.Greets
end

@testset "pirates" begin
    # refused at the definition in a scope that declares no_pirates; the method does not exist
    n = length(methods(length))
    @test_throws OwnershipError Core.eval(Main.PirateScope, :(Base.length(x::Int) = 1))
    @test length(methods(length)) == n
    # a Union with an own type is no way around it
    @test_throws OwnershipError Core.eval(Main.PirateScope, :(Base.length(x::Union{Mine, Int}) = 1))
    # an own type's method is no pirate
    Core.eval(Main.PirateScope, :(Base.length(::Mine) = 7))
    @test length(Main.PirateScope.Mine()) == 7
    @test !TraitWorld.owned_method(which(Main.OwnTrait.greet, (Main.OwnType.P,)))
    # `Core.implements` holds the runtime's methods, one per membership (W-141): a program defines none,
    # and declares nothing by trying
    @test_throws ErrorException Core.eval(Main.PirateScope,
        :(Core.implements(::Type{$(Main.OwnTrait.Greets)}, ::Type{Rational{Int}}) = nothing))
    @test !(Rational{Int} <: Main.OwnTrait.Greets)
end

# A type value `Type{S}` is owned as `S` is (traits §12.1): the module that defines a type declares its type value a
# member of a foreign trait over type values, with the trait's operations in a block
@eval Main module OwnValueTrait
using TraitWorld
@trait Kind begin
    kindname(T::Kind)::Symbol
end
end
@eval Main module OwnValueType
using TraitWorld
struct Cell end
end
@testset "a type value is owned as its type" begin
    Core.eval(Main.OwnValueType, :(@implement Main.OwnValueTrait.Kind Type{Cell} begin
        kindname(T) = :Cell
    end))
    @test Main.OwnValueType.Cell isa Main.OwnValueTrait.Kind
    @test Main.OwnValueTrait.kindname(Main.OwnValueType.Cell) === :Cell
    # a third module owns neither the trait nor the type value's type
    @test_throws OwnershipError Core.eval(Main.OwnThird, :(@implement Main.OwnValueTrait.Kind Type{Int8} begin
        kindname(T) = :Int8
    end))
end

# A declaration makes a pair (member, set) for the set written and for each set it joins; each pair is declared by the
# owner of its member or of its set, or holds already (traits §12.1; the Fable review of the architecture §4.1, probe 1)
@eval Main module PairOwner
using TraitWorld
@trait OldY
d(::OldY) = :set
d(::Any) = 0
struct Owned end
end
@eval Main module PairSub
using TraitWorld
import ..PairOwner
@trait N <: PairOwner.OldY
struct Mine end
end
@eval Main module PairSubStrict
using TraitWorld
import ..PairOwner
@trait_module
@trait NS <: PairOwner.OldY
end
@eval Main module PairMember
using TraitWorld
@trait Y
struct MY end
end
@testset "a pair through a set the trait joins" begin
    # owning only the subtrait, a declaration for a foreign type makes the foreign pair (Int8, OldY): a pirate's
    @test_logs (:warn, r"makes Int8 a member of Main.PairOwner.OldY .*a pirate's membership") Core.eval(Main.PairSub, :(@implement N Int8))
    @test Base.invokelatest(<:, Int8, Main.PairOwner.OldY)
    # refused in a scope that declares no_pirates (a trait module's default)
    @test_throws OwnershipError Core.eval(Main.PairSubStrict, :(@implement NS Int16))
    @test !Base.invokelatest(<:, Int16, Main.PairOwner.OldY)
    # the member's owner makes every pair of its own type
    @test_logs Core.eval(Main.PairSub, :(@implement N Mine))
    @test Base.invokelatest(<:, Main.PairSub.Mine, Main.PairOwner.OldY)
    # a pair that holds already is made by no one: Owned joins OldY by its owner first
    Core.eval(Main.PairOwner, :(@implement OldY Owned))
    @test_logs Core.eval(Main.PairSub, :(@implement N Main.PairOwner.Owned))
    # a trait declared a member brings its members: (Int64, OldY) by PairMember, which owns neither; its own MY is its own
    Core.eval(Main.PairMember, :(@implement Y MY; @implement Y Int64))
    @test_logs (:warn, r"makes Int64 a member of Main.PairOwner.OldY") match_mode = :any Core.eval(Main.PairMember, :(import ..PairOwner; @implement PairOwner.OldY Y))
    @test Base.invokelatest(<:, Main.PairMember.MY, Main.PairOwner.OldY)
    @test TraitWorld._pirate_joined_pairs(Main.PairSub, Main.PairSub.N, Int32) == [(Int32, Main.PairOwner.OldY)]
end

# the pairs at the instance, a trait's members by its entries, holding by the declarer's dependencies (the Opus review of
# FT-A1, H1 to H3)
@eval Main module PairAbs
abstract type AbsZ end
struct CZ end
struct FamZ{T} end
struct FZ <: AbsZ end
struct C2 end
struct C3 end
end
@eval Main module PairZ
using TraitWorld
import ..PairAbs
@trait Z
@trait Z2 <: Z
end
@eval Main module PairIA
using TraitWorld
@trait OldI{K} begin
    @input K
end
end
@eval Main module PairIB
using TraitWorld
import ..PairIA
@trait NI{K} <: PairIA.OldI{K} begin
    @input K
end
end
@eval Main module PairNames
using TraitWorld
import ..PairOwner
@trait NN{K} begin
    @input K
end
end
@eval Main module PairThird
using TraitWorld
import ..PairOwner
@trait N3 <: PairOwner.OldY
end
@testset "the pairs at the instance, a trait's members, holding by dependencies" begin
    # H1: a trait declared a member brings each member by its entries: a subtrait's, a family, a closed abstract type
    # (the members' types are a third module's, so that no other file's types change)
    Core.eval(Main.PairZ, :(@implement Z2 PairAbs.CZ; @implement Z PairAbs.FamZ{T} where {T}; @implement Z PairAbs.AbsZ))
    jp = TraitWorld._pirate_joined_pairs(Main.PairZ, Main.PairOwner.OldY, Main.PairZ.Z)
    ms = Any[p[1] for p in jp]
    @test any(M -> M === Main.PairAbs.CZ, ms)
    @test any(M -> M == (Main.PairAbs.FamZ{T} where T), ms)
    @test any(M -> M === Main.PairAbs.AbsZ, ms)
    @test all(p -> p[2] === Main.PairOwner.OldY, jp)
    @test !any(M -> M === Main.PairZ.Z2, ms)               # its own subtrait: owned
    @test_logs (:warn, r"CZ a member of Main.PairOwner.OldY") match_mode = :any Core.eval(Main.PairZ, :(import ..PairOwner; @implement PairOwner.OldY Z))
    @test Base.invokelatest(<:, Main.PairAbs.FZ, Main.PairOwner.OldY)
    # H2: at the instance: NI{:a} <: OldI{:a}, and Int8 is under OldI at another instance only
    C2 = Main.PairAbs.C2
    Core.eval(Main.PairIA, :(@implement OldI{:b} $C2))
    @test TraitWorld._pirate_joined_pairs(Main.PairIB, Main.PairIB.NI{:a}, C2) == [(C2, Main.PairIA.OldI{:a})]
    @test isempty(TraitWorld._pirate_joined_pairs(Main.PairIB, Main.PairIB.NI{:b}, C2))   # holds already, by PairIA
    # H2: a set joined at another instance only is no set this declaration joins
    Core.eval(Main.PairNames, :(@implement PairOwner.OldY NN{:x}))
    @test isempty(TraitWorld._pirate_joined_pairs(Main.PairNames, Main.PairNames.NN{:y}, Int64))
    @test TraitWorld._pirate_joined_pairs(Main.PairNames, Main.PairNames.NN{:x}, UInt16) == [(UInt16, Main.PairOwner.OldY)]
    # H3: a pair holds already only by a declaration in the declarer's dependency closure: PairThird's (a pirate's) is not
    C3 = Main.PairAbs.C3
    @test_logs (:warn, r"C3 a member of Main.PairOwner.OldY") match_mode = :any Core.eval(Main.PairThird, :(@implement N3 $C3))
    @test Base.invokelatest(<:, C3, Main.PairOwner.OldY)
    @test TraitWorld._pirate_joined_pairs(Main.PairSub, Main.PairSub.N, C3) == [(C3, Main.PairOwner.OldY)]
    @test TraitWorld._dep_closure(Main.PairSub) == Any[:Julia, Main.PairSub, TraitWorld, Main.PairOwner] ||
          Main.PairOwner in TraitWorld._dep_closure(Main.PairSub)
    @test !(Main.PairThird in TraitWorld._dep_closure(Main.PairSub))
end
