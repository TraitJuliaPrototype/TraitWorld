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
