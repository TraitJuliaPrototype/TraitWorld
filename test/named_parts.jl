# The named-part report (traits §6.3): a closed type that a method's union names loses its calls to another method. It is
# said at the definition or the membership that brings it about, once, and a module's own at the module's end; under strict
# mode each is refused.
using TraitWorld, Test, Logging

struct Kept <: AbstractLogger; out::Vector{String}; end
Logging.min_enabled_level(::Kept) = Logging.Warn
Logging.shouldlog(::Kept, a...) = true
Logging.handle_message(l::Kept, level, msg, a...; k...) = (push!(l.out, string(msg)); nothing)
const HEAD = "a type that a method names loses its calls to another method (traits §6.3):\n  "
# the reports of evaluating `ex` here, without their first line
function said(ex)
    l = Kept(String[])
    with_logger(() -> Core.eval(@__MODULE__, ex), l)
    return [replace(s, HEAD => "", r" \([^()]*\.jl:\d+\)" => "") for s in l.out if startswith(s, HEAD)]
end
function thrown(ex)
    try
        Core.eval(@__MODULE__, ex)
        return nothing
    catch e
        while e isa LoadError; e = e.error; end
        return e
    end
end
takes(m, p, u, at) = ["$m takes $p before $u, which names it; a method at $at would decide it"]

@trait Shape
@trait Table
struct Circle end; struct Disk end; struct Sq end
@implement Shape Circle
@implement Shape Disk

@testset "at a definition" begin
    @test said(:(f(::Number) = 1; f(::Union{Int,Shape}) = 2)) == takes("f(::Number)", "Int64", "f(::Union{Int64, Shape})", "f(::Int64)")
    @test said(:(g(::Union{Int,Shape}) = 2; g(::Number) = 1)) == takes("g(::Number)", "Int64", "g(::Union{Int64, Shape})", "g(::Int64)")
    # two methods equal through a membership are two methods
    @test said(:(h(::Shape) = 1; h(::Union{Circle,Shape}) = 2)) == takes("h(::Shape)", "Circle", "h(::Union{Circle, Shape})", "h(::Circle)")
    @test said(:(k(::Shape) = 1; k(::Union{Disk,Table}) = 2)) ==
        ["k(::Shape) is ambiguous with k(::Union{Disk, Table}), which names Disk, at k(::Disk); a method at k(::Disk) would decide it"]
    # a tuple's element, a bound, a Vararg, a keyword method (said once)
    @test length(said(:(t1(::Tuple{Number}) = 1; t1(::Tuple{Union{Int,Table}}) = 2))) == 1
    @test length(said(:(t2(::Number) = 1; t2(x::T) where {T<:Union{Int,Table}} = 2))) == 1
    @test length(said(:(t3(::Number...) = 1; t3(::Union{Int,Table}...) = 2))) == 1
    @test length(said(:(t4(::Number; a = 1) = 1; t4(::Union{Int,Table}; a = 1) = 2))) == 1
end

@testset "nothing to say" begin
    @test isempty(said(:(n1(x) = 1; n1(::Union{Int,Shape}) = 2)))                              # nothing is before the union
    @test isempty(said(:(n2(::Number) = 1; n2(::Int) = 3; n2(::Union{Int,Shape}) = 2)))        # a method decides it
    @test isempty(said(:(n3(::Shape) = 1; n3(::Union{Missing,Shape}) = 2)))                    # no call moves
    @test isempty(said(:(n4(::Union{Int,Shape}) = 2; n4(::Union{Int,Shape}) = 3)))             # written again
    @test isempty(said(:(n5(::Number) = 1; n5(::Vector{Union{Int,Shape}}) = 2)))
end

@testset "at a membership" begin
    @test isempty(said(:(m(::Shape) = 1; m(::Union{Sq,Shape}) = 2)))
    @test said(:(@implement Shape Sq)) == takes("m(::Shape)", "Sq", "m(::Union{Sq, Shape})", "m(::Sq)")
    @test isempty(said(:(@implement Shape Sq)))                                                 # it holds already
end

@testset "in a module, at its end" begin
    @test isempty(said(:(module M1; using ..($(nameof(@__MODULE__))): Shape; f(::Number) = 1; f(::Union{Int,Shape}) = 2; f(::Int) = 3; end)))
    @test length(said(:(module M2; using ..($(nameof(@__MODULE__))): Shape; f(::Number) = 1; f(::Union{Int,Shape}) = 2; end))) == 1
end

@testset "strict mode" begin
    TraitWorld.strict!(true)
    try
        e = thrown(:(s1(::Number) = 1; s1(::Union{Int,Shape}) = 2))
        @test e isa NamedPartError && occursin("a method at s1(::Int64) would decide it", sprint(showerror, e))
        @test length(methods(Core.eval(@__MODULE__, :s1))) == 1
        @test thrown(:(s2(::Number) = 1; s2(::Int) = 3; s2(::Union{Int,Shape}) = 2)) === nothing
        @test thrown(:(s2(::Union{Int,Shape}) = 4)) === nothing                                # written again
        Core.eval(@__MODULE__, :(struct Sq2 end; s3(::Shape) = 1; s3(::Union{Sq2,Shape}) = 2))
        e = thrown(:(@implement Shape Sq2))
        @test e isa ImplementError && occursin("a method at s3(::Sq2) would decide it", sprint(showerror, e))
        @test !Base.invokelatest(() -> Sq2 <: Shape)
        Core.eval(@__MODULE__, :(s3(::Sq2) = 3))
        @test thrown(:(@implement Shape Sq2)) === nothing
        @test thrown(:(module M3; using ..($(nameof(@__MODULE__))): Shape; f(::Number) = 1; f(::Union{Int,Shape}) = 2; end)) isa NamedPartError
    finally
        TraitWorld.strict!(false)
    end
end
