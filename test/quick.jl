# `make_executable(…; quick = true)` (traits §16): what it decides before it starts a process. The programs themselves, and that
# no image of the packages is stale, are gates n271 and n272.
using TraitWorld, Test
const TW = TraitWorld
module Here
struct S{T} x::T end
f() = 0; g() = 0
end
sigs(text) = TW._signatures(Meta.parse(text), Here)

@testset "quick: each method once, the last definition" begin
    @test sigs("f(x::Int, y) = 1") == [Tuple{typeof(Here.f),Int,Any}]
    @test sigs("function f(x::T, y::S{T}) where {T<:Real} 1 end") == [Tuple{typeof(Here.f),T,Here.S{T}} where T<:Real]
    @test sigs("\"text\"\nf(x::Int; k = 1)::Int = 1") == [Tuple{typeof(Here.f),Int}]
    @test sigs("@inline f(@nospecialize(x), ys::Int...) = 1") == [Tuple{typeof(Here.f),Any,Vararg{Int}}]
    @test sigs("f(x, y = 1, z::Int = 2) = 1") == [Tuple{typeof(Here.f),Any}, Tuple{typeof(Here.f),Any,Any}, Tuple{typeof(Here.f),Any,Any,Int}]
    @test sigs("(s::S{Int})(x) = 1") == [Tuple{Here.S{Int},Any}]
    @test sigs("S{Int}(x::Bool, y) = 1") == [Tuple{Type{Here.S{Int}},Bool,Any}]
    @test isempty(sigs("const a = 1")) && isempty(sigs("struct Q end")) && isempty(sigs("f(x::Unknown) = 1"))
    last_(ds...) = TW._last_definitions(collect(String, ds), Here)
    @test last_("f(x) = 1", "g(x) = f(x)", "f(x) = 2") == ["g(x) = f(x)", "f(x) = 2"]
    @test last_("f(x) = 1", "f(x::Int) = 2") == ["f(x) = 1", "f(x::Int) = 2"]
    @test last_("f(a, b = 1) = 1", "f(a, b = 2) = 2") == ["f(a, b = 2) = 2"]
    @test_throws TW.BuildError last_("f(a, b = 1) = 1", "f(a) = 2")
end

@testset "quick: the packages a program names" begin
    names_(ds...) = sort!([id.name for id in TW._roots((:session, collect(String, ds), :main, 0))])
    @test names_("using TraitWorld, Test", "import TraitWorld.CC as C", "using ..Here", "using Test: @test", "f(x) = 1") == ["Test", "TraitWorld"]
    dir = mktempdir()
    write(joinpath(dir, "a.jl"), "include(\"b.jl\")\nmodule M\nusing Test\nend"); write(joinpath(dir, "b.jl"), "using TraitWorld")
    @test sort!([id.name for id in TW._roots((:file, joinpath(dir, "a.jl"), :main))]) == ["Test", "TraitWorld"]
end

@testset "quick: a type as text" begin
    M = Module(:Names)
    for m in Base.loaded_modules_array()
        Core.eval(M, :(const $(nameof(m)) = $m))
    end
    Core.eval(M, :(const Main = $(Main)))
    for T in (Tuple{typeof(sum),Vector{Float64}}, Tuple{Type{NamedTuple{(:a, :b)}},Tuple{Int,Vararg{Real}}}, Tuple{typeof(+),Vararg{Int,3}},
              Val{(1, :b, 0x01, 'c', (:x,), ())}, Base.IOContext{IOStream}, Union{Nothing,Vector{Int}}, Tuple{T,Vector{T}} where T<:Real,
              Array{Int}, Tuple{Type{Vector}, Type{Dict{Symbol}}}, Pair{Symbol,<:Tuple}, Memory{UInt8}, Val{Symbol("a b")}, Val{nothing})
        @test Core.eval(M, Meta.parse(TW._typetext(T, IdDict{Any,String}()))) == T
    end
end

# a check of a program does not depend on where this session reads and prints: here files, whose reads and prints are typed
struct NoStream <: IO end
@testset "quick: the streams are those a process can have" begin
    @eval Here fromstdin(args::Vector{String}) = (println(readline(stdin)); 0)
    @eval Here prints(args::Vector{String}) = (try println("a") catch e; show(e) end; 0)
    file = tempname()
    sig = Tuple{typeof(Here.fromstdin),Vector{String}}
    r, statements = redirect_stdio(stdin = devnull, stdout = file, stderr = file) do
        TW.fully_typed_by_type(sig), TW._quick_statements(Any[sig])
    end
    @test !TW.isfullytyped(r)
    @test any(contains("Base.TTY"), statements)
    # they are the ones that Julia's own start gives: the code reached beside it is the same
    sig = Tuple{typeof(Here.prints),Vector{String}}
    @test TW.isfullytyped(TW.fully_typed_by_type(sig))
    statements = sort!(TW._quick_statements(Any[sig]))
    TW.fully_typed_by_type(sig; beside = Any[Tuple{typeof(Base.reinit_stdio)}])
    @test sort!(TW._quick_statements(Any[sig])) == statements
    # and no other, also where the session has one of its own (a notebook's)
    was = stdout
    setglobal!(Base, :stdout, NoStream())
    r, given = try TW.fully_typed_by_type(sig), sort!(TW._quick_statements(Any[sig])) finally setglobal!(Base, :stdout, was) end
    @test TW.isfullytyped(r) && given == statements
end
