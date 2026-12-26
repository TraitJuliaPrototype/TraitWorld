# Callable (traits §9; lowering §9; D-2): every function is a member of every Callable{A, S}; the signature is
# checked where the function enters a method and where it is boxed, the result on every call of the box; neither A nor S
# selects a method; `Dynamic{Callable{A, S}}`'s call.
using TraitWorld, Test

colmap(f::Callable{Tuple{Float64}, Float64}, v::Vector{Float64}) = [f(x) for x in v]
# a method that branches on a function's signature tests it in its body (traits §9)
apply(f::Callable, x) = hasmethod(f, Tuple{Int}) ? "an integer map" : "a string map"
# two methods that differ only in A tie for every function
tie(f::Callable{Tuple{Int}, Int}) = 1
tie(f::Callable{Tuple{String}, String}) = 2
kind(f::Callable{Tuple{Float64}, Float64}) = f isa Dynamic ? :dynamic : f isa Compiled ? :compiled : :plain
first_of(f::Callable{Tuple{Float64}, Float64}, v::Vector{Float64}) = f(v[1])

@testset "Callable" begin
    @test colmap(x -> 2x, [1.0, 2.0]) == [2.0, 4.0]
    @test apply(abs, 1) == "an integer map"
    @test apply(uppercase, "a") == "a string map"
    @test abs isa Callable{Tuple{Int}, Int} && uppercase isa Callable{Tuple{Int}, Int}   # every function
    @test_throws MethodError tie(abs)                       # ambiguous: dispatch does not pick by signature
    @test_throws MethodError colmap(uppercase, [1.0])       # no method at A: refused where it enters
    @test_throws TypeError first_of(x -> "s", [1.0])        # its result there is no S: refused where it enters
    @test first_of(x -> 2x, [1.0]) == 2.0
    @test kind(x -> 2x) === :plain && kind(abs2) === :plain      # a function is taken as it is
    @test kind(compiled_for(abs2)) === :compiled                 # the wrapper passes as it is
    # Dynamic{Callable{A, S}}: a member of Callable{A, S}, its call checked at both ends
    d = Dynamic{Callable{Tuple{Float64}, Float64}}(x -> 3x)
    @test d isa Callable{Tuple{Float64}, Float64}
    @test d(2.0) == 6.0
    @test colmap(d, [1.0]) == [3.0]
    @test_throws MethodError d(1)                           # not at A
    bad = Dynamic{Callable{Tuple{Float64}, Float64}}(x -> "s")
    @test_throws TypeError bad(1.0)                         # not an S
    # the hint names S (lowering §9)
    msg = try bad(1.0); "" catch e; sprint(showerror, e) end
    @test occursin("Callable{A, Float64}", msg) && occursin("the bound's `S`", msg) && occursin("String", msg)
end

# The check where a function enters (traits §9): the first statement of the method, put there where it is defined
module Entering
using TraitWorld
atvar(f::Callable{Tuple{T}, T}, v::Vector{T}) where {T} = f(v[1])                   # the signature bound by another argument
free(f::Callable{Tuple{T}, S}, x::T) where {T, S} = f(x)                             # `S` bound by none: not checked
unnamed(::Callable{Tuple{Int}, Int}, x::Int) = x
va(f::Callable{Tuple{Int}, Int}, xs::Int...) = f(xs[1]) + length(xs)
kw(x::Int; f::Callable{Tuple{Int}, Int} = abs, k::Int = 1) = k * f(x)
kwpos(f::Callable{Tuple{Int}, Int}, x::Int = 3; k::Int = 1) = k * f(x)
nospec(@nospecialize(f::Callable{Tuple{Int}, Int}), x::Int) = Base.inferencebarrier(f)(x)::Int
pass(f::Callable{Tuple{Int}, Int}, x::Int) = (typeof(f), atvar(f, [x]))              # never called here: compiled for its type
effect(f::Callable{Tuple{Int}, Nothing}, x::Int) = f(x)
effectvar(f::F, x::Int) where {F <: Callable{Tuple{Int}, Nothing}} = (F, f(x))
two(f::All{Callable{Tuple{Int}, Int}, Callable{Tuple{String}, Int}}) = f(1) + f("ab")
function loops(f::Callable{Tuple{Int}, Int}, n::Int)
    s = 0
    for i in 1:n
        i == 3 && continue
        s += try f(i) catch; -1 end
    end
    return s
end
inner(f::Callable{Tuple{Int}, Int}) = (g = y -> f(y) + 1; g(1))
struct Hold{F <: Callable{Tuple{Int}, Int}}; f::F; end
end
@testset "a function is checked where it enters" begin
    E = Entering
    bad(f, args...; kws...) = try f(args...; kws...); nothing catch e; e end
    @test E.atvar(x -> 2x, [2]) == 4 && bad(E.atvar, uppercase, [2]) isa MethodError
    @test bad(E.atvar, x -> "s", [2]) isa TypeError
    @test E.free(string, 1) == "1"
    @test E.unnamed(abs, 2) == 2 && bad(E.unnamed, uppercase, 2) isa MethodError
    @test E.va(abs, -3, 1) == 5 && (e = bad(E.va, uppercase, 1, 2); e isa MethodError && e.f === E.va && e.args === (uppercase, 1, 2))
    @test E.kw(-2) == 2 && E.kw(-2; f = x -> x, k = 2) == -4 && bad(E.kw, 1; f = uppercase) isa MethodError
    @test E.kwpos(abs) == 3 && E.kwpos(abs, -1; k = 2) == 2 && bad(E.kwpos, uppercase) isa MethodError && bad(E.kwpos, uppercase; k = 2) isa MethodError
    @test E.nospec(abs, -1) == 1
    @test E.pass(abs, 1) === (typeof(abs), 1)
    @test E.effect(x -> x + 1, 1) === nothing && E.effect(x -> nothing, 1) === nothing       # called for its effect
    g = x -> x + 1
    @test E.effectvar(g, 1) === (typeof(g), 2)                                              # the function itself
    @test E.two(length) == 3 && bad(E.two, abs) isa MethodError
    @test E.loops(x -> x == 2 ? error() : x, 4) == 1 - 1 + 4
    @test E.inner(abs) == 2
    @test E.Hold(abs) isa E.Hold{typeof(abs)}
    # nothing of the check is left where the function's type is known, and its method is compiled for that type
    for (f, T) in ((E.atvar, (typeof(abs), Vector{Int})), (E.pass, (typeof(abs), Int)), (E.va, (typeof(abs), Int, Int)))
        ci = only(code_typed(f, T))[1]
        @test !any(st -> occursin("_callable", string(st)) || occursin("hasmethod", string(st)), ci.code)
    end
    # the line of an error in the body is the body's
    m = only(methods(E.loops))
    ci = Base.uncompressed_ast(m)
    @test length(ci.code) == length(ci.ssaflags) == ci.ssavaluetypes
end

# A `where` variable that only a `Callable`'s inputs name is bound by no call (traits §9): a method that uses it as a value
# is reported where it is defined and refused in `@enforce_fully_typed`; an argument that binds it, or a box at a stated
# signature, passes. Julia's `detect_unbound_args` does not report the case.
module UnboundS
using TraitWorld
@enforce_fully_typed @trait_module
function mapbox(f::Dynamic{Callable{Tuple{T}, S}}, v::Vector{T})::Vector{S} where {T, S}
    out = Vector{S}(undef, length(v))
    for i in eachindex(v); out[i] = f(v[i]); end
    return out
end
function onlyA(f::Callable{Tuple{T}, S}, x::T)::Int where {T, S}   # `S` never used as a value
    return 1
end
end
# the forms that bind `S` by another argument, in `@enforce_fully_typed`: rule 10 judges their implicit declaration at
# the check signature, so `Vector{S}` is within `Vector{S}` at every kept form (traits §6.8)
const BOUND_LOGS = Test.collect_test_logs() do
    Core.eval(Main, :(module UnboundW
        using TraitWorld
        @enforce_fully_typed @trait_module
        function mapS(f::Callable{Tuple{T}, S}, ::Type{S}, v::Vector{T})::Vector{S} where {T, S}
            out = Vector{S}(undef, length(v))
            for i in eachindex(v); out[i] = f(v[i]); end
            return out
        end
        function mapdest!(out::Vector{S}, f::Callable{Tuple{T}, S}, v::Vector{T})::Vector{S} where {T, S}
            for i in eachindex(v); out[i] = f(v[i]); end
            return out
        end
    end))
end[1]

@testset "a Callable's S that no argument binds (traits §9)" begin
    @test UnboundS.mapbox(Dynamic{Callable{Tuple{Int}, Int}}(x -> x + 1), [1, 2]) == [2, 3]
    @test UnboundS.onlyA(abs, 1) == 1
    @test Main.UnboundW.mapS(x -> x + 1, Int, [1, 2]) == [2, 3]
    @test Main.UnboundW.mapdest!(zeros(Int, 2), x -> x + 1, [1, 2]) == [2, 3]
    @test all(m -> isempty(TraitWorld._callable_unbound(m)), methods(Main.UnboundW.mapS))
    @test !any(l -> occursin("as a value", string(l.message)), BOUND_LOGS)       # no unbound variable reported
    @test !any(l -> occursin("wider than", string(l.message)), BOUND_LOGS)       # rule 10: within at the stand-ins
    @test isempty(check_declared(Main.UnboundW).faults)
    # refused in enforce mode, named, before the method exists
    err = try
        Core.eval(UnboundS, :(function mymap(f::Callable{Tuple{T}, S}, v::Vector{T})::Vector{S} where {T, S}
            out = Vector{S}(undef, length(v))
            for i in eachindex(v); out[i] = f(v[i]); end
            return out
        end))
        nothing
    catch e
        e
    end
    @test err isa TraitUseError
    msg = err === nothing ? "" : sprint(showerror, err)
    @test occursin("uses `S` as a value", msg) && occursin("Type{S}", msg) && occursin("traits §9", msg)
    @test !isdefined(UnboundS, :mymap) || isempty(methods(UnboundS.mymap))
    # a plain module at the prompt: reported, defined; Julia's own check does not see it, and the call raises
    logs, _ = Test.collect_test_logs() do
        Core.eval(Main, :(module PlainUnbound
            using TraitWorld
            mymap(f::Callable{Tuple{T}, S}, v::Vector{T}) where {T, S} = Vector{S}(undef, length(v))
        end))
    end
    @test any(l -> occursin("uses `S` as a value", string(l.message)), logs)
    m = Main.PlainUnbound
    @test isdefined(m, :mymap)
    @test isempty(Test.detect_unbound_args(m; recursive = false))
    @test_throws UndefVarError Base.invokelatest(m.mymap, x -> x + 1, [1, 2])
end
