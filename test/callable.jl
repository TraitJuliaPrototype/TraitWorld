# Callable (traits §9; lowering §9; D-2): every function is a member of every Callable{A, S}; the signature is
# checked where the function is boxed, the result on every call of the box; neither A nor S selects a method;
# `Dynamic{Callable{A, S}}`'s call; the default `Dynamic`.
using TraitWorld, Test

colmap(f::Callable{Tuple{Float64}, Float64}, v::Vector{Float64}) = [f(x) for x in v]
# a method that branches on a function's signature tests it in its body (traits §9)
apply(f::Callable, x) = hasmethod(f, Tuple{Int}) ? "an integer map" : "a string map"
# two methods that differ only in A tie for every function
tie(f::Callable{Tuple{Int}, Int}) = 1
tie(f::Callable{Tuple{String}, String}) = 2
kind(f::Callable{Tuple{Float64}, Float64}) = f isa Dynamic ? :dynamic : f isa Compiled ? :compiled : :plain
# the check is at a call through the value as declared; a closure that captures it (a comprehension)
# knows it by its own type, as `map` does
first_of(f::Callable{Tuple{Float64}, Float64}, v::Vector{Float64}) = f(v[1])

@testset "Callable" begin
    @test colmap(x -> 2x, [1.0, 2.0]) == [2.0, 4.0]
    @test apply(abs, 1) == "an integer map"
    @test apply(uppercase, "a") == "a string map"
    @test abs isa Callable{Tuple{Int}, Int} && uppercase isa Callable{Tuple{Int}, Int}   # every function
    @test_throws MethodError tie(abs)                       # ambiguous: dispatch does not pick by signature
    @test_throws MethodError colmap(uppercase, [1.0])       # no method at A: refused where it is boxed
    # the result checked on return
    @test_throws TypeError first_of(x -> "s", [1.0])
    @test first_of(x -> 2x, [1.0]) == 2.0
    # Callable erases by default, a function Julia defines included: a plain function is boxed by the forwarder
    @test kind(x -> 2x) === :dynamic
    @test kind(abs2) === :dynamic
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

# A `where` variable that only a `Callable`'s inputs name is bound by no call (traits §9): a method that uses it as a value
# is reported where it is defined and refused in `@enforce_fully_typed`; an argument that binds it, or a box at a stated
# signature, passes. Julia's `detect_unbound_args` does not report the case.
module UnboundS
using TraitWorld
@enforce_fully_typed @trait_module
export mapbox, onlyA
function mapbox(f::Dynamic{Callable{Tuple{T}, S}}, v::Vector{T})::Vector{S} where {T, S}
    out = Vector{S}(undef, length(v))
    for i in eachindex(v); out[i] = f(v[i]); end
    return out
end
onlyA(f::Callable{Tuple{T}, S}, x::T)::Int where {T, S} = 1      # `S` never used as a value
end
# the forms that bind `S` by another argument; in `@warn_not_fully_typed`, since rule 10's check of their implicit
# declaration reports them wider at the kept forms (traits T-185)
const BOUND_LOGS = Test.collect_test_logs() do
    Core.eval(Main, :(module UnboundW
        using TraitWorld
        @warn_not_fully_typed @trait_module
        export mapS, mapdest!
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
    # T-185: rule 10's check of the implicit declaration infers the bound forms as `Any` at the kept forms
    @test_broken !any(l -> occursin("infers its result as Any", string(l.message)), BOUND_LOGS)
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
