# A fully typed module's surface rules as a report (the design of fully typed packages, rules 5, 6, 8, 12; traits
# §14.2): `check_fully_typed(M)` on a module with one violation of each, and the fix-it for rule 5.
using Test, TraitWorld
using TraitWorld: Opaque, is_declared_type

module S1
using TraitWorld
@warn_not_fully_typed @trait_module
export f5, g6, T8, ok, Shape, area, Sq, idv, firstcell
@trait Shape begin
    area(s::Shape)::Float64
end
struct Sq; a::Float64; end                       # its default constructors: the typed one declared, the untyped exempt
area(s::Sq) = s.a * s.a
@implement Shape Sq
f5(x::Int) = x + 1                               # rule 5: no declared signature (the result not written)
g6(v::Vector{Real})::Int = length(v)             # rule 6: `Vector{Real}` in a declared signature
struct T8                                        # rule 8: an exported type's field is not rule 6
    data::AbstractVector
end
ok(x::Int)::Int = x + 1                          # the implicit form: declared
idv(v::Vector{T}) where {T} = v[1]               # rule 5; the fix-it proposes `idv(v::Vector{T})::T where {T}`
firstcell(v::Vector{Any}) = v[1]                 # rule 5; the fix-it refuses `Any`
end

module S12
using TraitWorld
@warn_not_fully_typed @trait_module no_pirates = false    # rule 12: reported here; an error of the macro in enforce mode
export h12
h12(x::Int)::Int = x
end

@testset "rule 6: is_declared_type" begin
    @test is_declared_type(Int) && is_declared_type(Vector{Int}) && is_declared_type(Tuple{Int, String})
    @test !is_declared_type(Vector{Any}) && !is_declared_type(Vector{Real}) && !is_declared_type(AbstractVector{Int})
    @test !is_declared_type(Real) && !is_declared_type(Any) && is_declared_type(Any; top = true)
    @test is_declared_type(IO)                    # a type with a contract
    @test is_declared_type(S1.Shape) && is_declared_type(Vector{S1.Shape}) && is_declared_type(Dynamic{S1.Shape})
    T = TypeVar(:T)
    @test is_declared_type(T) && is_declared_type(Vector{T})
    @test is_declared_type(Union{Int, Nothing}) && !is_declared_type(Union{Int, Real})
    @test is_declared_type(Vector{Vector{Int}}) && !is_declared_type(Vector{Vector{Any}})   # bound at every depth
end

r = check_fully_typed(S1)
show(stdout, MIME"text/plain"(), r); println()
rule(n) = filter(f -> f.rule == n, r.faults)
@testset "check_fully_typed: one violation of each rule" begin
    @test r.mode === :warn
    @test !isfullytyped(r)
    r5 = rule(5)
    @test any(f -> occursin("f5", f.what) && occursin("not written", f.why), r5)
    @test !any(f -> occursin("ok(", f.what), r5)                 # the implicit form counts
    @test !any(f -> occursin("area", f.what), r5)                # an operation: the contract declares it
    @test !any(f -> occursin("Sq(", f.what), r5)                 # the typed default constructor: the definition declares it
    @test any(x -> occursin("Sq(", x), r.exempt)                  # the untyped one: exempt, checked at its callers
    @test any(f -> occursin("g6", f.what) && occursin("Vector{Real}", f.why), rule(6))
    @test any(f -> occursin("data", f.what) && occursin("T8", f.what), rule(8))
    @test isempty(rule(12))
    # the fix-it: proposes, never applies
    fi = only(filter(f -> occursin("idv", f.what), r5))
    @test occursin("`(idv(v::Vector{T})::T) where {T}`", fi.fix) && occursin("not applied", fi.fix)
    @test !isdefined(only(methods(S1.idv)), :declared_result) || only(methods(S1.idv)).declared_result === nothing
    fa = only(filter(f -> occursin("firstcell", f.what), r5))
    @test occursin("no proposal", fa.fix) && occursin("rule 6", fa.fix)          # (`Vector{Any}` is no declared type)
    f5 = only(filter(f -> occursin("f5", f.what), r5))
    @test occursin("f5(x::Int64)::Int64", f5.fix)
    # rule 7 at each entry
    c = only(filter(c -> c.method.name === :idv, r.methods))
    @test isfullytyped(c) && c.verdicts[1] === :parametric
end

@testset "rule 12" begin
    r12 = check_fully_typed(S12; methods = false)
    @test any(f -> f.rule == 12, r12.faults)
    ex = :(module S12e; using TraitWorld; @enforce_fully_typed @trait_module no_pirates = false; end)
    @test_throws Exception Core.eval(@__MODULE__, ex)
    @test (try Core.eval(@__MODULE__, ex); "" catch e; sprint(showerror, e) end) |> s -> occursin("no_pirates", s)
end

@testset "the fix-it at a trait argument and a stand-in" begin
    p = propose_declaration(only(methods(S1.idv)))
    @test p.text == "(idv(v::Vector{T})::T) where {T}" && isempty(p.refused)
    p = propose_declaration(only(methods(S1.firstcell)))
    @test isempty(p.text) && occursin("Any", p.refused)
end
