# Values carry, by type (traits §7.4 to §7.8): the two kept forms, the box `Dynamic{X}` and the wrapper `Compiled`
# that the library's `compiled_for(x)` returns; a trait's default as methods made where a method is defined (the
# method at the kept forms, a forwarder that boxes a plain member); `convert` into storage typed `Dynamic{X}`; the
# definition-time check as a reading of the method at the box.
using Test, TraitWorld

module BT
using TraitWorld
@trait_module
@trait Shape begin
    @default_dynamic
    area(s::Shape)::Float64
    describe(s::Shape)::String = "a shape of area $(area(s))"
end
@trait Named begin                                   # no default: Julia's rule
    name(s::Named)::String
end
@trait Col{T} begin
    @default_dynamic
    cget(c::Col{T}, i::Int)::T
end
mutable struct Circle; r::Float64; end
area(c::Circle) = 3.0 * c.r^2
name(c::Circle) = "circle"
@implement Shape Circle
@implement Named Circle
struct Sq; a::Float64; end
area(s::Sq) = s.a^2
@implement Shape Sq
struct FC; v::Vector{Float64}; end
cget(c::FC, i::Int) = c.v[i]
@implement Col{Float64} FC

form(x) = x isa Dynamic ? :box : x isa Compiled ? :wrapper : :plain
kind(s::Shape) = form(s)
total(s::Shape, k::Int = 2) = k * area(s)
scaled(s::Shape; by = 1.0) = by * area(s)
typed(s::C) where {C <: Shape} = C
pair(a::Shape, b::Shape) = (form(a), form(b))
first2(c::Col{T}) where {T} = (form(c), cget(c, 1))
bare(c::Col) = form(c)                               # a parametric trait written bare: boxed at the member's instance
bare2(c::Col{<:Real}) = form(c)                      # with a parameter left open, the same
anyf(f::Callable, x) = (form(f), f(x))               # an input left open (Callable's): the plain member as it is
plainkind(n::Named) = form(n)                        # a trait without the default
apply(f::Callable{Tuple{Float64}, Float64}, x::Float64) = (form(f), f(x))
struct Prob{S <: Shape}; s::S; end                   # Julia's default outer constructor forwards too
struct Scene; items::Vector{Dynamic{Shape}}; end
struct Holder; s::Dynamic{Shape}; end
end
using .BT: Circle, Sq, FC, Shape, Named

@testset "the wrapper" begin
    # the library's exported `compiled_for` is the wrapper's function (traits §7.6), an ordinary function
    @test compiled_for === TraitWorld.compiled_for && compiled_for isa Function && !isdefined(TraitWorld, :ByType)
    c = Circle(1.0)
    w = compiled_for(c)
    @test w isa Compiled{Circle} && unwrap(w) === c
    @test w isa Shape && w isa Named                 # a member of every trait its object is in
    @test !(Dynamic{Shape}(c) isa Named)             # the box: of its trait only
    @test BT.area(w) == 3.0 && BT.name(w) == "circle" && BT.describe(w) == "a shape of area 3.0"
    @test w.r == 1.0
    w.r = 2.0
    @test c.r == 2.0                                 # the object's field, written through the wrapper
    @test compiled_for(w) === w && compiled_for(Dynamic{Shape}(c)) === w
    @test Dynamic{Shape}(w) == Dynamic{Shape}(c) && unwrap(Dynamic{Shape}(w)) === c   # a box of the wrapper holds the object
    @test sprint(show, compiled_for(Sq(1.0))) == "Compiled($(sprint(show, Sq(1.0))))"
    @test compiled_for(sin)(0.5) == sin(0.5) && compiled_for(sin) isa Callable{Tuple{Float64}, Float64}
end

@testset "the trait's default as generated methods" begin
    c = Circle(1.0)
    @test BT.kind(c) === :box && BT.kind(compiled_for(c)) === :wrapper && BT.kind(Dynamic{Shape}(c)) === :box
    @test BT.total(c) == 6.0 && BT.total(c, 3) == 9.0 && BT.total(compiled_for(c)) == 6.0
    @test BT.scaled(c; by = 2.0) == 6.0 && BT.scaled(compiled_for(c)) == 3.0
    @test BT.typed(c) === Dynamic{Shape} && BT.typed(compiled_for(c)) === Compiled{Circle}
    @test BT.pair(c, compiled_for(Sq(1.0))) === (:box, :wrapper) && BT.pair(c, c) === (:box, :box)
    @test BT.first2(FC([4.0])) === (:box, 4.0) && BT.first2(compiled_for(FC([4.0]))) === (:wrapper, 4.0)
    @test BT.bare(FC([1.0])) === :box && BT.bare2(FC([1.0])) === :box       # boxed at Col{Float64} (open issue 204)
    @test BT.bare(compiled_for(FC([1.0]))) === :wrapper
    @test BT.anyf(sin, 0.0) === (:plain, 0.0)                               # Callable's inputs: no forwarder
    @test BT.plainkind(c) === :plain && BT.plainkind(compiled_for(c)) === :wrapper
    @test BT.apply(x -> 2x, 1.5) === (:box, 3.0) && BT.apply(compiled_for(x -> 2x), 1.5) === (:wrapper, 3.0)
    # one forwarder per arity that holds the trait argument; the method at the kept forms, documented
    fw = [m for m in methods(BT.total) if TraitWorld._is_forwarder(m)]
    @test length(fw) == 2 && length(methods(BT.total)) == 4
    @test isempty([m for m in methods(BT.plainkind) if TraitWorld._is_forwarder(m)])
    # the forwarder is compiled once where the trait's parameters are fixed, per member type where only the member fixes them
    @test only(m for m in methods(BT.kind) if TraitWorld._is_forwarder(m)).nospecialize != 0
    @test only(m for m in methods(BT.first2) if TraitWorld._is_forwarder(m)).nospecialize == 0
    # with several arguments that erase, each is boxed by its own call (`_forward_box`, compiler §6.3), inlined where
    # the forwarder is compiled for the members' types: the box made by `new`, no call left
    ci = code_typed(BT.pair, (Circle, Sq))[1][1]
    # (a box the body only tests with `isa` is not made: the test at the kept form folds, and the answer is a constant)
    @test count(st -> Meta.isexpr(st, :new) && st.args[1] in (Dynamic{Shape}, QuoteNode(Dynamic{Shape})), ci.code) in (0, 2)
    @test !any(st -> Meta.isexpr(st, :invoke) || (Meta.isexpr(st, :call) && occursin("_forward_box", string(st))), ci.code)
    # a struct whose parameter is bounded by the trait: its default outer constructor boxes; its own constructor does not
    @test BT.Prob(c) isa BT.Prob{Dynamic{Shape}} && BT.Prob(compiled_for(c)) isa BT.Prob{Compiled{Circle}}
    @test BT.Prob{Circle}(c) isa BT.Prob{Circle}
    @test erases(Shape) && !erases(Named) && erases(Callable{Tuple{Int}, Int}) && erases(All{Shape, Named}) && !erases(Int)
    @test isempty(detect_ambiguities(BT))
end

module BTEq
using TraitWorld
@trait_module bounded = true
@trait Seq{T} begin                                  # T = eltype(Self): Base's function, which passes a value's type on
    T = eltype(Self)
    sget(s::Seq{T}, i::Int)::T
end
function dims end
@trait Grid{N} begin                                 # a function of the module's own, with no method at a value
    N = dims(Self)
    npoints(g::Grid)::Int
end
@trait Grid2{N} <: Grid{N} begin                     # a second trait naming `dims`: it finds the wrapper's methods
    N = dims(Self)
    spacing(g::Grid2)::Float64
end
@trait Grid3{N} <: Grid2{N} begin                    # a subtrait that does not state the equation again
    area3(g::Grid3)::Float64
end
struct Ones; n::Int; end
Base.eltype(::Type{Ones}) = Float64
sget(o::Ones, i::Int) = 1.0
@implement Seq Ones
struct G2; end
dims(::Type{G2}) = 2
dims(g::G2) = dims(typeof(g))
npoints(g::G2) = 4
spacing(g::G2) = 0.5
area3(g::G2) = 1.0
@implement Grid2 G2
@implement Grid3{2} G2
zfirst(s::Seq) = zero(eltype(s))                     # a call made with the equation's function: bounded
newvec(s::Seq) = Vector{eltype(s)}(undef, 1)
withT(s::Seq{T}) where {T} = (eltype(s), T)
ndims_of(g::Grid) = dims(g)
end

@testset "a function of Self that an equation names, through the kept forms" begin
    # traits §7.3, §7.4; lowering §2: `eltype(d)` of a box of `Iterable{Float64}` is `Float64`
    v = [3.0, 1.0, 2.0]
    # (a box names every parameter of its trait: `Iterable{Float64}` leaves the state's type open, an array's is `Any`)
    for x in (v, Dynamic{Iterable{Float64, Any}}(v), Dynamic{Indexable{Float64, Any}}(v), compiled_for(v),
              Dynamic{All{Iterable{Float64, Any}, Indexable{Float64, Any}}}(v))   # an intersection: its components, in order
        @test eltype(x) === Float64 && eltype(typeof(x)) === Float64
    end
    @test eltype(Dynamic{Shape}(Circle(1.0))) === Any                     # no equation names it: Base's answer
    d = Dict("a" => 1)
    for x in (d, Dynamic{Keyed{String, Int}}(d), compiled_for(d))
        @test keytype(x) === String && valtype(x) === Int && keytype(typeof(x)) === String
    end
    o = BTEq.Ones(2)
    for x in (o, Dynamic{BTEq.Seq{Float64}}(o), compiled_for(o))
        # a method that computes with `eltype(t)` gives the same type at the member, the box and the wrapper
        @test BTEq.zfirst(x) === 0.0 && BTEq.newvec(x) isa Vector{Float64} && BTEq.withT(x) === (Float64, Float64)
        @test Base.return_types(BTEq.zfirst, (typeof(x),)) == Any[Float64]
    end
    g = BTEq.G2()
    for x in (g, Dynamic{BTEq.Grid{2}}(g), Dynamic{BTEq.Grid2{2}}(g), Dynamic{BTEq.Grid3{2}}(g), compiled_for(g))
        @test BTEq.dims(x) === 2 && BTEq.dims(typeof(x)) === 2 && BTEq.ndims_of(x) === 2
    end
    # the wrapper's methods are one per function: a `Vector` is a member of `Iterable` and `Indexable`, whose
    # equations both name `eltype`
    @test length([m for m in methods(BTEq.dims) if m.sig == (Tuple{typeof(BTEq.dims), Type{Compiled{W}}} where W)]) == 1
    @test isempty(check_definitions(BTEq))
    @test isempty(detect_ambiguities(BTEq))
end

@testset "storage typed by the box" begin
    sc = BT.Scene(Dynamic{Shape}[])
    push!(sc.items, Circle(1.0)); push!(sc.items, compiled_for(Sq(2.0))); push!(sc.items, Dynamic{Shape}(Sq(1.0)))
    @test all(x -> x isa Dynamic{Shape}, sc.items) && unwrap(sc.items[2]) === Sq(2.0)   # a wrapper's choice erased there
    @test BT.Holder(Circle(1.0)).s isa Dynamic{Shape}
    @test convert(Dynamic{Shape}, Dynamic{Shape}(Sq(1.0))) === Dynamic{Shape}(Sq(1.0))
    @test_throws TypeError convert(Dynamic{Shape}, 1.0)
end

@testset "the check reads the method at the box" begin
    @test isempty(check_definitions(BT))
    M = Module(:BTMistakes)
    code = quote
        using TraitWorld
        @trait_module bounded = false
        @trait T2 begin
            @default_dynamic
            n2(t::T2)::Int
        end
        helper(x) = length(x)
        good(t::T2) = n2(t) + 1
        spread(t::T2) = size(t)
        through(t::T2) = helper(t)
        field(t::T2) = t.data
        leak(t::T2) = typeof(t)
    end
    Core.eval(M, Expr(:toplevel, code.args...))      # each statement expanded after the one before it is evaluated
    ps = check_definitions(M)
    @test length(ps) == 3
    for (name, what) in (("spread", "size("), ("through", "reaches length("), ("field", "the field `data`"))
        m = only(m for m in methods(getglobal(M, Symbol(name))) if TraitWorld._at_box_checked(m))
        @test any(p -> startswith(p, "`" * name * "(") && occursin(":$(m.line):", p) && occursin(what, p), ps)
    end
end

# Deleting a method at the kept forms takes its forwarders with it (compiler §6.3, traits §7.8): no method is
# left that calls a method that is gone (Revise deletes the methods of a removed definition)
module BTD
using TraitWorld
@trait_module
@trait DShape begin
    @default_dynamic
    darea(s::DShape)::Float64
end
struct DC; r::Float64; end
darea(c::DC) = c.r
@implement DShape DC
twice(s::DShape, k::Int = 2) = k * darea(s)
end
@testset "deleting a method takes its forwarders" begin
    @test Base.invokelatest(BTD.twice, BTD.DC(1.5)) == 3.0
    ws = [m for m in methods(BTD.twice) if !TraitWorld._is_forwarder(m)]
    fw = [m for m in methods(BTD.twice) if TraitWorld._is_forwarder(m)]
    @test length(ws) == 2 && length(fw) == 2              # the positional default: two arities
    one = only(m for m in ws if m.nargs == 2)
    @test length(TraitWorld._forwarders_of(one)) == 1
    Base.delete_method(one)
    rest = collect(methods(BTD.twice))
    @test length(rest) == 2 && all(m -> m.nargs == 3, rest)
    @test Base.invokelatest(BTD.twice, BTD.DC(1.5), 3) == 4.5
    @test_throws MethodError Base.invokelatest(BTD.twice, BTD.DC(1.5))
end

# A later method at a member's wrapper that takes a call the wrapper's forwarding methods serve is refused (traits
# §5.11, T-164): `Compiled{S}` calls the member's own method; a method at it would make the wrapper differ from S
module BTK
using TraitWorld
@trait KShape begin
    karea(s::KShape)::Float64
end
struct KC; r::Float64; end
karea(c::KC) = c.r
@implement KShape KC
end
@testset "a method at a member's wrapper is refused" begin
    e = try
        Core.eval(BTK, :(karea(c::Compiled{KC}) = 2.0)); nothing
    catch err
        while err isa LoadError; err = err.error; end; err
    end
    @test e isa ImplementError && occursin("Compiled{", sprint(showerror, e)) && occursin("not at its wrapper", sprint(showerror, e))
    @test Base.invokelatest(BTK.karea, compiled_for(BTK.KC(1.5))) == 1.5
    @test Base.invokelatest(BTK.karea, BTK.KC(1.5)) == 1.5
end
