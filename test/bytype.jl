# Values carry, by type (traits §7.4 to §7.8): the two kept forms, the box `Dynamic{X}` and the wrapper `Compiled`
# that the library's `compiled_for(x)` returns; a library's entry that takes a value as dynamic (`default_dynamic`);
# `convert` into storage typed `Dynamic{X}`; the definition-time check as a reading of the method at the box.
using Test, TraitWorld

module BT
using TraitWorld
@trait_module
@trait Shape begin
    area(s::Shape)::Float64
    describe(s::Shape)::String = "a shape of area $(area(s))"
end
@trait Named begin
    name(s::Named)::String
end
@trait Col{T} begin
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
# a library's entries, each taking its value as dynamic unless its caller says `compiled_for`; the inner code after it
total(s::Shape, k::Int = 2) = _total(default_dynamic(Shape, s), k)
_total(s::Shape, k::Int) = (form(s), k * area(s))
scaled(s::Shape; by = 1.0) = (e = default_dynamic(Shape, s); (form(e), by * area(e)))
kwentry(x::Float64; s::Shape = Sq(2.0)) = (e = default_dynamic(Shape, s); (form(e), x * area(e)))     # a keyword's value
pair(a::Shape, b::Shape) = _pair(default_dynamic(Shape, a), default_dynamic(Shape, b))
_pair(a, b) = (form(a), form(b))
first2(c::Col{T}) where {T} = (e = default_dynamic(Col{T}, c); (form(e), cget(e, 1)))
both(s::All{Shape, Named}) = (e = default_dynamic(All{Shape, Named}, s); (form(e), area(e), name(e)))
sums(ss::Shape...) = sum(area, map(s -> default_dynamic(Shape, s), ss))
plainkind(n::Named) = form(n)                        # a method takes a value as it is
typed(s::C) where {C <: Shape} = C
anyf(f::Callable, x) = (form(f), f(x))
apply(f::Callable{Tuple{Float64}, Float64}, x::Float64) = (form(f), f(x))
applydyn(f::Callable{Tuple{Float64}, Float64}, x::Float64) =
    (e = default_dynamic(Callable{Tuple{Float64}, Float64}, f); (form(e), e(x)))
opendyn(f, x) = default_dynamic(Callable{Tuple{Float64}, Float64}, f)(x)
struct Prob{S <: Shape}; s::S; end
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

@testset "a library's entry: default_dynamic" begin
    c, wc = Circle(1.0), compiled_for(Circle(1.0))
    @test BT.total(c) === (:box, 6.0) && BT.total(c, 3) === (:box, 9.0) && BT.total(wc) === (:wrapper, 6.0)
    @test BT.scaled(c; by = 2.0) === (:box, 6.0) && BT.scaled(wc) === (:wrapper, 3.0)
    @test BT.kwentry(2.0) === (:box, 8.0) && BT.kwentry(2.0; s = compiled_for(Sq(1.0))) === (:wrapper, 2.0)
    @test BT.pair(c, compiled_for(Sq(1.0))) === (:box, :wrapper) && BT.pair(c, c) === (:box, :box)
    @test BT.first2(FC([4.0])) === (:box, 4.0) && BT.first2(compiled_for(FC([4.0]))) === (:wrapper, 4.0)
    @test BT.both(c) === (:box, 3.0, "circle") && BT.both(wc) === (:wrapper, 3.0, "circle")
    @test BT.sums(c, wc, Sq(2.0)) === 10.0
    d = Dynamic{Shape}(c)
    @test default_dynamic(Shape, d) === d && default_dynamic(Shape, wc) === wc     # a box and a wrapper as they are
    @test default_dynamic(Shape, c) isa Dynamic{Shape} && unwrap(default_dynamic(Shape, c)) === c
    di = Dynamic{All{Shape, Named}}(c)                                          # a box at more than the trait asked for: a member
    @test default_dynamic(Shape, di) === di
    @test_throws TypeError default_dynamic(Shape, 1.0)                          # no member, plain, wrapped, or a box of another trait
    @test_throws TypeError default_dynamic(Shape, compiled_for(1.0))
    @test_throws ArgumentError default_dynamic(BT.Col, FC([1.0]))                  # the box needs the trait's parameters
    # the choice is by the argument's type, by dispatch: nothing is left of it where the type is known
    for T in (Circle, Dynamic{Shape}, Compiled{Circle})
        ci = only(code_typed(x -> default_dynamic(Shape, x), (T,)))[1]
        @test !any(st -> Meta.isexpr(st, (:invoke, :call)), ci.code)
    end
    # no method is made where one is defined: a plain member is a method's own
    @test length(methods(BT.total)) == 2 && BT.plainkind(c) === :plain && BT.plainkind(wc) === :wrapper
    @test BT.typed(c) === Circle && BT.typed(wc) === Compiled{Circle}
    @test BT.Prob(c) isa BT.Prob{Circle} && BT.Prob(wc) isa BT.Prob{Compiled{Circle}}
    @test isempty(detect_ambiguities(BT))
    # a function, at `Callable{A, S}`: as it is in a method, a box where the entry says so
    f = x -> 2x
    @test BT.anyf(sin, 0.0) === (:plain, 0.0) && BT.apply(f, 1.5) === (:plain, 3.0) && BT.apply(compiled_for(f), 1.5) === (:wrapper, 3.0)
    @test BT.applydyn(f, 1.5) === (:box, 3.0) && BT.applydyn(compiled_for(f), 1.5) === (:wrapper, 3.0)
    # and its signature: checked where it enters and where it is boxed
    e = try BT.apply(uppercase, 1.5); nothing catch err; err end
    @test e isa MethodError && e.f === BT.apply && e.args === (uppercase, 1.5)
    e = try BT.opendyn(uppercase, 1.5); nothing catch err; err end
    @test e isa MethodError && e.f === uppercase
    @test_throws MethodError BT.opendyn(compiled_for(uppercase), 1.5)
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
    for x in (v, Dynamic{Iterable{Float64}}(v), Dynamic{Indexable{Float64}}(v), compiled_for(v),
              Dynamic{All{Iterable{Float64}, Indexable{Float64}}}(v))   # an intersection: its components, in order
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
