# Owner-only functions (traits §6.8, §12.2; facts §1, §3; compiler §1.2; W-155, D-9): a trait module's
# functions that it neither exports nor declares public, and those it declares `@owner_only`, take
# methods from it only. A call of one is a fact at any signature; a method of one by another package is a
# pirate's, whatever types it names: reported by default, refused in strict mode.
using TraitWorld, Test

latest(f, args...) = Base.invokelatest(f, args...)
G(m::Symbol, n::Symbol) = Base.invokelatest(getglobal, getglobal(Main, m), n)
toplevel(q) = Core.eval(Main, Expr(:toplevel, q.args...))
function thrown(ex)
    try
        Core.eval(Main, ex)
        return nothing
    catch e
        while e isa LoadError; e = e.error; end
        return e
    end
end
# the code compiled by facts for `f` at `T`, valid in the latest world: its result type and its G2 bit
function code_of(f, T)
    for m in methods(f), mi in Base.specializations(m)
        (mi isa Core.MethodInstance && mi.specTypes === Tuple{typeof(f), T.parameters...} && isdefined(mi, :cache)) || continue
        ci = mi.cache
        while true
            ci.max_world == typemax(UInt) && (ci.flags & 0x20) != 0 && return (ci.rettype, (ci.flags & 0x10) != 0)
            isdefined(ci, :next) || break; ci = ci.next
        end
    end
    return nothing
end

toplevel(quote
    module OOLib
    using TraitWorld
    @trait_module
    export pubf, decl
    helper(x) = 1                             # internal: owner-only by the trait module's default
    pubf(x) = 2                               # exported: others may extend it
    decl(x) = 3                               # exported, and declared owner-only
    @owner_only decl
    useall(v::Vector{Any}) = helper(v[1]) + 1
    usepub(v::Vector{Any}) = pubf(v[1])
    end
    module OOThird
    import ..OOLib
    struct T end
    end
end)

@testset "owner-only functions" begin
    OOLib, OOThird = getglobal(Main, :OOLib), getglobal(Main, :OOThird)
    CC = Base.Compiler
    @test CC.is_owner_only(typeof(OOLib.helper))
    @test !CC.is_owner_only(typeof(OOLib.pubf))
    @test CC.is_owner_only(typeof(OOLib.decl))
    @test !CC.is_owner_only(typeof(sum))                     # Base's functions are not
    @test CC.is_fact_sig(Tuple{typeof(OOLib.helper), Any})
    @test !CC.is_fact_sig(Tuple{typeof(OOLib.pubf), Any})

    # a call of an owner-only function at an abstract signature is inferred: a fact, in the deep class
    v = Any[1.0]
    @test latest(OOLib.useall, v) == 2 && latest(OOLib.usepub, v) == 2
    rt, deep = code_of(OOLib.useall, Tuple{Vector{Any}})
    @test rt === Int && deep
    @test code_of(OOLib.usepub, Tuple{Vector{Any}})[1] === Any       # a run-time site

    # another package's method of it is a pirate's, at the package's own type too
    T3 = G(:OOThird, :T)
    @eval OOThird OOLib.helper(x::T) = 10
    m = latest(which, OOLib.helper, (T3,))
    @test !TraitWorld.owned_method(m)
    @test TraitWorld.sig_owners(Tuple{typeof(OOLib.helper), T3}) == Base.IdSet{Any}([OOLib])
    @eval OOThird OOLib.pubf(x::T) = 20                       # at an exported function: no pirate
    m2 = latest(which, OOLib.pubf, (T3,))
    @test TraitWorld.owned_method(m2)
    @eval OOThird OOLib.decl(x::T) = 30                       # at a declared one: a pirate
    m3 = latest(which, OOLib.decl, (T3,))
    @test !TraitWorld.owned_method(m3)
    foreach(Base.delete_method, (m, m2, m3))

    # by default it is followed, and reported where it ends code in the deep class
    @test latest(OOLib.useall, v) == 2
    n = length(TraitWorld.PIRATE_REPORTS)
    @test_logs (:warn, r"a pirate ended code compiled by facts.*helper.*OOLib\.useall") match_mode = :any @eval OOThird OOLib.helper(x::Float64) = 100
    @test length(TraitWorld.PIRATE_REPORTS) == n + 1
    @test latest(OOLib.useall, v) == 101
    Base.delete_method(latest(which, OOLib.helper, (Float64,)))
    @test latest(OOLib.useall, v) == 2

    # in strict mode it is refused where it would win at a fact of code compiled by facts
    TraitWorld.strict!(true)
    try
        e = thrown(:(@eval OOThird OOLib.helper(x::Float64) = 100))
        @test e isa PirateError
        @test latest(OOLib.useall, v) == 2
        # the owner's own method is a stakeholder's change: followed
        @test thrown(:(@eval OOLib helper(x::Float64) = 5)) === nothing
        @test latest(OOLib.useall, v) == 6
    finally
        TraitWorld.strict!(false)
    end
end

# Owner-only constructors (facts §1, §3; compiler §1.2): the constructor of a type that a trait module neither
# exports nor declares public, or that its owner declares `@owner_only`, takes methods from the owner only, so a
# call of it at any signature is a fact.
toplevel(quote
    module OOCtor
    using TraitWorld
    @trait_module
    export P, Q
    struct S; x::Any; end                     # internal: its constructor is owner-only
    struct P; x::Any; end                     # exported: others may add constructors
    struct Q; x::Any; end                     # exported, and declared owner-only
    @owner_only Q
    mks(v::Vector{Any}) = S(v[1])
    mkp(v::Vector{Any}) = P(v[1])
    end
end)

@testset "owner-only constructors" begin
    OOCtor, OOThird = getglobal(Main, :OOCtor), getglobal(Main, :OOThird)
    CC = Base.Compiler
    S, P, Q = G(:OOCtor, :S), G(:OOCtor, :P), G(:OOCtor, :Q)
    @test CC.is_owner_only(Type{S})
    @test !CC.is_owner_only(Type{P})
    @test CC.is_owner_only(Type{Q})
    @test !CC.is_owner_only(Type{Int})                       # Base's types are not
    @test CC.is_owner_only(Type{Core.Const})                 # the compiler's types in Core are declared
    @test CC.is_fact_sig(Tuple{Type{S}, Any})
    @test !CC.is_fact_sig(Tuple{Type{P}, Any})

    # a call of the constructor at an abstract signature is inferred: a fact, in the deep class
    v = Any[1.0]
    @test latest(OOCtor.mks, v) isa S && latest(OOCtor.mkp, v) isa P
    rt, deep = code_of(OOCtor.mks, Tuple{Vector{Any}})
    @test rt === S && deep
    @test code_of(OOCtor.mkp, Tuple{Vector{Any}})[1] === Any        # a run-time site

    # another package's constructor of it is a pirate's
    T3 = G(:OOThird, :T)
    @eval OOThird Main.OOCtor.S(x::T) = Main.OOCtor.S(1)
    m = latest(which, S, (T3,))
    @test !TraitWorld.owned_method(m)
    @test TraitWorld.sig_owners(Tuple{Type{S}, T3}) == Base.IdSet{Any}([OOCtor])
    @test occursin("`S` is a type of Main.OOCtor (neither exported nor declared `public`), so its constructor is owner-only",
                   TraitWorld._owner_only_what(Tuple{Type{S}, T3}))
    @eval OOThird Main.OOCtor.P(x::T) = Main.OOCtor.P(2)               # at an exported type: no pirate
    m2 = latest(which, P, (T3,))
    @test TraitWorld.owned_method(m2)
    @eval OOThird Main.OOCtor.Q(x::T) = Main.OOCtor.Q(3)               # at a declared one: a pirate
    m3 = latest(which, Q, (T3,))
    @test !TraitWorld.owned_method(m3)
    foreach(Base.delete_method, (m, m2, m3))
end

# The messages at a method of another module's owner-only function (traits §11.3, §12.2): the function, why it is
# owner-only, its owner, that only the owner adds methods whatever types they are for, and what the owner writes to
# let others extend it; never that the definer owns no type in the signature, nor to define it where a type is owned.
@testset "the messages at an owner-only function's pirate" begin
    OOLib = getglobal(Main, :OOLib)
    msg(e) = sprint(showerror, e)
    v = Any[1]                                # (the testset above gave the owner a method at Float64)
    @test latest(OOLib.useall, v) == 2
    # in a trait module (`no_pirates`), at the module's own type: OwnershipError
    e = thrown(:(module OOMine
        using TraitWorld, ..OOLib
        @trait_module
        struct Mine end
        OOLib.helper(::Mine) = 0
        end))
    @test e isa OwnershipError
    @test occursin("helper(::Mine) in Main.OOMine is a pirate, and the scope declares `no_pirates`", msg(e))
    @test occursin("`helper` is an owner-only function of Main.OOLib (neither exported nor declared `public`)", msg(e))
    @test occursin("only Main.OOLib adds methods to it, whatever types they are for", msg(e))
    @test occursin("Main.OOLib declares it `public` or exports it, or names Main.OOMine a joint owner (`@joint_owners`)", msg(e))
    @test !occursin("owns neither", msg(e))
    # a function declared `@owner_only`, exported: what the owner writes is not `public`
    e = thrown(:(module OOMine2
        using TraitWorld, ..OOLib
        @trait_module
        struct Mine end
        OOLib.decl(::Mine) = 0
        end))
    @test e isa OwnershipError
    @test occursin("`decl` is an owner-only function of Main.OOLib (declared `@owner_only`)", msg(e))
    @test occursin("Main.OOLib does not declare it `@owner_only`", msg(e))
    # the classic pirate's names the owners
    e = thrown(:(module OOMine3
        using TraitWorld
        @trait_module
        Base.count_ones(x::Vector{Int8}) = 0
        end))
    @test e isa OwnershipError
    @test occursin("Main.OOMine3 owns neither the function (owned by Julia) nor a type in each of its signatures (owned by Julia)", msg(e))
    # the report, by default
    logs, _ = Test.collect_test_logs() do
        @eval Main OOLib.helper(x::Float32) = 7
    end
    w = join((string(l.message) for l in logs if l.level == Base.CoreLogging.Warn), "\n")
    @test occursin("helper(::Float32)", w) && occursin("only Main.OOLib adds methods to it", w)
    @test !occursin("Define it where a type it is for is owned", w)
    Base.delete_method(latest(which, OOLib.helper, (Float32,)))
    @test latest(OOLib.useall, v) == 2
    # strict mode's PirateError: the method as a call, the same text
    TraitWorld.strict!(true)
    try
        e = thrown(:(@eval Main OOLib.helper(x::Float32) = 7))
        @test e isa PirateError
        @test occursin("strict mode refuses `helper(::Float32)`", msg(e))
        @test occursin("`helper` is an owner-only function of Main.OOLib", msg(e))
        @test occursin("Main.OOLib declares it `public` or exports it", msg(e))
        @test !occursin("Define it where a type it is for is owned", msg(e))
    finally
        TraitWorld.strict!(false)
    end
end

# A trait's operation is not owner-only by the default (traits §12.2; T-162): a member's package adds its method for its
# own type, exported or not, in a block or beside it; the operation's calls are typed by the contract. A module closes
# an operation with `@owner_only`. A method of an operation for a type the definer does not own, at a trait it does not
# own, stays a classic pirate. The operation is open from its declaration (a binding's flag, not a `public`
# declaration): in the module's body, and for a trait evaluated into a module after its end.
toplevel(quote
    module OOTr
    using TraitWorld
    @trait_module
    export OShape, CShape
    @trait OShape begin
        oarea(s::OShape)::Float64                 # not exported: open to members
    end
    const OPEN_AT_DECL = !Base.Compiler.is_owner_only(typeof(oarea))   # open in the module's body
    @trait CShape begin
        carea(s::CShape)::Float64
    end
    @owner_only carea                             # closed
    ohelper(x) = 1                                # not exported, no operation: owner-only
    useop(v::Vector{Any}) = oarea(v[1])
    precompile(useop, (Vector{Any},))             # compiled in the module's body, before its end
    usecontract(s::OShape) = oarea(s)
    @trait EShape begin
        eop(s::EShape)::Int
    end
    export EShape, eop                            # an operation exported after its `@trait`
    end
end)

@testset "a trait's operation is not owner-only by the default" begin
    OOTr = getglobal(Main, :OOTr)
    CC = Base.Compiler
    msg(e) = sprint(showerror, e)
    @test !CC.is_owner_only(typeof(OOTr.oarea))
    @test CC.is_owner_only(typeof(OOTr.carea))
    @test CC.is_owner_only(typeof(OOTr.ohelper))
    # open from its declaration, by the binding's flag: no `public` declaration is added
    @test OOTr.OPEN_AT_DECL
    @test !Base.ispublic(OOTr, :oarea) && !Base.ispublic(OOTr, :carea) && !Base.ispublic(OOTr, :ohelper)
    # a trait evaluated into the module after its end: its operation is open too
    Core.eval(OOTr, :(@trait LShape begin lop(s::LShape)::Int end))
    @test !CC.is_owner_only(typeof(G(:OOTr, :lop))) && !Base.ispublic(OOTr, :lop)
    @test Base.isexported(OOTr, :eop)
    # a member's package, a trait module: the operation's method in the block, and beside it
    e = thrown(:(module OOMem
        using TraitWorld, ..OOTr
        @trait_module
        struct Sq; s::Float64; end
        @implement OShape Sq begin
            oarea(q) = q.s^2
        end
        struct Ci; r::Float64; end
        OOTr.oarea(c::Ci) = 3.0 * c.r^2
        @implement OShape Ci
        end))
    @test e === nothing
    OOMem = getglobal(Main, :OOMem)
    Sq, Ci = G(:OOMem, :Sq), G(:OOMem, :Ci)
    @test latest(OOTr.usecontract, latest(Sq, 2.0)) == 4.0 && latest(OOTr.useop, Any[latest(Ci, 1.0)]) == 3.0
    @test TraitWorld.owned_method(latest(which, OOTr.oarea, (Sq,)))
    # its calls: at a value known by the trait typed by the contract; at a value of a type the code does not know a
    # run-time site, as for any function others extend
    @test only(Base.return_types(OOTr.usecontract, (Dynamic{OOTr.OShape},))) === Float64
    @test code_of(OOTr.useop, Tuple{Vector{Any}})[1] === Any
    # strict mode: a member's method of an open operation is a stakeholder's, followed
    TraitWorld.strict!(true)
    try
        @test thrown(:(module OOMemS
            using TraitWorld, ..OOTr
            @trait_module
            struct Tri; b::Float64; end
            @implement OShape Tri begin
                oarea(t) = t.b / 2
            end
            end)) === nothing
    finally
        TraitWorld.strict!(false)
    end
    # a method of the operation for a type the definer does not own, at a trait it does not own: a classic pirate
    e = thrown(:(module OOPir
        using TraitWorld, ..OOTr
        @trait_module
        OOTr.oarea(x::Float64) = x
        end))
    @test e isa OwnershipError
    @test occursin("oarea(::Float64) in Main.OOPir is a pirate", msg(e))
    @test occursin("owns neither the function (owned by Main.OOTr) nor a type in each of its signatures (owned by Julia)", msg(e))
    # a closed operation: the member's method is a pirate's, and the message says the module closed it
    e = thrown(:(module OOMemC
        using TraitWorld, ..OOTr
        @trait_module
        struct Sq; s::Float64; end
        @implement CShape Sq begin
            carea(q) = q.s^2
        end
        end))
    @test e isa OwnershipError
    @test occursin("`carea` is an operation of Main.OOTr.CShape that Main.OOTr declares `@owner_only`: only Main.OOTr adds methods to it", msg(e))
    @test occursin("Main.OOTr does not declare it `@owner_only`", msg(e))
    # an unexported function that is no operation stays owner-only
    e = thrown(:(module OOMemH
        using TraitWorld, ..OOTr
        @trait_module
        struct Sq; s::Float64; end
        OOTr.ohelper(::Sq) = 0
        end))
    @test e isa OwnershipError && occursin("`ohelper` is an owner-only function of Main.OOTr (neither exported nor declared `public`)", msg(e))
end

# The arguments that count (traits §12.2; compiler §1.2): `@owner_only store!(place, _, _...)` lets the owner of the place's
# type define a method, and nobody by the value's or an index's type. So a call is a fact where the place is known.
toplevel(quote
    module OOArgs
    using TraitWorld
    @trait_module
    export store!, both, Box1
    mutable struct Box1{T}; x::T; end
    store!(b::Box1, v, i...) = 1
    both(a, b, rest...) = 1
    @owner_only store!(place, _, _...)
    @owner_only both(a, _, rest...)
    put(b::Box1{Int}, v::Vector{Any}) = store!(b, v[1], v[1])
    end
    module OOValue
    import ..OOArgs
    struct V end
    struct P end
    end
end)

@testset "the arguments that count" begin
    OOArgs, OOValue = getglobal(Main, :OOArgs), getglobal(Main, :OOValue)
    CC = Base.Compiler
    F, B = typeof(OOArgs.store!), OOArgs.Box1
    @test CC.owner_arguments(F) == 0x01 && CC.owner_arguments(typeof(OOArgs.both)) == 0xfd
    @test !CC.is_owner_only(F)
    @test CC.is_fact_sig(Tuple{F, B{Int}, Any}) && CC.is_fact_sig(Tuple{F, B{Int}, Any, Vararg{Any}})
    @test !CC.is_fact_sig(Tuple{F, B, Any}) && !CC.is_fact_sig(Tuple{F, Any, Int}) && !CC.is_fact_sig(Tuple{F, Vararg{Any}})
    @test CC.is_fact_sig(Tuple{F, Union{B{Int},B{Float64}}, Any}) && CC.is_fact_sig(Tuple{F, Tuple{Any,B}, Any})
    @test CC.is_fact_sig(Tuple{typeof(OOArgs.both), Int, Any, Int}) && !CC.is_fact_sig(Tuple{typeof(OOArgs.both), Int, Int, Any})
    v = Any[1.0]
    @test latest(OOArgs.put, B{Int}(1), v) == 1
    @test code_of(OOArgs.put, Tuple{B{Int}, Vector{Any}}) == (Int, true)

    # whose method it is: by the place's type its owner's, by the value's or a tuple of one's own a pirate's
    V, P = G(:OOValue, :V), G(:OOValue, :P)
    @test TraitWorld.sig_owners(Tuple{F, B{P}, V}) == Base.IdSet{Any}([OOArgs, OOValue])
    @test TraitWorld.sig_owners(Tuple{F, Vector{P}, Int}) == Base.IdSet{Any}([OOArgs, :Julia, OOValue])
    own(sig) = (m = latest(which, OOArgs.store!, sig); r = TraitWorld.owned_method(m); Base.delete_method(m); r)
    @eval OOValue OOArgs.store!(b::P, v) = 2
    @test own((P, Int))
    @eval OOValue OOArgs.store!(b::Vector{P}, v) = 2
    @test own((Vector{P}, Int))
    @eval OOValue OOArgs.store!(b::Tuple{P}, v) = 2
    @test !own((Tuple{P}, Int))
    TraitWorld.strict!(true)
    try
        e = thrown(:(@eval OOValue OOArgs.store!(b::OOArgs.Box1, v::V) = 2))
        @test e === nothing || e isa PirateError              # (no code calls it at a `V`: nothing to refuse)
        e === nothing && Base.delete_method(latest(which, OOArgs.store!, (B, V)))
        e = thrown(:(@eval OOValue OOArgs.store!(b::OOArgs.Box1{Int}, v::Float64, i) = 2))
        @test e isa PirateError && occursin("only by a type at its first argument", sprint(showerror, e))
    finally
        TraitWorld.strict!(false)
    end
    for bad in (:(@owner_only store!(1)), :(@owner_only store!(a..., b)), :(@owner_only "x"))
        @test thrown(:(@eval OOArgs $bad)) isa ErrorException
    end
end
