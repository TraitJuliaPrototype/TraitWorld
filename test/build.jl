# `make_executable` and `make_library` (traits §16): what they take and refuse before a build. The
# builds themselves run in `experiments/implementation/w139/make.jl` (E-364): each is a process of its own.
using TraitWorld, Test

@testset "make_executable, make_library: the checks before a build" begin
    @test_throws ArgumentError make_executable(args -> 0, "x")                  # an anonymous function
    nomain(x::Int) = 0
    @test_throws ArgumentError make_executable(nomain, "x")                     # no method at Vector{String}
    @test_throws ArgumentError make_library([sin => (Float64, (Vector{Float64},))], "x")   # not C's
    @test_throws ArgumentError make_library([], "x")
    @test TraitWorld._c_compatible(Cint) && TraitWorld._c_compatible(Ptr{Cvoid}) && TraitWorld._c_compatible(Cstring)
    @test !TraitWorld._c_compatible(String) && !TraitWorld._c_compatible(Any)
    @test isfile(TraitWorld._juliac_buildscript())
end

@testset "a function written at the prompt: the session's definitions" begin
    inputs = ["using TraitWorld",
              "struct P; x::Float64; end",
              "x = 3",                                   # an assignment to a global: not replayed
              "f(p::P) = p.x + 1; println(f(P(1.0)))",   # a definition, then a call
              "function main(args::Vector{String})\n    println(Core.stdout, f(P(2.0)))\n    return 0\nend",
              "const K = 2",
              "@trait T begin\n    op(t::T)::Int\nend",
              "make_executable(main, \"out\")",
              "Base.@inline g(x) = x",
              "h = y -> y"]
    # (a statement taken from a line of several is printed from its expression: compared as parsed)
    same(a, b) = length(a) == length(b) && all(Base.remove_linenums!(Meta.parse(x)) == Base.remove_linenums!(Meta.parse(y)) for (x, y) in zip(a, b))
    defs, skipped = TraitWorld._definitions(inputs)
    @test same(defs, ["using TraitWorld", "struct P; x::Float64; end", "f(p::P) = p.x + 1",
                   "function main(args::Vector{String})\n    println(Core.stdout, f(P(2.0)))\n    return 0\nend",
                   "const K = 2", "@trait T begin\n    op(t::T)::Int\nend", "Base.@inline g(x) = x"])
    @test skipped == 4
    # what `main` depends on: `f` and `P`; not `K`, the trait `T` or `g`
    need, left = TraitWorld._needed_definitions(inputs, :main)
    @test same(need, ["using TraitWorld", "struct P; x::Float64; end", "f(p::P) = p.x + 1",
                      "function main(args::Vector{String})\n    println(Core.stdout, f(P(2.0)))\n    return 0\nend"])
    # a trait, its operation and the membership of a type reached; an unrelated type's membership is left out
    ins = ["@trait S begin\n    area(s::S)::Float64\nend", "struct A; end", "struct B; end",
           "@implement S A begin\n    area(a) = 1.0\nend", "@implement S B begin\n    area(b) = 2.0\nend",
           "main(args::Vector{String}) = (println(Core.stdout, area(A())); 0)"]
    need, left = TraitWorld._needed_definitions(ins, :main)
    @test need == [ins[1], ins[2], ins[4], ins[6]] && left == 2
    # a method for someone else's function is kept with the type it is for, and a method defined again once, the last
    ins = ["struct A2; end", "struct B2; end", "Base.show(io::IO, a::A2) = print(io, \"a\")", "Base.show(io::IO, b::B2) = print(io, \"b\")",
           "length(x::B2)::Int = 1", "main(args::Vector{String}) = (print(B2()); 1)", "main(args::Vector{String}) = (print(A2()); 0)"]
    foreach(t -> include_string(Main, t, "REPL[1]"), ins[[1, 2, 6]])
    need, left = TraitWorld._needed_definitions(ins, :main)
    @test need == ins[[1, 3, 7]] && left == 4
    # with no prompt and no file, the build has nothing to load
    Core.eval(Main, Meta.parse("__tw_noprompt_main(args::Vector{String}) = 0"))
    @test_throws ArgumentError make_executable(Main.__tw_noprompt_main, "x")
end

@testset "a struct whose text the session does not have, and what it does not write out" begin
    # each struct from its type, evaluated again, is the same
    for (i, t) in enumerate(["struct T1; a::Int; b::Vector{Union{Missing, Float64}}; end", "mutable struct T2{A<:Real, B} <: AbstractVector{B}; const a::A; @atomic b::Int; c; end",
                             "struct T3{N, T<:Tuple{Vararg{Int, N}}}; var\"a b\"::T; f::Val{:x}; end", "struct T4 end"])
        include_string(Main, t, "REPL[$i]")
        name = Symbol("T", i)
        T = @invokelatest getglobal(Main, name)
        m = Module(:Again)
        S = Core.eval(m, Expr(:toplevel, Meta.parse(TraitWorld._struct_text(name, T)), name))
        @test fieldnames(S) == fieldnames(T) && ismutabletype(S) == ismutabletype(T) && string(supertype(S)) == string(supertype(T))
        @test repr(S; context = :module => m) == repr(T; context = :module => Main)
        @test all(i -> isconst(S, i) == isconst(T, i) && Base.isfieldatomic(S, i) == Base.isfieldatomic(T, i), 1:fieldcount(Base.unwrap_unionall(T)))
        @test TraitWorld._same_struct(TraitWorld._inner_definition(Meta.parse(t)), T)
    end
    @test !TraitWorld._same_struct(Meta.parse("struct T1; a::Int; b::Vector{Float64}; end"), @invokelatest getglobal(Main, :T1))
    needed(ins...) = (foreach(t -> include_string(Main, t, "REPL[1]"), ins); @invokelatest TraitWorld._needed_definitions(collect(String, ins), :main))
    @test needed("eval(:(struct Made; a::Int; end))", "main(args::Vector{String}) = Made(1).a")[1][1] == "struct Made\n    a::getglobal(Core, :Int64)\nend"
    @test_throws "`level`, a variable of this session (`level = 3`)" needed("level = 3", "main(args::Vector{String}) = level")
    @test needed("main(args::Vector{String}) = (level = 4; level)")[1] == ["main(args::Vector{String}) = (level = 4; level)"]
    # an input that may be another session's: what this one holds decides
    input(t, n, ran) = TraitWorld._Input(t, n, ran, UInt(0))
    include_string(Main, "whose() = 1", "REPL[1]"); include_string(Main, "const W = 1; const V = [1]", "REPL[2]")
    ins = [input("whose() = 1", 1, false), input("const W = 1", 2, false), input("whose() = 2", 3, false), input("const W = 2", 4, false),
           input("main(args::Vector{String}) = whose() + W", 5, true)]
    need(ins; said = String[]) = (@invokelatest(TraitWorld._needed_definitions(ins, :main; said))[1], said)
    @test need(ins) == ([ins[1].text, ins[2].text, ins[5].text], String[])
    ins = [input("const V = [1]", 2, false), input("const V = [2]", 3, false), input("main(args::Vector{String}) = V[1]", 5, true)]
    @test need(ins[[1, 3]]) == ([ins[1].text, ins[3].text], [ins[1].text])
    @test_throws "may be another session's" need(ins)
    @test need([ins[1:2]; input("const V = [3]", 4, true); ins[3]]) == (["const V = [3]", ins[3].text], String[])
end

# `bundle = true`: what goes into a bundle and what is refused. The programs here are C's, linked by `cc`, that hold what
# Julia's image holds: the path of an `Artifacts.toml`, an artifact's hash, the names of the libraries. A Julia program's
# bundle runs in `experiments/implementation/gates/n270_a_program_to_give_away.jl`.
if Sys.islinux() && Sys.WORD_SIZE == 64 && Sys.which("cc") !== nothing
    @testset "a bundle's place" begin
        d = mktempdir()
        @test TraitWorld._product_path(joinpath(d, "p"), :exe, false) == joinpath(d, "p")
        @test TraitWorld._product_path(joinpath(d, "p"), :exe, true) == joinpath(d, "p", "bin", "p")
        @test TraitWorld._product_path(joinpath(d, "p/"), :lib, true) == joinpath(d, "p", "lib", "p.so")
        @test TraitWorld._product_path(joinpath(d, "p.so"), :lib, true) == joinpath(d, "p.so", "lib", "p.so")
        write(joinpath(d, "file"), "x")
        @test_throws ArgumentError TraitWorld._product_path(joinpath(d, "file"), :exe, true)
        @test_throws ArgumentError TraitWorld._product_path(d, :exe, true)          # a directory with other files is not replaced
        @test_throws ArgumentError TraitWorld._product_path(d, :exe, false)
    end

    @testset "a bundle: what the program names is in it, or refused by name" begin
        d = mktempdir()
        depot = joinpath(d, "depot"); pkg = mkpath(joinpath(d, "pkgs", "Small_jll"))
        write(joinpath(pkg, "Project.toml"), "name = \"Small_jll\"\n")
        hash(i) = string(i; base = 16, pad = 2)^20
        toml(entries...) = write(joinpath(pkg, "Artifacts.toml"), join("[[$n]]\ngit-tree-sha1 = \"$(hash(h))\"\nlazy = $lazy\n" for (n, h, lazy) in entries))
        clib(path, name, flags...) = (mkpath(dirname(path)); run(pipeline(`cc -shared -Wl,-soname,$name $(collect(String, flags)) -o $path -x c -`; stdin = IOBuffer("int $(first(split(name, '.')))(void) { return 1; }"))))
        # an artifact as a JLL package's: a library that needs another one of it, a link, a data file, and what serves building only
        a = mkpath(joinpath(depot, "artifacts", hash(0xa1)))
        clib(joinpath(a, "lib", "libtwo.so.1"), "libtwo.so.1")
        symlink("libtwo.so.1", joinpath(a, "lib", "libtwo.so"))
        clib(joinpath(a, "lib", "libone.so"), "libone.so", "-Wl,--no-as-needed", "-L$(joinpath(a, "lib"))", "-ltwo", "-Wl,--enable-new-dtags", "-Wl,-rpath,\$ORIGIN")
        foreach(f -> write(joinpath(mkpath(joinpath(a, dirname(f))), basename(f)), "x"), ("share/small/table.dat", "include/one.h", "lib/libone.a", "share/doc/one.txt"))
        b = mkpath(joinpath(depot, "artifacts", hash(0xb2)))
        clib(joinpath(d, "gone", "libgone.so"), "libgone.so")
        clib(joinpath(b, "lib", "libthree.so"), "libthree.so", "-Wl,--no-as-needed", "-L$(joinpath(d, "gone"))", "-lgone")

        # the bundle of a program that holds these texts, hashes and names of `ccall`'s libraries; its error's text where it is refused
        function bundled(texts...; hashes = (), ccalls = ())
            src = join(vcat(["const char t$i[] = $(repr(t));" for (i, t) in enumerate(texts)],
                            ["const unsigned char h$i[20] = {$(join(fill(h, 20), ','))};" for (i, h) in enumerate(hashes)],
                            ["void *c$i asm(\"ccalllib_$(replace(c, "." => "DOT."))$(i)23\"); const char n$i[] = \"$c\";" for (i, c) in enumerate(ccalls)],
                            ["int main(void) { return 0; }"]), "\n")
            prog = joinpath(d, "prog")
            run(pipeline(`cc -o $prog -x c -`; stdin = IOBuffer(src)))
            old = copy(DEPOT_PATH)
            try
                pushfirst!(empty!(DEPOT_PATH), depot)
                return dirname(dirname(TraitWorld._make_bundle(prog, joinpath(d, "out", "bin", "prog"), "cc")))
            catch e
                e isa BuildError || rethrow()
                @test !any(startswith(".bundle-"), readdir(d))
                return e.log
            finally
                append!(empty!(DEPOT_PATH), old)
            end
        end
        table = joinpath(pkg, "Artifacts.toml")

        toml(("Small", 0xa1, false))
        out = bundled(table, "libmpfr.so.6"; hashes = [0xa1])
        @test success(`$(joinpath(out, "bin", "prog"))`)
        lib = joinpath(out, "lib")
        private = isfile(joinpath(lib, "libjulia-internal.so.$(VERSION.major).$(VERSION.minor)")) ? lib : joinpath(lib, "julia")
        @test isfile(joinpath(private, "libmpfr.so.6")) && isfile(joinpath(private, "libgmp.so.10"))      # named, and needed by it
        @test !isfile(joinpath(private, "libblastrampoline.so.5"))                                        # named by nothing
        @test !any(contains(r"libLLVM|libjulia-codegen"), readdir(private))
        art = joinpath(out, "share", "julia", "artifacts", hash(0xa1))
        @test isfile(joinpath(art, "share", "small", "table.dat")) && readlink(joinpath(art, "lib", "libtwo.so")) == "libtwo.so.1"
        @test !ispath(joinpath(art, "include")) && !ispath(joinpath(art, "lib", "libone.a")) && !ispath(joinpath(art, "share", "doc"))
        # its own directory comes before `LD_LIBRARY_PATH`
        one = TraitWorld._elf(read(joinpath(a, "lib", "libone.so")))
        @test one.soname == "libone.so" && "libtwo.so.1" in one.needed && length(one.runpath) == 1
        @test isempty(TraitWorld._elf(read(joinpath(art, "lib", "libone.so"))).runpath)
        @test TraitWorld._product_path(out, :exe, true) == joinpath(out, "bin", "out")                     # an earlier bundle is replaced
        @test bundled(table; hashes = [0xa1]) == out
        write(joinpath(out, "bin", "result.csv"), "x")                                                     # not with somebody's file in it
        @test_throws "holds bin/result.csv" TraitWorld._product_path(out, :exe, true)
        rm(joinpath(out, "bin", "result.csv"))

        @test contains(bundled("x"; ccalls = ["libnowhere.so.1"]), "library libnowhere.so.1, which prog needs")
        @test contains(bundled("libopened.so.3"), "library libopened.so.3, which prog needs")
        @test isdir(bundled("x"; ccalls = ["libmpfr.so.6"]))
        mine = joinpath(d, "gone", "libgone.so")
        @test contains(bundled(mine), "library $mine, which ")
        toml(("Broken", 0xb2, false))
        @test contains(bundled(table; hashes = [0xb2]), "library libgone.so, which libthree.so needs")
        toml(("Small", 0xa1, false), ("Large", 0xc3, true))
        @test contains(bundled(table; hashes = [0xc3]), "artifact Large of Small_jll, which is lazy and not installed here")
        @test contains(bundled(table), "an artifact of Small_jll, which the program chooses when it runs (one of Large, Small)")
        @test isdir(out)                                                                                   # a refused build leaves the earlier bundle
    end
end
