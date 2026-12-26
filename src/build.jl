# Compiling ahead to a file (traits §16): `make_executable` and `make_library`. Each runs Julia's
# `juliac` build (`--trim`) in a process of its own and links its object. A build is closed
# (compiler §7.6): generic code is compiled for the members the program declares.

# A build's own process loads the program's file. Where that file calls `make_executable` or
# `make_library` itself, the call does nothing there: a script may build its own functions.
_in_build() = ccall(:jl_generating_output, Cint, ()) != 0

"A build that failed: the build's own report, as it printed it."
struct BuildError <: Exception
    what::String
    log::String
end
function Base.showerror(io::IO, e::BuildError)
    print(io, "BuildError: ", e.what)
    isempty(e.log) || print(io, "\n", e.log)
end

# the build script of `juliac`: an installed Julia has it under share/julia/juliac, a source build
# in its tree
function _juliac_buildscript()
    for p in (joinpath(Sys.BINDIR, Base.DATAROOTDIR, "julia", "juliac", "juliac-buildscript.jl"),
              joinpath(Sys.BINDIR, "..", "..", "test", "trimming", "juliac-buildscript.jl"),
              joinpath(Sys.BINDIR, "..", "..", "contrib", "juliac", "juliac-buildscript.jl"))
        isfile(p) && return abspath(p)
    end
    throw(BuildError("this Julia has no `juliac` build script (looked under $(Sys.BINDIR))", ""))
end

# where a function is written, for the build's process to load it: a file included into `Main`, or a
# package's module
function _source_of(@nospecialize(f), @nospecialize(tt), session = nothing)
    ms = methods(f, tt)
    isempty(ms) && throw(ArgumentError("$f has no method at $tt"))
    m = first(ms)
    mod = m.module
    root = Base.moduleroot(mod)
    name = nameof(f)
    (isdefined(mod, name) && getglobal(mod, name) === f) || throw(ArgumentError(
        "a build takes a function its process can name: $f is no global function of $mod (an anonymous function, a closure)"))
    if root === Main
        file = string(m.file)
        if !isfile(file)
            # written at the prompt: the build replays the session's definitions
            inputs = session === nothing ? _prompt_inputs() : _Input[_Input(t) for t in session]
            inputs === nothing && throw(ArgumentError(
                "$f is not written in a file ($file), and this session has no prompt whose inputs a build could replay. " *
                "Write it to a file and `include` it, or pass the inputs as `session`"))
            mod === Main || throw(ArgumentError("$f is defined in $mod, a module of `Main`: a build takes a function of `Main` or of a package"))
            said = String[]
            defs, skipped = _needed_definitions(inputs, name; said)
            isempty(said) || _runtime_site(() -> @warn string("the program holds what may be another session's: an input from before TraitWorld was loaded, or one that ended with an error, ",
                "and the prompt's history, which every open prompt writes to, does not say whose it is. If it is not this session's, enter the right one again: ", join(string.("`", said, "`"), ", ")))
            return (:session, defs, name, skipped)
        end
        mod === Main || throw(ArgumentError("$f is defined in $mod, a module of `Main`: a build takes a function of `Main` or of a package"))
        return (:file, abspath(file), nameof(f))
    end
    return (:package, Base.PkgId(root), (fullname(mod)..., nameof(f)))
end

_c_compatible(@nospecialize(T)) =
    T === Nothing || T === Cvoid || T === Cstring || T === Cwstring || (T isa DataType && T <: Ptr) ||
    (isbitstype(T) && T !== Union{})

function _load_lines(srcs)
    lines = String[]
    for s in unique(srcs)
        if s[1] === :session
            append!(lines, s[2])
        elseif s[1] === :file
            push!(lines, "include($(repr(s[2])))")
        else
            pkg = s[2]::Base.PkgId
            push!(lines, "const $(pkg.name) = Base.require(Base.PkgId(Base.UUID($(repr(string(pkg.uuid)))), $(repr(pkg.name))))")
        end
    end
    return unique(lines)
end
_ref(s) = s[1] === :package ? join(string.(s[3]), ".") : "Main.$(s[3])"
# a build's driver names the program whose own code asks to be fully typed: the entry method's module (rule 15;
# compiler §2.7)
_program_line(ref::String, tt::String) =
    "isdefined(Base.Compiler, :trim_program!) && Base.Compiler.trim_program!(which($ref, $tt).module)"

# a build's driver asks that the program's errors print (compiler §7.6), each error the check found unprintable by its name
function _error_lines(by_name::Vector{Any})
    lines = String["Base.Compiler.trim_errors!($(repr(_BUILD_ERRORS)))"]
    for (T, _) in by_name
        push!(lines, "Base.showerror(io::IO, e::$(_type_source(T))) = print(io, Base._built_name(e))")
    end
    return lines
end
# a type as an expression the build's process can read: each name from its package's module
_module_source(m::Module) = m === Main ? "Main" : m === Core ? "Core" : m === Base ? "Base" :
    Base.is_root_module(m) ? (id = Base.PkgId(m); "Base.loaded_modules[Base.PkgId(Base.UUID($(repr(string(id.uuid)))), $(repr(id.name)))]") :
    string(_module_source(parentmodule(m)), ".", nameof(m))
function _type_source(@nospecialize(T))
    T isa Union && return string("Union{", join((_type_source(t) for t in Base.uniontypes(T)), ", "), "}")
    T isa UnionAll && return string("(", _type_source(T.body), " where {", _variable_source(T.var), "})")
    T isa TypeVar && return string(T.name)
    T isa Core.TypeofVararg && return string("Vararg", isdefined(T, :T) ? string("{", _type_source(T.T), isdefined(T, :N) ? string(", ", _type_source(T.N)) : "", "}") : "")
    T isa DataType || return repr(T)
    s = string("getglobal(", _module_source(parentmodule(T)), ", ", repr(nameof(T)), ")")
    return isempty(T.parameters) ? s : string(s, "{", join((_type_source(p) for p in T.parameters), ", "), "}")
end

# The system image a build starts from: its rules are its output's, whatever the session's setting. Under the setting `all`
# (facts §13.2) the session's own image is the default one's neighbour, `sysfacts`, which without the setting fits no package's image.
function _build_image()
    img = unsafe_string(Base.JLOptions().image_file)
    name, ext = splitext(basename(img))
    return Base.JLOptions().compile_by_facts == 1 && name == "sysfacts" ? joinpath(dirname(img), "sys" * ext) : img
end

# a script that loads the packages this session has loaded, as far as the build's project has them
_load_session_packages() = string("for id in [", join((Base._pkg_str(Base.PkgId(m)) for m in Base.loaded_modules_array() if !Base.in_sysimage(Base.PkgId(m))), ", "),
    "]; try Base.require(id) catch end; end")

function _run_build(driver::String, out::String, kind::Symbol; project, trim::Symbol, keep::Bool, bundle::Bool = false)
    dir = dirname(driver)
    obj = joinpath(dir, "program-o.a")
    log = joinpath(dir, "build.log")
    julia = joinpath(Sys.BINDIR, Base.julia_exename())
    lib = abspath(joinpath(Sys.BINDIR, "..", "lib"))
    start = `$julia -t 1 -J $(_build_image()) --compile-by-facts=no $(bundle ? _bundle_target() : String[]) --startup-file=no --history-file=no --project=$project`
    output = `--output-o $obj --output-incremental=no --strip-ir --strip-metadata --experimental
              --trim=$(replace(string(trim), "_" => "-")) $(_juliac_buildscript()) $driver
              $(kind === :exe ? "--output-exe" : "--output-lib") true`
    build(images) = (ok = success(pipeline(ignorestatus(`$start --compiled-modules=$images $output`); stdout = log, stderr = log)); (ok, read(log, String)))
    # A process that writes a whole image makes no package's image, and does not initialize a package it loads from its source:
    # LinearAlgebra has no BLAS then, and a package that calls it while it loads ends the process with signal 11, in Julia
    # too. So the images are made first where one is missing.
    ok, text = build("strict")
    if !ok && occursin("Precompiled image ", text)
        _runtime_site(() -> @info "the build has no images of this session's packages in its own setting yet: they are made first, once")
        success(pipeline(ignorestatus(`$start -e $(_load_session_packages())`); stdout = log, stderr = log))
        ok, text = build("yes")
    end
    if !ok || !isfile(obj)
        n = count("\nError #", "\n" * text)
        what = n > 0 ? "the build refuses $n call$(n == 1 ? "" : "s") it cannot resolve; the program is not fully typed there" :
                       "the build's process failed"
        keep || rm(dir; recursive = true, force = true)
        throw(BuildError(what, text))
    end
    cfg = joinpath(Sys.BINDIR, Base.DATAROOTDIR, "julia", "julia-config.jl")
    flags = split(read(`$julia --startup-file=no $cfg --ldflags --ldlibs`, String))
    cc = get(ENV, "CC", "cc")
    linked = bundle ? joinpath(dir, basename(out)) : out
    link = bundle ? _bundle_link(cc, obj, linked, kind, lib, flags) : kind === :exe ?
        `$cc -o $out -Wl,--whole-archive $obj -Wl,--no-whole-archive -lm -L$lib -L$(joinpath(lib, "julia")) -Wl,-rpath,$lib -Wl,-rpath,$(joinpath(lib, "julia")) $flags -ljulia-internal` :
        `$cc -shared -o $out -Wl,--whole-archive $obj -Wl,--no-whole-archive -lm -L$lib -L$(joinpath(lib, "julia")) -Wl,-rpath,$lib -Wl,-rpath,$(joinpath(lib, "julia")) $flags -ljulia-internal`
    lok = success(pipeline(ignorestatus(link); stdout = log, stderr = log, append = true))
    lok && isfile(linked) || (t = read(log, String); keep || rm(dir; recursive = true, force = true);
                              throw(BuildError("linking failed", t)))
    try
        bundle ? _make_bundle(linked, out, cc) : _say_needs(out)
    finally
        keep || rm(dir; recursive = true, force = true)
    end
    return out
end

# what a build refuses, in a line
function _refused(r::FullyTypedReport)
    m = length(r.nomethods)
    parts = [isempty(r.sites) ? "" : _refused_count(r), m == 0 ? "" : string(m, m == 1 ? " call has" : " calls have", " no method at the types known"),
             isempty(r.raising) ? "" : _raising_count(r)]
    return join(filter(!isempty, parts), ", and ")
end
# the driver's report of an error that leaves the program, checked with it (`_build_base` defines it)
_beside_main() = (_build_base(); Any[Tuple{typeof(_built(Base, :_built_report)),Base.RefValue{Exception}}])

# A program builds exactly where its entry is fully typed (traits §14, §16): the build's check runs in
# the session first, and a program that is not fully typed is refused here, with the report.
function _check_before_build(@nospecialize(f), @nospecialize(argtypes::Tuple); beside::Vector{Any} = Any[])
    r = fully_typed_by_type(Base.signature_type(f, argtypes); beside)
    if isfullytyped(r)
        ts = Any[x[1] for x in r.by_name]
        isempty(ts) || _runtime_site(() -> @warn string("the program prints ", join(ts, ", "), " by its type and message: ",
            "its `showerror` is not fully typed (`fully_typed(showerror, (IO, ", ts[1], "))` says where)"))
        isempty(r.given) || _runtime_site(() -> @info string(_callform(Tuple{Core.Typeof(f), argtypes...}), " is fully typed", _given(r), " (`fully_typed` lists them)"))
        return r
    end
    what = _refused(r)
    # (the report without its head, which is the error's)
    text = split(sprint(show, MIME"text/plain"(), r), '\n'; limit = isempty(r.sites) && !isempty(r.nomethods) ? 2 : 3)
    throw(BuildError("$(_callform(Tuple{Core.Typeof(f), argtypes...})) is not fully typed: $what", String(last(text))))
end

"""
    make_executable(main, path; project = Base.active_project(), trim = :safe, keep = false, bundle = false, quick = false) -> path

Write an executable of `main(args::Vector{String})` at `path` (traits §16), by `juliac --trim`. The
build is closed: generic code at traits is compiled for the members the program declares. A program
whose calls are all resolved when compiled gives a binary without a compiler in it; a call the build
cannot resolve raises `BuildError` with the build's report. `trim` is `:safe` or `:unsafe_warn`; `keep`
keeps the build's directory.

`main` is a function of a package, or of `Main`. Written in a file, the build's process loads that
file. Written at the prompt, the build replays the definitions `main` depends on, from the prompt's
inputs, in their order: `main`'s own, and those of every function, type, constant and trait it
mentions, and so on; the memberships of the types reached, and the methods they give to others' functions;
the imports. A struct that a macro or `eval` made is replayed as the session holds it. A variable, or a
function that no input writes out, is refused by name. `session` gives the inputs in place of the prompt's.

With `bundle = true`, `path` is a directory to give away: `path/bin/<name>` is the program, and beside it is
every library and artifact it uses, found by relative paths. It runs where there is no Julia: on Linux of the
same architecture, with the glibc the build names or a later one. The system's fonts are not in it. What the
program uses and the bundle cannot hold (a library of the system, an artifact chosen only when the program
runs) is refused with its name. Without `bundle` the program runs only with this Julia and this depot.

With `quick = true` the program is written in a second or two and not trimmed: a build for the work. `path` is a script
that starts this Julia on the program's image (in `path.quick/`) and on one image of all its packages. The first quick
build has that image written in the background, to `quick/` in the depot; it is some 300 MB, three are kept, and
deleting the directory is safe. A program that is not fully typed is built too, with a warning, for Julia's compiler
is there when it runs. No C compiler is needed. `trim` has no meaning then, and `project` is the session's.
"""
function make_executable(@nospecialize(main), path::AbstractString; project = Base.active_project(),
                         trim::Symbol = :safe, keep::Bool = false, session = nothing, bundle::Bool = false,
                         quick::Bool = false)
    _in_build() && return abspath(path)
    out = _product_path(path, :exe, bundle)
    hasmethod(main, Tuple{Vector{String}}) ||
        throw(ArgumentError("make_executable takes a function with a method `main(args::Vector{String})`"))
    rt = Base.infer_return_type(main, Tuple{Vector{String}})
    rt === Union{} && _check_before_build(main, (Vector{String},))     # (it never returns: where a call can only raise, that is why)
    rt <: Union{Integer,Nothing} && rt !== Union{} ||
        throw(ArgumentError("`main(args::Vector{String})` returns an exit code, an integer; it infers $rt"))
    src = _source_of(main, Tuple{Vector{String}}, session)
    if quick
        project == Base.active_project() || throw(ArgumentError("`quick = true` builds in the session's project"))
        return _make_quick(main, out, src; bundle, keep)
    end
    r = _check_before_build(main, (Vector{String},); beside = _beside_main())
    src[1] === :session && src[4] > 0 &&
        _runtime_site(() -> @info "make_executable: the build replays the $(length(src[2])) definitions of the session that $(src[3]) depends on; $(src[4]) other statements are not replayed")
    dir = mktempdir(; cleanup = false)
    driver = joinpath(dir, "driver.jl")
    open(driver, "w") do io
        foreach(l -> println(io, l), _load_lines([src]))
        bundle && foreach(l -> println(io, l), _bundle_lines())
        # the program asks to be fully typed: its own code's calls that no method takes are refused (rule 15)
        println(io, _program_line(_ref(src), "Tuple{Vector{String}}"))
        foreach(l -> println(io, l), _error_lines(r.by_name))
        # `juliac` builds `Main.main`, marked as the program's entry
        if src[1] !== :package && src[3] === :main
            println(io, "(@main)")
        else
            println(io, "function (@main)(args::Vector{String})::Cint\n    r = $(_ref(src))(args)\n    return r === nothing ? Cint(0) : Cint(r)\nend")
        end
        # the build script's call of the program: an error that leaves it prints as one line, and the program ends with 1
        println(io, "__program(args::Vector{String}) = Base._built_main($(_ref(src)), args)")
    end
    _run_build(driver, out, :exe; project, trim, keep, bundle)
    bundle || _remove_files_beside(out)              # a quick program's, whose place this one takes
    return out
end

"""
    make_library(functions, path; project = Base.active_project(), trim = :safe, keep = false, bundle = false) -> path

Write a shared library at `path` (traits §16) that exports each function of `functions` under its
name, with C's calling convention. `functions` lists `f => (R, (A...))`: the function, its result
type and its argument types, each a type C can pass (a bits type, a pointer, `Cstring`, `Nothing`).
Each function is one of `Main` written in a file, or of a package. Built as `make_executable` builds.
With `bundle = true`, `path` is a directory that holds `lib/<name>.so` and all it uses.
"""
function make_library(functions, path::AbstractString; project = Base.active_project(),
                      trim::Symbol = :safe, keep::Bool = false, session = nothing, bundle::Bool = false)
    _in_build() && return abspath(path)
    out = _product_path(path, :lib, bundle)
    srcs = Any[]
    decls = String[]
    by_name = Any[]
    for (f, sig) in functions
        R, A = sig
        A isa Tuple || throw(ArgumentError("$f => (R, (A...)): the argument types as a tuple"))
        for T in (R, A...)
            _c_compatible(T) || throw(ArgumentError("$f: $T cannot be passed to or from C"))
        end
        hasmethod(f, Tuple{A...}) || throw(ArgumentError("$f has no method at $(Tuple{A...})"))
        rt = Base.infer_return_type(f, Tuple{A...})
        rt <: R || throw(ArgumentError("$f at $(Tuple{A...}) infers its result as $rt, declared $R"))
        s = _source_of(f, Tuple{A...}, session)
        union!(by_name, _check_before_build(f, A).by_name)
        push!(srcs, s)
        name = string(s[1] === :package ? last(s[3]) : s[3])
        push!(decls, "Base._ccallable($(repr(name)), $R, Tuple{typeof($(_ref(s))), $(join(string.(A), ", "))$(isempty(A) ? "" : ",")})")
    end
    isempty(decls) && throw(ArgumentError("make_library takes at least one function"))
    dir = mktempdir(; cleanup = false)
    driver = joinpath(dir, "driver.jl")
    open(driver, "w") do io
        foreach(l -> println(io, l), _load_lines(srcs))
        bundle && foreach(l -> println(io, l), _bundle_lines())
        for (s, (f, sig)) in zip(srcs, functions)
            println(io, _program_line(_ref(s), "Tuple{$(join(string.(sig[2]), ", "))$(length(sig[2]) == 1 ? "," : "")}"))
        end
        foreach(l -> println(io, l), _error_lines(by_name))
        foreach(l -> println(io, l), decls)
    end
    return _run_build(driver, out, :lib; project, trim, keep, bundle)
end
