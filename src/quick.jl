# A binary in a second or two, for the work (traits §16): `make_executable(main, path; quick = true)`. Nothing is trimmed.
# The program's own code is written as a package image over one *prepared image* of Julia and the packages, and a small
# script starts this Julia on the two. The trimmed build stays the one to give away.
#
# - The program: `path`, the script, and `path.quick/`, the program's image and the list of what is loaded before it.
# - The prepared image: one for a set of packages at their builds, in the depot under `quick/`. A first quick build asks
#   for it, and a process of its own writes it in the background; until it is there, the program's image goes over the
#   packages' own images. It is used only where every package it holds is still the build it was written from (`_fresh`).
# - The check of `main` runs in the session as before a trimmed build. It names every instance the program reaches; those
#   that no image holds are compiled into the program's, so that nothing is compiled when it runs. Code that is not fully
#   typed builds as well, for Julia's compiler is there when the program runs, and the build says what a trimmed one refuses.
#
# The process that writes an image, its file's checksums, the lock and the detached writer are those of Julia's own package
# images and session store (`base/loading.jl`, `base/sessionstore.jl`).

const _Images = Base.SessionStore
const _QUICK_FORMAT = "quick 1"
# the images kept: a prepared image is some 300 MB, and an edit of a package makes a new one
const _QUICK_KEEP = 3

# ---- what the program loads --------------------------------------------------------------------------

# the packages that the `using`s and `import`s of `ex` name, and those of the files it includes by a literal path
function _imported!(out::Set{Base.PkgId}, @nospecialize(ex), dir::String)
    ex isa Expr || return out
    if ex.head in (:using, :import)
        for a in ex.args
            while a isa Expr && a.head in (:(:), :as)
                a = a.args[1]
            end
            a isa Expr && a.head === :. && a.args[1] isa Symbol && a.args[1] !== :. || continue
            id = Base.identify_package(String(a.args[1]))
            id === nothing || push!(out, id)
        end
    elseif ex.head === :call && ex.args[1] === :include && length(ex.args) == 2 && ex.args[2] isa String
        _imported_file!(out, joinpath(dir, ex.args[2]))
    else
        foreach(a -> _imported!(out, a, dir), ex.args)
    end
    return out
end
_imported_file!(out::Set{Base.PkgId}, file::String) =
    isfile(file) ? _imported!(out, Meta.parseall(read(file, String); filename = file), dirname(file)) : out

# the packages a program asks for by name, without those in Julia's own image; for a program that is a package, its
# dependencies: the package itself changes with each edit
function _roots(@nospecialize(src))
    out = Set{Base.PkgId}()
    if src[1] === :session
        foreach(t -> _imported!(out, Meta.parse(t; raise = false), pwd()), src[2])
    elseif src[1] === :file
        _imported_file!(out, src[2])
    else
        for m in _package_deps(Base.loaded_modules[src[2]])
            push!(out, Base.PkgId(m::Module))
        end
    end
    return sort!(filter!(id -> !Base.in_sysimage(id), collect(out)); by = string)
end

# ---- a method defined again ----------------------------------------------------------------------------
#
# A session defines a function again where the user edits it. An image holds one definition of a method: Julia refuses
# another while it writes one. So of the statements that define the same signatures, the last is written.

# the definition in a statement, without the macros and the documentation around it
function _definition_in(@nospecialize(ex))
    while ex isa Expr && ex.head === :macrocall
        i = findlast(_is_session_definition, ex.args)
        i === nothing && return nothing
        ex = ex.args[i]
    end
    return ex isa Expr && ex.head in (:function, :(=)) && _is_session_definition(ex) ? ex : nothing
end

# the signatures of the methods it defines, as types of `mod`; none where it defines no method or its types are not known there
function _signatures(@nospecialize(ex), mod::Module)
    def = _definition_in(ex)
    def === nothing && return Any[]
    sig, vars = def.args[1], Any[]
    while sig isa Expr && sig.head in (:where, :(::))
        sig.head === :where && prepend!(vars, sig.args[2:end])
        sig = sig.args[1]
    end
    sig isa Expr && sig.head === :call || return Any[]
    f = sig.args[1]
    F = f isa Expr && f.head === :(::) ? f.args[end] : f isa Expr && f.head === :curly ? :($Type{$f}) : :($(Core.Typeof)($f))
    types, fewest = Any[], -1               # `fewest`: the arguments before the first with a default
    for a in sig.args[2:end]
        a isa Expr && a.head === :parameters && continue
        a isa Expr && a.head === :macrocall && (a = a.args[end])                     # `@nospecialize`
        if a isa Expr && a.head in (:kw, :(=))
            fewest < 0 && (fewest = length(types))
            a = a.args[1]
        end
        rest = a isa Expr && a.head === :...
        rest && (a = a.args[1])
        T = a isa Expr && a.head === :(::) ? a.args[end] : Any
        push!(types, rest ? :($Vararg{$T}) : T)
    end
    out = Any[]
    for n in (fewest < 0 ? length(types) : fewest):length(types)
        T = Expr(:curly, Tuple, F, types[1:n]...)
        isempty(vars) || (T = Expr(:where, T, vars...))
        push!(out, try Core.eval(mod, T) catch; return Any[] end)
    end
    return out
end

"The definitions of a session, each method once: the last definition of its signature."
function _last_definitions(defs::Vector{String}, mod::Module)
    later = Any[]
    keep = trues(length(defs))
    for i in reverse(eachindex(defs))
        sigs = _signatures(Meta.parse(defs[i]; raise = false), mod)
        again = count(S -> any(T -> S == T, later), sigs)
        keep[i] = again == 0 || again < length(sigs)
        again == 0 || !keep[i] || throw(BuildError("a package image holds one definition of a method, and a later definition takes the place of some of this one's methods, not of all; build without `quick`, or define it again", defs[i]))
        append!(later, sigs)
    end
    return defs[keep]
end

# ---- the prepared image ------------------------------------------------------------------------------

"A package in a prepared image: its build, where its own image and its source are."
struct _Held
    id::Base.PkgId
    build::UInt128
    cache::String
    source::String
end
"A prepared image: what a program must ask for to get it, and every package in it."
struct _Prepared
    dir::String
    julia::String
    roots::Vector{Base.PkgId}
    held::Vector{_Held}
end
_image(p::_Prepared) = joinpath(p.dir, "image.so")

_quick_dir(depot = first(DEPOT_PATH)) = joinpath(depot, "quick", "v$(VERSION.major).$(VERSION.minor)")

# This Julia: its files, the processor and the settings its images are made with. (A Julia built again in place has the
# same version: its files are another's.)
function _this_julia()
    files = String[unsafe_string(Base.JLOptions().image_file)]
    append!(files, sort!(filter!(contains("libjulia"), Base.Libc.Libdl.dllist())))
    seen = join((string(f, " ", filesize(f), " ", mtime(f)) for f in files), "; ")
    return string(VERSION, " ", Base.GIT_VERSION_INFO.commit, "; ", seen, "; ", Sys.CPU_NAME, " ", _Images.cpu_target(), " ", _Images.flagtext())
end

# the settings of this session a process that writes or runs an image is started with
_quick_flags() = filter!(a -> !any(p -> startswith(a, p), ("-J", "--color", "--startup-file", "--history-file")), collect(String, Base.julia_cmd().exec[2:end]))

_idtext(id::Base.PkgId) = string(something(id.uuid, "-"), " ", id.name)
_readid(u, n) = Base.PkgId(u == "-" ? nothing : Base.UUID(u), String(n))
_project_time(source::String) = (d = dirname(dirname(source)); maximum(f -> mtime(joinpath(d, f)), ("Project.toml", "JuliaProject.toml")))

function _write_record(p::_Prepared)
    io = IOBuffer()
    println(io, _QUICK_FORMAT, "\n", p.julia)
    foreach(id -> println(io, "asked ", _idtext(id)), p.roots)
    foreach(h -> println(io, "holds ", _idtext(h.id), "\t", string(h.build; base = 16), "\t", _project_time(h.source), "\t", h.cache, "\t", h.source), p.held)
    _Images.atomic_write(joinpath(p.dir, "record"), String(take!(io)))
end
# the prepared image in `dir`, where it is this Julia's and its record is whole
function _read_record(dir::String)
    f = joinpath(dir, "record")
    isfile(f) || return nothing
    lines = readlines(f)
    length(lines) >= 2 && lines[1] == _QUICK_FORMAT && lines[2] == _this_julia() || return nothing
    p = _Prepared(dir, lines[2], Base.PkgId[], _Held[])
    for l in @view lines[3:end]
        if startswith(l, "asked ")
            push!(p.roots, _readid(split(l, ' ')[2:3]...))
        else
            id, build, t, cache, source = split(l, '\t')
            parse(Float64, t) == _project_time(String(source)) || return nothing
            push!(p.held, _Held(_readid(split(id, ' ')[2:3]...), parse(UInt128, build; base = 16), cache, source))
        end
    end
    return p
end

# Whether a new process in this project would load the package `h` as the build it names: the project resolves it to the
# same source, and its own image is valid by Julia's rules (the source files, the preferences, the settings, the processor).
# The checksums of whole files are for a file that is loaded; this one is not.
_fresh(h::_Held) = Base.locate_package(h.id) == h.source &&
    Base.stale_cachefile(h.id, h.build, h.source, h.cache; ignore_loaded = true, verify_checksums = false) !== true
function _all_fresh(held::Vector{_Held})
    @lock Base.require_lock begin
        own = Base.LOADING_CACHE[] === nothing      # (the project's files are read once for all packages)
        own && (Base.LOADING_CACHE[] = Base.LoadingCache())
        try
            return all(_fresh, held)
        finally
            own && (Base.LOADING_CACHE[] = nothing)
        end
    end
end

"The prepared image for a program that asks for `roots`, or nothing."
function _find_prepared(roots::Vector{Base.PkgId})
    for depot in DEPOT_PATH, d in (isdir(_quick_dir(depot)) ? readdir(_quick_dir(depot); join = true) : String[])
        p = _read_record(d)
        p === nothing && continue
        p.roots == roots && _all_fresh(p.held) || continue
        try touch(joinpath(d, "record")) catch end          # the least recently used go first
        return p
    end
    return nothing
end

# ---- the program's image -----------------------------------------------------------------------------

# The names a process gives the program's own module: the program is written as a module `Main` of its own, for that is
# what its code was at the prompt or in the file. What prints a name prints it as there.
const _QUICK_MAIN = Base.PkgId(Base.UUID("9d0c5b86-51f5-4c1c-9f0e-6b3f0f8f2a11"), "Main")

# The source of the program's image: its definitions, then the part that starts it and compiles it (`quick_program.jl`)
function _quick_source(@nospecialize(src))
    io = IOBuffer()
    println(io, "module Main")
    foreach(l -> println(io, l), _load_lines(Any[src]))
    println(io, "const var\"#main\" = ", _ref(src))
    println(io, "include($(repr(joinpath(@__DIR__, "quick_program.jl"))))")
    println(io, "end")
    return String(take!(io))
end

# The packages the program's module may load by name: what this session resolves them to. (The last environment of its
# process: Julia looks for a package's source in the environments up to the one that names it.)
function _quick_project(roots::Vector{Base.PkgId})
    deps = Dict{String,Base.UUID}()
    for env in Base.load_path()
        f = Base.env_project_file(env)
        f isa String || continue
        for (n, u) in get(Base.parsed_toml(f), "deps", Dict{String,Any}())
            get!(deps, n, Base.UUID(u))
        end
    end
    for id in Iterators.flatten((roots, keys(Base.loaded_modules)))
        id.uuid === nothing || haskey(deps, id.name) || Base.identify_package(id.name) != id || (deps[id.name] = id.uuid)
    end
    return string("name = \"Main\"\nuuid = \"", _QUICK_MAIN.uuid, "\"\n[deps]\n", (string(n, " = \"", u, "\"\n") for (n, u) in sort!(collect(deps); by = first))...)
end

# What a run of the program calls, as statements, where no image of this session holds its code: the instances the check of
# the program reached, and those they call that the build inlines (this program is compiled as a session is, which may call
# them). Where the build has a method in place of one of Base's, the statement finds Base's. The build compiles one instance
# for every stream, at `IO`; a session one for each type of stream, and here the streams of a process are the types that
# `stdout` has: a file, a pipe, a terminal, each also with the settings (`IOContext`) that printing a value's parts gives it.
const _STREAMS = (IOStream, Base.PipeEndpoint, Base.TTY)
_is_stream(@nospecialize(p)) = p === IO || p === IOContext || p === IOContext{IO}
function _quick_statements(sigs::Vector{Any})
    keep = get(_CHECKS_KEPT, _build_base(), nothing)
    keep === nothing && return String[]
    world = Base.get_world_counter()
    out, texts = String[], IdDict{Any,String}()
    seen = IdSet{Any}()
    function ask(mi::Core.MethodInstance)
        mi in seen && return nothing
        push!(seen, mi)
        m = mi.def
        (m isa Method && !_compiled_in_image(mi)) || return nothing
        T = mi.specTypes
        if T isa DataType && any(_is_stream, T.parameters)
            for S in _STREAMS, C in (IO in T.parameters ? (S, IOContext{S}) : (S,))
                push!(out, _statement(Tuple{Any[p === IO ? C : _is_stream(p) ? IOContext{S} : p for p in T.parameters]...}, texts))
            end
        else
            push!(out, _statement(T, texts))
        end
        return nothing
    end
    for mi in _instances(sigs, world), ci in _reached_codes(keep::CC.ClosedCheck, mi::Core.MethodInstance, world)
        ask(CC.get_ci_mi(ci::Core.CodeInstance))
        isdefined(ci, :edges) || continue
        for e in ci.edges
            e isa Core.CodeInstance ? ask(CC.get_ci_mi(e)) : e isa Core.MethodInstance && ask(e)
        end
    end
    return out
end
# whether the machine code of `ci` is in an image (the instance alone may be: then a process compiles it at its first call)
_native_in_image(ci::Core.CodeInstance) = ci.flags & 0x04 != 0            # `JL_CI_FLAGS_FROM_IMAGE`
function _compiled_in_image(mi::Core.MethodInstance)
    isdefined(mi, :cache) || return false
    ci = mi.cache
    while true
        ci.owner === nothing && ci.max_world == typemax(UInt) && _native_in_image(ci) && return true
        isdefined(ci, :next) || return false
        ci = ci.next
    end
end
# An instance as a statement. (`show` looks through every module for an alias of each type inside a type: half a
# millisecond an instance, for thousands. Here a type is its name and its parameters, and each is written once.)
_statement(@nospecialize(T), texts::IdDict{Any,String}) = string("precompile(", _typetext(T, texts), ")")
function _typetext(@nospecialize(T), texts::IdDict{Any,String})
    haskey(texts, T) && return texts[T]
    text = if T isa DataType && !isempty(T.parameters)
        string(sprint(Base.show_type_name, T.name; context = :module => _Images.PrintContext), "{", _typetexts(collect(Any, T.parameters), texts), "}")
    elseif T isa Tuple
        string("(", _typetexts(Any[getfield(T, i) for i in 1:nfields(T)], texts), nfields(T) == 1 ? ",)" : ")")
    elseif T isa UnionAll && _is_short(T)
        string(sprint(Base.show_type_name, Base.unwrap_unionall(T).name; context = :module => _Images.PrintContext), "{", _typetexts(_first_parameters(T), texts), "}")
    elseif T isa Core.TypeofVararg && isdefined(T, :T) && !(T.T isa TypeVar)
        string("Vararg{", _typetext(T.T, texts), isdefined(T, :N) ? string(", ", _typetext(T.N, texts)) : "", "}")
    else
        replace(sprint(show, T; context = :module => _Images.PrintContext), '\n' => ' ')
    end
    return texts[T] = text
end
# `A{X}` for a type of two parameters, as `NamedTuple{(:a,)}`
_first_parameters(T::UnionAll) = (ps = Base.unwrap_unionall(T).parameters; Any[ps[i] for i in 1:length(ps) if !(ps[i] isa TypeVar)])
function _is_short(T::UnionAll)
    D = Base.unwrap_unionall(T)
    D isa DataType && D.name !== Tuple.name || return false
    ps = _first_parameters(T)
    return !isempty(ps) && !any(p -> p isa Type && Base.has_free_typevars(p), ps) && try Core.apply_type(D.name.wrapper, ps...) === T catch; false end
end
_typetexts(ps::Vector{Any}, texts::IdDict{Any,String}) = join(String[_typetext(p, texts) for p in ps], ", ")

# A process that writes a package image: it includes `source` as the package `id`, over the image `over`. The statements
# come to it on its standard input.
function _image_process(id::Base.PkgId, source::String, over::String, out::String, load_path::Vector{String}, log)
    code = """
        empty!(Base.EXT_DORMITORY)
        Base.include_package_for_output($(Base._pkg_str(id)), $(repr(source)), $(repr(abspath.(DEPOT_PATH))), $(repr(abspath.(Base.DL_LOAD_PATH))),
            $(repr(load_path)), Pair{Base.PkgId,UInt128}[], nothing)"""
    cmd = `$(joinpath(Sys.BINDIR, Base.julia_exename())) $(_quick_flags()) -J$over -t1 --startup-file=no --history-file=no
           --output-ji $out.ji --output-o $out.o --output-incremental=yes --warn-overwrite=no -e $code`
    cmd = addenv(cmd, "OPENBLAS_NUM_THREADS" => "1", "JULIA_NUM_THREADS" => "1", "JULIA_SESSION_STORE" => "0")
    return open(pipeline(cmd; stdout = "$out.loaded", stderr = log), "w")
end

# the object linked, and the checksums Julia asks a package image for (as `Base.compilecache`)
function _finish_image(out::String)
    Base.Linking.link_image("$out.o", "$out.so")
    rm("$out.o")
    sum_so = open(Base._crc32c, "$out.so", "r")
    open("$out.ji", "r+") do f
        seekend(f); write(f, sum_so)
        seekstart(f); write(f, Base._crc32c(f))
    end
    return nothing
end

# ---- the build ---------------------------------------------------------------------------------------

function _make_quick(@nospecialize(main), out::String, @nospecialize(src); bundle::Bool, keep::Bool)
    o = Base.JLOptions()
    o.use_pkgimages == 1 && o.use_compiled_modules == 1 ||
        throw(ArgumentError("`quick = true` writes a package image; this session was started without them (`--pkgimages`, `--compiled-modules`)"))
    t0 = time_ns()
    src[1] === :session && (src = (:session, _last_definitions(src[2], Main), src[3], src[4]))
    roots = _roots(src)
    prepared = isempty(roots) ? nothing : _find_prepared(roots)
    dir = mktempdir(; cleanup = false)
    local r, loads, changed
    try
        source = joinpath(mkpath(joinpath(dir, "src")), "Main.jl")
        write(source, _quick_source(src))
        write(joinpath(dir, "Project.toml"), _quick_project(roots))
        over = prepared === nothing ? unsafe_string(o.image_file) : _image(prepared)
        log = joinpath(dir, "log")
        new = joinpath(dir, "main")
        p = _image_process(_QUICK_MAIN, source, over, new, [abspath.(Base.load_path()); joinpath(dir, "Project.toml")], log)
        # the check, in the session, while the process loads and compiles what `main` calls by its types
        statements = String[]
        try
            sig, beside = Base.signature_type(main, (Vector{String},)), _error_report()
            r = fully_typed_by_type(sig; beside)
            statements = _quick_statements(Any[sig; beside])
        catch
            kill(p)
            rethrow()
        end
        there = prepared === nothing ? Set{String}() : Set(eachline(joinpath(prepared.dir, "statements")))
        # (a process that failed reads no more: its log says why)
        asked = IOBuffer()
        for s in statements
            s in there || println(asked, s)
        end
        try write(p.in, take!(asked)); close(p.in) catch e; e isa Base.IOError || rethrow() end
        success(p) || throw(BuildError("the process that writes the program's image failed", read(log, String)))
        _finish_image(new)
        loads, files = _read_loaded("$new.loaded")
        changed = _changed(prepared === nothing ? loads : append!(copy(prepared.held), loads), src[1] === :file ? filter(f -> dirname(f) != dirname(source), files) : String[])
        bundle ? _write_quick_bundle(out, new, over, loads) : _write_program(out, new, over, loads)
        prepared === nothing && _worth_preparing(loads) && _start_preparing(roots, statements)
    finally
        keep || rm(dir; recursive = true, force = true)
    end
    _say_quick(out, string(nameof(main)), isfullytyped(r) ? "" : _refused(r), changed, haskey(_PREPARING, roots) && prepared === nothing ? _PREPARING[roots] : nothing, bundle, (time_ns() - t0) / 1e9)
    return out
end

# what the process that wrote the program's image had loaded before it, in order, and the files it included
function _read_loaded(file::String)
    loads, files = _Held[], String[]
    for l in eachline(file)
        parts = split(l, '\t')
        parts[1] == "file" && push!(files, parts[2])
        parts[1] == "image" && push!(loads, _Held(_readid(split(parts[2], ' ')...), parse(UInt128, parts[3]; base = 16), parts[4], parts[5]))
    end
    return loads, files
end

# What the program holds in another state than this session, whose code the check saw: a package written again since the
# session loaded it, a file changed since the session included it.
const _INCLUDED = Dict{String,Float64}()       # the files included into `Main`, as they were then
const _LOADED_AT = Ref(0.0)
_note_included(mod::Module, path::String) = (Base.moduleroot(mod) === Main && (_INCLUDED[path] = mtime(path)); nothing)
function _quick_init!()
    _LOADED_AT[] = time()
    any(f -> f === _note_included, Base.include_callbacks) || push!(Base.include_callbacks, _note_included)
    return nothing
end
function _changed(loads::Vector{_Held}, files::Vector{String})
    out = String[h.id.name for h in loads if haskey(Base.loaded_modules, h.id) && Base.module_build_id(Base.loaded_modules[h.id]) != h.build]
    for f in files
        haskey(_INCLUDED, f) ? mtime(f) != _INCLUDED[f] && push!(out, f) : mtime(f) > _LOADED_AT[] && dirname(f) != @__DIR__() && push!(out, f)
    end
    return out
end

# ---- the program's files -----------------------------------------------------------------------------

_shell(s::String) = string("'", replace(s, "'" => "'\\''"), "'")

# The program: a script that starts this Julia on the images. (`julia` is the launcher Julia has: nothing is compiled or
# linked for it, and the program ends as a Julia script ends.) The arguments are words of the shell.
function _write_script(file::String, name::String; image::String, depots::String, julia::String, load::String)
    write(file, """
        #!/bin/sh
        # $name, written by `make_executable(main, "$name"; quick = true)`: a program for the work, not trimmed
        here=\$(dirname -- "\$(readlink -f -- "\$0")")
        [ -f $image ] || { echo "$name: the image it runs on is gone:" $image"; build it again" >&2; exit 1; }
        export JULIA_DEPOT_PATH=$depots
        exec $julia $(join(_shell.(_quick_flags()), ' ')) -J$image --startup-file=no --history-file=no $load "\$0" "\$@"
        """)
    chmod(file, 0o755)
end

# The program's image and the list of what is loaded, into `dir`. `cache(package, ending)`
# gives the path of a package's image as an expression there.
function _write_loads(dir::String, name::String, new::String, loads::Vector{_Held}, cache)
    cp("$new.ji", joinpath(dir, "main.ji"))
    cp("$new.so", joinpath(dir, "main.so"))
    open(joinpath(dir, "load.jl"), "w") do io
        println(io, "# what the program $name loads, in order; the script $name starts it")
        foreach(h -> println(io, _load_line(name, h.id, ext -> cache(h, ext), h.source)), loads)
        println(io, _load_line(name, _QUICK_MAIN, ext -> "joinpath(@__DIR__, \"main$ext\")", ""))
        println(io, "Base.invokelatest(getglobal(Base.root_module($(Base._pkg_str(_QUICK_MAIN))), Symbol(\"#start\")))")
    end
end
# (one statement for an image, no loop: what a script runs at its top level is not compiled then)
_load_line(name, id, cache, source) = string(
    "let m = @lock Base.require_lock (", isempty(source) ? "" : "Base.set_pkgorigin_version_path($(Base._pkg_str(id)), $(repr(source))); ",
    "try Base._tryrequire_from_serialized(", Base._pkg_str(id), ", ", cache(".ji"), ", ", cache(".so"), ") catch e; e end); ",
    "m isa Module || (println(stderr, ", repr(string(name, ": ", id.name, " cannot be loaded (")), ", sprint(showerror, m), \"); build the program again\"); exit(1)) end")

# the program at `out`, with its images beside it in `out.quick`; it uses this Julia, the prepared image and the packages'
# images where they are
_files_beside(out::String) = string(out, ".quick")
function _remove_files_beside(out::String)
    dir = _files_beside(out)
    isdir(dir) && isempty(setdiff(readdir(dir), ("load.jl", "main.ji", "main.so"))) && rm(dir; recursive = true)
    return ispath(dir)
end
function _write_program(out::String, new::String, over::String, loads::Vector{_Held})
    dir = _files_beside(out)
    mkpath(dirname(out))
    tmp = mktempdir(dirname(out); prefix = ".quick-")
    try
        chmod(tmp, 0o755)
        _write_loads(tmp, basename(out), new, loads, (h, ext) -> repr(string(chopsuffix(h.cache, ".ji"), ext)))
        script = joinpath(tmp, "script")
        _write_script(script, basename(out); image = _shell(over), depots = _shell(join(abspath.(DEPOT_PATH), ':')),
                      julia = _shell(joinpath(Sys.BINDIR, Base.julia_exename())), load = string("\"\$here\"/", _shell(basename(dir)), "/load.jl"))
        _remove_files_beside(out) && throw(ArgumentError("$dir holds a file that is no part of a program"))
        mv(script, out; force = true)
        mv(tmp, dir)
    finally
        rm(tmp; recursive = true, force = true)
    end
    return nothing
end

# The program with everything it uses, as a directory (`bundle.jl`). Julia's compiler is in it: the check that nothing is
# compiled is of the trimmed build's Base, which replaces some of Base's methods; this program has Base's own.
function _write_quick_bundle(out::String, new::String, over::String, loads::Vector{_Held})
    name = basename(out)
    uses = _Uses([("libjulia-codegen.so.$(VERSION.major).$(VERSION.minor)", "Julia")], Tuple{String,Bool}[], String[], true)
    images = [over; "$new.so"; [Base.ocachefile_from_cachefile(h.cache) for h in loads]]
    for image in images
        u = _uses_of_image(read(image), basename(image))
        append!(uses.libraries, u.libraries); append!(uses.artifacts, u.artifacts); append!(uses.refused, u.refused)
    end
    # A package's image holds constants that nothing opens: Cairo.jl's deprecated names of its libraries are their paths here. So
    # the path of a library in an artifact that the bundle holds is not refused, as it is in a trimmed program.
    filter!(((l, _),) -> !any(((dir, _),) -> startswith(l, dir * "/"), uses.artifacts), uses.libraries)
    return _write_bundle(dirname(dirname(out)), relpath(out, dirname(dirname(out))), uses, Sys.which("strip"), _quick_processor()) do tmp
        dir = mkpath(joinpath(tmp, "share", "julia", "quick"))
        cp(over, joinpath(dir, "image.so"); follow_symlinks = true)
        slug(h) = string(h.id.name, "-", string(h.build; base = 16))
        for h in loads
            cp(h.cache, joinpath(dir, slug(h) * ".ji")); cp(Base.ocachefile_from_cachefile(h.cache), joinpath(dir, slug(h) * ".so"))
        end
        _write_loads(dir, name, new, loads, (h, ext) -> "joinpath(@__DIR__, $(repr(slug(h) * ext)))")
        cp(joinpath(Sys.BINDIR, Base.julia_exename()), joinpath(mkpath(joinpath(tmp, "libexec")), "julia"); follow_symlinks = true)
        _own_libraries_first!(joinpath(tmp, "libexec", "julia"))
        up = "\"\$here\"/.."
        _write_script(joinpath(mkpath(joinpath(tmp, "bin")), name), name; image = "$up/share/julia/quick/image.so", depots = "$up/share/julia",
                      julia = "$up/libexec/julia", load = "$up/share/julia/quick/load.jl")
        v"0"
    end
end
_quick_processor() = _Images.cpu_target() == "native" ? ", on processors with the instructions of $(Sys.CPU_NAME), for which its images are made" : ""

function _say_quick(out::String, main::String, refused::String, changed::Vector{String}, @nospecialize(writer), bundle::Bool, seconds::Float64)
    _runtime_site() do
        name = basename(out)
        s = string(name, " is written in ", round(seconds; digits = 1), " s, for the work",
            bundle ? "" : ": it runs only with this Julia, $(dirname(Sys.BINDIR)), and the depot $(first(DEPOT_PATH))",
            ". Without `quick` a build takes longer and the program is small and starts faster")
        if writer isa Base.Process
            s *= process_running(writer) ?
                ". An image of its packages is being written in the background, some minutes and 300 MB, to $(_quick_dir()) (delete it at any time): the next quick build that finds it is faster" :
                success(writer) ? "" : ". The image of its packages, for faster builds, could not be written: $(joinpath(_quick_dir(), "log"))"
        end
        @info s
        isempty(changed) || @warn "$name holds $(join(changed, ", ")) as now on disk; this session has an earlier state, and that is what was checked. Load it again (a file: `include`; a package: a new session) before you rely on the check"
        isempty(refused) || @warn "$name runs, but is not fully typed: without `quick`, $refused; `fully_typed($main, (Vector{String},))` lists them"
    end
end

# ---- writing a prepared image, in a process of its own ------------------------------------------------

# It is worth its size where the packages' own images take long to load: some 10 ms for a megabyte of small packages' images
const _QUICK_WORTH = 50_000_000
_worth_preparing(loads::Vector{_Held}) = sum(h -> filesize(Base.ocachefile_from_cachefile(h.cache)), loads; init = 0) > _QUICK_WORTH

const _PREPARING = Dict{Vector{Base.PkgId},Base.Process}()       # the writers this session started
function _start_preparing(roots::Vector{Base.PkgId}, statements::Vector{String})
    # (one that failed fails again: the next session tries)
    haskey(_PREPARING, roots) && (process_running(_PREPARING[roots]) || !success(_PREPARING[roots])) && return nothing
    dir = mkpath(_quick_dir())
    # what this program reaches of the packages, at types that are not its own: the packages' images do not hold it
    more = tempname(dir; cleanup = false)
    write(more, join(filter(s -> !contains(s, "Main."), statements), "\n"))
    code = "let tw = $(repr(Base.locate_package(Base.PkgId(@__MODULE__)))); $(join((string("Base.require(", Base._pkg_str(id), ")") for id in roots), "; ")); held = copy(Base.loaded_modules_order); " *
        "Base.invokelatest(getglobal(Base.require($(Base._pkg_str(Base.PkgId(@__MODULE__)))), :_prepare), $(Base._pkg_str(roots)), held, $(repr(more))) end"
    env = copy(ENV)
    merge!(env, Dict("JULIA_SESSION_STORE" => "0", "JULIA_LOAD_PATH" => join(abspath.(Base.load_path()), ':'), "JULIA_DEPOT_PATH" => join(abspath.(DEPOT_PATH), ':')))
    delete!(env, "JULIA_PROJECT")
    cmd = `$(joinpath(Sys.BINDIR, Base.julia_exename())) $(_quick_flags()) -J$(unsafe_string(Base.JLOptions().image_file)) --startup-file=no --history-file=no -e $code`
    _PREPARING[roots] = run(pipeline(detach(setenv(cmd, env)); stdin = devnull, stdout = joinpath(dir, "log"), stderr = joinpath(dir, "log"), append = true); wait = false)
    return nothing
end

function _prepare(roots::Vector{Base.PkgId}, loaded::Vector{Module}, more::String)
    statements = readlines(more)
    rm(more)
    held = _Held[]
    for m in loaded
        id = Base.PkgId(m)
        (Base.in_sysimage(id) || m === Main) && continue
        o = Base.pkgorigins[id]
        push!(held, _Held(id, Base.module_build_id(m), o.cachepath, o.path))
    end
    julia = _this_julia()
    key = _Images.hex16(string(julia, "\n", join(_idtext.(roots), "\n"), "\n", join((string(h.build; base = 16) for h in held), "\n")))
    dir = joinpath(_quick_dir(), key)
    # One process writes it: another waits, and finds it written. (The lock is touched while its holder lives: a killed
    # writer's is taken over after a minute, from another machine after five.)
    lock = getglobal(getglobal(Base.require(_Images.FILEWATCHING), :Pidfile), :mkpidlock)
    write = () -> begin
        ispath(dir) && return nothing
        # (what a killed writer left: nobody else writes this one now)
        foreach(d -> startswith(basename(d), key * ".new") && rm(d; recursive = true, force = true), readdir(_quick_dir(); join = true))
        tmp = mkpath(joinpath(_quick_dir(), string(key, ".new")))
        t = time()
        n = _write_prepared(tmp, held, unique!(append!(_image_statements(), statements, _stream_statements())))
        _all_fresh(held) || (rm(tmp; recursive = true); println("a package changed while its image was written: not kept"); return nothing)
        _write_record(_Prepared(tmp, julia, roots, held))
        mv(tmp, dir)
        println(dir, ": written in ", round(Int, time() - t), " s, ", length(held), " packages, ", n)
        _prune_prepared()
    end
    Base.invokelatest(lock, write, joinpath(_quick_dir(), key * ".pid"); stale_age = 60)
    return nothing
end

# What the packages' own images hold: the instances with code. And the instances of Julia's own image whose code ended when the
# packages were loaded: a process that loads them compiles those again where it calls them.
function _image_statements()
    out, texts = String[], IdDict{Any,String}()
    Base.visit(Core.methodtable) do m
        m isa Method || return
        for mi in Base.specializations(m)
            mi === nothing && continue
            isdefined(mi, :cache) || continue
            ci, ended, valid = mi.cache, false, false
            while true
                if ci.owner === nothing && _native_in_image(ci)
                    top = ccall(:jl_object_top_module, Any, (Any,), ci)
                    julias = !(top isa Module) || Base.in_sysimage(Base.PkgId(top))
                    ci.max_world == typemax(UInt) ? julias ? (valid = true) : (ended = true) : julias && (ended = true)
                end
                isdefined(ci, :next) || break
                ci = ci.next
            end
            ended && !valid && push!(out, _statement(mi.specTypes, texts))
        end
    end
    return out
end

# What printing reaches at each type of stream. The check of a program takes `stdout` as the session has it: at a prompt it
# reaches how Julia reads what the terminal can do (1,500 instances), in a script it does not. The image is for both.
function _stream_statements()
    sigs = Any[Tuple{typeof(Base.get_have_color)}]
    for S in _STREAMS, T in (String, Float64)
        push!(sigs, Tuple{typeof(println),S,T})
    end
    fully_typed_by_type(sigs[1]; beside = sigs[2:end])
    return _quick_statements(sigs)
end

function _write_prepared(tmp::String, held::Vector{_Held}, statements::Vector{String})
    script = joinpath(tmp, "image.jl")
    list = joinpath(tmp, "statements")
    write(list, join(statements, "\n"))
    # Julia's settings of a process that runs, then the packages from their sources in the order they were loaded, then the
    # statements; the settings are taken back, for the image is another process's
    write(script, """
        Base.reinit_stdio()
        @eval Sys BINDIR = ccall(:jl_get_julia_bindir, Any, ())::String
        @eval Sys STDLIB = \$(abspath(Sys.BINDIR, "..", "share", "julia", "stdlib", string('v', VERSION.major, '.', VERSION.minor)))
        Base.init_depot_path(); Base.init_load_path(); Base.init_active_project()
        for id in $(Base._pkg_str([h.id for h in held])); Base.require(id); end
        let M = Module(:Statements), n = 0, bad = 0
            for m in Base.loaded_modules_array(); Core.eval(M, :(const \$(nameof(m)) = \$m)); end
            for l in eachline($(repr(list)))
                try; Core.eval(M, Meta.parse(l)) === true ? (n += 1) : (bad += 1); catch; bad += 1; end
            end
            println(n, " instances asked for, ", bad, " not found")
        end
        empty!(LOAD_PATH); empty!(DEPOT_PATH); Base.ACTIVE_PROJECT[] = nothing
        """)
    o = joinpath(tmp, "image.o")
    run(`$(joinpath(Sys.BINDIR, Base.julia_exename())) $(_quick_flags()) -J$(unsafe_string(Base.JLOptions().image_file)) --startup-file=no --history-file=no
         --output-o $o --output-incremental=no $script`)
    Base.Linking.link_image(o, joinpath(tmp, "image.so"))
    rm(o)
    return string(length(statements), " instances, ", _megabytes(filesize(joinpath(tmp, "image.so"))))
end

# The images kept are the last ones used. What a killed writer left goes too: a writer touches its lock every few seconds.
function _prune_prepared()
    entries = readdir(_quick_dir(); join = true)
    dirs = sort!(filter(d -> isfile(joinpath(d, "record")), entries); by = d -> mtime(joinpath(d, "record")), rev = true)
    old = filter(f -> endswith(f, ".pid") && time() - mtime(f) > 3600, entries)
    left = filter!(ispath, [old; string.(chopsuffix.(old, ".pid"), ".new")])
    for d in [dirs[min(end + 1, _QUICK_KEEP + 1):end]; left]
        rm(d; recursive = true, force = true)
        println(d, ": removed")
    end
    return nothing
end

# ---- what a session's first quick build runs, compiled into the library's image (as `report_workload.jl`) -----------------

function _quick_workload()
    inputs = ["using Dates", "struct A{T}\n    x::T\nend", "\"a\"\n_quick_workload(x::Int, y = 1) = 1", "_quick_workload(x::Int, y = 1) = 2"]
    defs, _ = _needed_definitions(inputs, :_quick_workload)
    src = (:session, _last_definitions(defs, @__MODULE__), :_quick_workload, 0)
    _quick_source(src)
    _quick_project(_roots(src))
    _statement(Tuple{typeof(sum),Vector{Pair{Symbol,Tuple{Int,Float64}}}}, IdDict{Any,String}())
    _typetext(Tuple{typeof(sum),NamedTuple{(:a, :b),Tuple{Int,Real}},Tuple{Int,Vararg{Real}},Type{Int},NamedTuple{(:c,)},Val{:a},Val{(1, :b)},Val{UInt8(1)}}, IdDict{Any,String}())
    Base.CoreLogging.with_logger(Base.CoreLogging.ConsoleLogger(IOBuffer())) do
        _say_quick("a", "main", "a", ["a"], nothing, false, 1.0)
    end
    return nothing
end
if ccall(:jl_generating_output, Cint, ()) == 1 && Base.JLOptions().incremental == 1 && get(ENV, "JULIA_TW_NO_WORKLOAD", "") != "1"
    _runtime_site(_quick_workload)
end
let body = Base.bodyfunction(which(make_executable, (Function, String)))
    for S in (Nothing, Vector{String})
        precompile(body, (String, Symbol, Bool, S, Bool, Bool, typeof(make_executable), Function, String))
        precompile(_source_of, (Any, Any, S))
    end
end
precompile(Core.kwcall, (@NamedTuple{quick::Bool}, typeof(make_executable), Function, String))
precompile(Core.kwcall, (@NamedTuple{quick::Bool, bundle::Bool}, typeof(make_executable), Function, String))
precompile(Core.kwcall, (@NamedTuple{bundle::Bool, keep::Bool}, typeof(_make_quick), Function, String, Tuple{Symbol,Vector{String},Symbol,Int}))
precompile(in!, (Tuple{Symbol,Vector{String},Symbol,Int}, Set{Any}))
precompile(in!, (Tuple{Symbol,String,Symbol}, Set{Any}))
precompile(_find_prepared, (Vector{Base.PkgId},))
precompile(_image_process, (Base.PkgId, String, String, String, Vector{String}, String))
precompile(_quick_statements, (Vector{Any},))
precompile(_error_report, ())
precompile(_instances, (Vector{Any}, UInt))
precompile(_finish_image, (String,))
precompile(_read_loaded, (String,))
precompile(_changed, (Vector{_Held}, Vector{String}))
precompile(_note_included, (Module, String))
precompile(_write_program, (String, String, String, Vector{_Held}))
precompile(_start_preparing, (Vector{Base.PkgId}, Vector{String}))
precompile(haskey, (Dict{Vector{Base.PkgId},Base.Process}, Vector{Base.PkgId}))
precompile(setindex!, (Dict{Vector{Base.PkgId},Base.Process}, Base.Process, Vector{Base.PkgId}))
precompile(_only_ambiguous, (Any, Method, UInt))
