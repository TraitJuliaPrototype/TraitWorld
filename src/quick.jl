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
function _roots(src)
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
_quick_flags() = filter!(a -> !startswith(a, "-J") && !startswith(a, "--color"), collect(String, Base.julia_cmd().exec[2:end]))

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
function _quick_source(src)
    io = IOBuffer()
    println(io, "module Main")
    foreach(l -> println(io, l), _load_lines([src]))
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

# the instances the check of the program reached, as statements, where no image of this session holds their code
function _quick_statements(@nospecialize(sig))
    keep = get(_CHECKS_KEPT, _build_base(), nothing)
    keep === nothing && return String[]
    world = Base.get_world_counter()
    ms = Base._methods_by_ftype(sig, 1, world)
    (ms isa Vector && length(ms) == 1) || return String[]
    out = String[]
    seen = IdSet{Any}()
    for ci in _reached_codes(keep::CC.ClosedCheck, CC.specialize_method(ms[1]::Core.MethodMatch), world)
        mi = CC.get_ci_mi(ci::Core.CodeInstance)
        mi in seen && continue
        push!(seen, mi)
        m = mi.def
        (m isa Method && !isdefined(m, :external_mt) && !_compiled_in_image(mi)) || continue
        push!(out, _statement(mi))
    end
    return out
end
function _compiled_in_image(mi::Core.MethodInstance)
    isdefined(mi, :cache) || return false
    ci = mi.cache
    while true
        ci.owner === nothing && ci.max_world == typemax(UInt) && ci.invoke != C_NULL && _Images.in_image(ci) && return true
        isdefined(ci, :next) || return false
        ci = ci.next
    end
end
_statement(mi::Core.MethodInstance) = replace(string("precompile(", sprint(show, mi.specTypes; context = :module => _Images.PrintContext), ")"), '\n' => ' ')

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

function _make_quick(@nospecialize(main), out::String, src; bundle::Bool)
    o = Base.JLOptions()
    o.use_pkgimages == 1 && o.use_compiled_modules == 1 ||
        throw(ArgumentError("`quick = true` writes a package image; this session was started without them (`--pkgimages`, `--compiled-modules`)"))
    t0 = time_ns()
    src[1] === :session && (src = (:session, _last_definitions(src[2], Main), src[3], src[4]))
    roots = _roots(src)
    prepared = isempty(roots) ? nothing : _find_prepared(roots)
    dir = mktempdir(; cleanup = false)
    local r
    try
        mkpath(joinpath(dir, "src"))
        source = joinpath(dir, "src", "Main.jl")
        write(source, _quick_source(src))
        write(joinpath(dir, "Project.toml"), _quick_project(roots))
        over = prepared === nothing ? unsafe_string(o.image_file) : _image(prepared)
        log = joinpath(dir, "log")
        new = joinpath(dir, "main")
        p = _image_process(_QUICK_MAIN, source, over, new, [abspath.(Base.load_path()); joinpath(dir, "Project.toml")], log)
        # the check, in the session, while the process loads and compiles what `main` calls by its types
        statements = String[]
        try
            r = fully_typed(main, (Vector{String},))
            statements = _quick_statements(Base.signature_type(main, (Vector{String},)))
        catch
            kill(p)
            rethrow()
        end
        # (a process that failed reads no more: its log says why)
        try foreach(s -> println(p, s), statements); close(p.in) catch e; e isa Base.IOError || rethrow() end
        success(p) || throw(BuildError("the process that writes the program's image failed", read(log, String)))
        _finish_image(new)
        _write_program(out, new, prepared, over)
        prepared === nothing && !isempty(roots) && _start_preparing(roots, statements)
    finally
        get(ENV, "QUICK_KEEP", "") == "" ? rm(dir; recursive = true, force = true) : println(stderr, dir)
    end
    _say_quick(out, r, prepared, roots, (time_ns() - t0) / 1e9)
    return out
end

_shell(s::String) = string("'", replace(s, "'" => "'\\''"), "'")

# The program: a script that starts this Julia on the images. (`julia` is the launcher Julia has: nothing is compiled or
# linked for it, and the program ends as a Julia script ends.)
function _write_program(out::String, new::String, prepared, over::String)
    name = basename(out)
    dir = string(out, ".quick")
    ours = ("load.jl", "main.ji", "main.so")
    isdir(dir) && (other = setdiff(readdir(dir), ours); isempty(other) || throw(ArgumentError("$dir holds $(first(other)), which is no part of a program")))
    mkpath(dirname(out))
    tmp = mktempdir(dirname(out); prefix = ".quick-")
    try
        for x in ("main.ji", "main.so")
            cp(string(new, x[5:end]), joinpath(tmp, x))
        end
        open(joinpath(tmp, "load.jl"), "w") do io
            println(io, "# what the program $name loads, in order; the script $name starts it")
            for l in eachline("$new.loaded")
                startswith(l, "image\t") || continue
                _, id, cache, source = split(l, '\t')
                println(io, _load_line(name, _readid(split(id, ' ')...), repr(String(cache)), String(source)))
            end
            println(io, _load_line(name, _QUICK_MAIN, "joinpath(@__DIR__, \"main.ji\")", ""))
            println(io, "Base.invokelatest(getglobal(Base.root_module($(Base._pkg_str(_QUICK_MAIN))), Symbol(\"#start\")))")
        end
        chmod(tmp, 0o755)
        script = joinpath(tmp, "script")
        write(script, """
            #!/bin/sh
            # $name, written by `make_executable(main, "$name"; quick = true)`: a program for the work, which needs this Julia
            [ -f $(_shell(over)) ] || { echo "$name: the image it runs on is gone ($over); build it again" >&2; exit 1; }
            export JULIA_DEPOT_PATH=$(_shell(join(abspath.(DEPOT_PATH), ':')))
            exec $(_shell(joinpath(Sys.BINDIR, Base.julia_exename()))) $(join(_shell.(_quick_flags()), ' ')) -J$(_shell(over)) --startup-file=no --history-file=no \\
                "\$(dirname -- "\$(readlink -f -- "\$0")")"/$(_shell(basename(dir)))/load.jl "\$0" "\$@"
            """)
        chmod(script, 0o755)
        rm(dir; recursive = true, force = true)
        mv(script, out; force = true)
        mv(tmp, dir)
    finally
        rm(tmp; recursive = true, force = true)
    end
    return nothing
end
# (one statement for an image, no loop: what a script runs at its top level is not compiled then)
_load_line(name, id, cache, source) = string(
    "let c = ", cache, ", m = @lock Base.require_lock Base._tryrequire_from_serialized(", Base._pkg_str(id), ", c, Base.ocachefile_from_cachefile(c)); ",
    "m isa Module || (println(stderr, ", repr(name * ": "), ", c, \" cannot be loaded: \", sprint(showerror, m), \"; build the program again\"); exit(1))",
    isempty(source) ? "" : string("; Base.pkgorigins[", Base._pkg_str(id), "].path = ", repr(source)), " end")

function _say_quick(out, r, prepared, roots, seconds)
    _runtime_site() do
        s = string(basename(out), " is written in ", round(seconds; digits = 1), " s, for the work: it runs only with this Julia and its depot")
        prepared === nothing && !isempty(roots) &&
            (s *= string(". One image of its packages (some 300 MB, in ", _quick_dir(), ") is being written in the background; the next quick build uses it and is faster"))
        @info s
        isfullytyped(r) || @warn string(basename(out), " is not fully typed: it runs, and a build without `quick` would refuse it (",
            length(r.sites) + length(r.nomethods), " calls; `fully_typed(main, (Vector{String},))` lists them)")
    end
end

# ---- writing a prepared image, in a process of its own ------------------------------------------------

const _PREPARING = Dict{Vector{Base.PkgId},Base.Process}()       # the writers this session started
function _start_preparing(roots::Vector{Base.PkgId}, statements::Vector{String})
    haskey(_PREPARING, roots) && process_running(_PREPARING[roots]) && return nothing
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
        n = _write_prepared(tmp, held, unique!(append!(_image_statements(), statements)))
        _all_fresh(held) || (rm(tmp; recursive = true); println("a package changed while its image was written: not kept"); return nothing)
        _write_record(_Prepared(tmp, julia, roots, held))
        mv(tmp, dir)
        println(dir, ": written in ", round(Int, time() - t), " s, ", length(held), " packages, ", n)
        _prune_prepared()
    end
    Base.invokelatest(lock, write, joinpath(_quick_dir(), key * ".pid"); stale_age = 60)
    return nothing
end

# what the packages' own images hold: the instances with code
function _image_statements()
    out = String[]
    Base.visit(Core.methodtable) do m
        m isa Method || return
        for mi in Base.specializations(m)
            mi === nothing && continue
            isdefined(mi, :cache) || continue
            ci = mi.cache
            while true
                if ci.owner === nothing && ci.invoke != C_NULL && _Images.in_image(ci)
                    top = ccall(:jl_object_top_module, Any, (Any,), ci)
                    top isa Module && !Base.in_sysimage(Base.PkgId(top)) && push!(out, _statement(mi))
                    break
                end
                isdefined(ci, :next) || break
                ci = ci.next
            end
        end
    end
    return out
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

# the images kept: the last ones used
function _prune_prepared()
    dirs = filter!(d -> isfile(joinpath(d, "record")), readdir(_quick_dir(); join = true))
    sort!(dirs; by = d -> mtime(joinpath(d, "record")), rev = true)
    for d in @view dirs[min(end + 1, _QUICK_KEEP + 1):end]
        rm(d; recursive = true, force = true)
        println(d, ": removed; ", _QUICK_KEEP, " images are kept")
    end
    return nothing
end
