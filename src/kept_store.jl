# What the checks of a session leave for every program, kept across sessions (compiler §7.6, §9). Most of what a program's check
# infers holds for every program (`ClosedCheck.kept`): code of Julia's and the packages', at the types their use reaches. A session
# writes down the signatures of what its checks left, a process of its own infers them and writes an image, and the first check of a
# later session loads it. Julia's validation of loaded code decides what of it still holds: a method, a membership or a package that
# changed ends the code that rests on it, as in a session.
#
# The mechanism is that of the store across sessions (`base/sessionstore.jl`), with the lists in a directory of their own and one
# image in a session: a list is of the packages its code names, and its image holds all that a check of such a program needs. Off
# where the store is off (`JULIA_SESSION_STORE=0`).

const _LEFT = Core.CodeInstance[]                    # what the session's checks left, in the order it was made
const _LIST_LOADED = Ref{Any}(nothing)               # (the list's key, its packages, its image's size, whether that holds the whole list) of the last image loaded
const _NONE_WRITTEN = IdSet{Any}()                   # those of `_KEPT_FOR_NONE` that the images loaded name
const _MODULES_SEEN = Ref(0)                         # how many modules were loaded when the lists were last looked at
const _CHECKS_FORMAT = "checks 3"

function _keeps_checks()
    o = Base.JLOptions()
    return ccall(:jl_generating_output, Cint, ()) == 0 && _KEEP_CHECKS[] && get(ENV, "JULIA_SESSION_STORE", "") != "0" && _laid_base() !== nothing &&
        o.use_pkgimages == 1 && o.use_compiled_modules == 1 && o.code_coverage == 0 && o.malloc_log == 0 && o.compile_enabled == 1
end
_checks_dir() = joinpath(dirname(_Images.storedir()), "checks")
_checks_key(pkgs::Vector{Base.PkgId}) = _Images.hex16(string(_CHECKS_FORMAT, "\n", _Images.listkey(pkgs)))

function _note_left!(keep::CC.ClosedCheck)
    isempty(keep.made) && return nothing
    if _keeps_checks()
        isempty(_LEFT) && _LIST_LOADED[] === nothing && atexit(_save_left)
        append!(_LEFT, keep.made)
    end
    empty!(keep.made)
    return nothing
end

# ---- a session's first check -------------------------------------------------------------------------

# Loads the image of the list that fits what is loaded, the largest: at the first check, and again where packages were loaded since
function _load_left!()
    n = length(Base.loaded_modules_order)
    n == _MODULES_SEEN[] && return nothing
    _MODULES_SEEN[] = n
    _keeps_checks() || return nothing
    dir = _checks_dir()
    isdir(dir) || return nothing
    best, size = nothing, _LIST_LOADED[] === nothing ? 0 : _LIST_LOADED[][3]
    for f in readdir(dir)
        endswith(f, ".keys") || continue
        key = String(chopsuffix(f, ".keys"))
        pkgs = _Images.read_keys(joinpath(dir, f))
        (pkgs !== nothing && all(id -> _Images.loaded_as(id) !== nothing, pkgs)) || continue
        s = filesize(string(joinpath(dir, _Images.buildsname(key, pkgs)), ".", Base.Libc.Libdl.dlext))
        s > size && ((best, size) = ((key, pkgs), s))
    end
    best === nothing && return nothing
    key, pkgs = best
    lock(Base.require_lock)
    try
        whole = _Images.load_list(dir, key, pkgs, _take_calls!)
        # Julia's validation asks the session's table, and that of the replacements where the code rests on one of them: a replacement
        # that the image's writer did not have ends what it would have taken here, as it does where it is laid after the load
        foreach(_end_what_it_replaces!, _LAID_LATE)
        _LIST_LOADED[] === nothing && isempty(_LEFT) && atexit(_save_left)
        _LIST_LOADED[] = (key, pkgs, size, whole)
    catch err
        err isa InterruptException && rethrow()
        @debug "the image of what earlier checks left was not loaded" key exception = err
    finally
        unlock(Base.require_lock)
    end
    return nothing
end

function _take_calls!(@nospecialize(m))
    isempty(_KEPT_CALLS) && push!(_KEPT_CALLS, _Calls())
    Base.invokelatest(isdefined, m, :__calls) && push!(_KEPT_CALLS, Base.invokelatest(getglobal, m, :__calls)::_Calls)
    Base.invokelatest(isdefined, m, :__none) && union!(_NONE_WRITTEN, Base.invokelatest(getglobal, m, :__none)::Vector{Any})
    union!(_KEPT_FOR_NONE, _NONE_WRITTEN)
    return nothing
end

# ---- a session's end ---------------------------------------------------------------------------------

# the packages whose code or types an instance names, added to `mods`; `false` where another process has no name for one
function _named_modules!(mods::Set{Module}, mi::Core.MethodInstance)
    m = mi.def
    (m isa Method && !m.is_for_opaque_closure) || return false
    own = Set{Module}((Base.moduleroot(m.module),))
    _Images.modules_of!(own, mi.specTypes, IdSet{Any}()) || return false
    for x in own
        x !== Main && (_Images.julia_own(x) || _Images.named_by(x) !== nothing) || return false
    end
    union!(mods, own)
    return true
end

# The signatures from which a check makes all of `left` again: an instance that none before it reaches, the last made first (a
# caller's code is made after its callees'). One that has no name in another process gives way to what it calls
function _left_roots(left::Vector{Core.CodeInstance})
    mods, roots = Set{Module}((@__MODULE__,)), Core.CodeInstance[]
    valid = IdDict{Any,Any}(CC.get_ci_mi(ci) => ci for ci in left if ci.owner === _BUILD_BASE && ci.max_world == typemax(UInt))
    covered = IdSet{Any}()
    for ci in Iterators.reverse(left)
        (get(valid, CC.get_ci_mi(ci), nothing) === ci && _named_modules!(mods, CC.get_ci_mi(ci)) && !(ci in covered)) || continue
        push!(roots, ci); push!(covered, ci)
        work = Any[ci]
        while !isempty(work)
            x = pop!(work)::Core.CodeInstance
            for e in x.edges
                y = get(valid, e isa Core.CodeInstance ? CC.get_ci_mi(e) : e, nothing)
                (y === nothing || y in covered) && continue
                push!(covered, y); push!(work, y)
            end
        end
    end
    return roots, mods
end

function _save_left()
    try
        _keeps_checks() || return nothing
        roots, mods = _left_roots(_LEFT)
        loaded = _LIST_LOADED[]
        isempty(roots) && (loaded === nothing || loaded[4] && issubset(_KEPT_FOR_NONE, _NONE_WRITTEN)) && return nothing
        if loaded !== nothing
            union!(mods, Module[_Images.loaded_as(id) for id in loaded[2]])
        end
        pkgs = _Images.packages_of(mods)::Vector{Base.PkgId}      # (each module of `mods` has a name: `_named_modules!`)
        key, dir = _checks_key(pkgs), mkpath(_checks_dir())
        kf, sigs = joinpath(dir, key * ".keys"), joinpath(dir, key * ".sigs")
        isfile(kf) || _Images.atomic_write(kf, string(_Images.FORMAT, "\n", join((string(p.uuid, " ", p.name) for p in pkgs), "\n"), "\n"))
        have = isfile(sigs) ? Set{String}(_Images.statement.(readlines(sigs))) : Set{String}()
        lines, texts = String[], IdDict{Any,String}()
        # (a list of more packages begins with what the session had loaded)
        if loaded !== nothing && loaded[1] != key
            from = joinpath(dir, loaded[1] * ".sigs")
            isfile(from) && append!(lines, filter!(l -> !(_Images.statement(l) in have), readlines(from)))
        end
        for ci in roots
            text = _typetext(CC.get_ci_mi(ci).specTypes, texts)
            text in have || push!(lines, string(1000 * Float64(reinterpret(Float16, ci.time_infer_total)), "\t", text))
        end
        # (what is kept for none is never cut from the list)
        for mi in _KEPT_FOR_NONE
            m = copy(mods); (_named_modules!(m, mi) && length(m) == length(mods)) || continue
            text = string("none ", _typetext(mi.specTypes, texts))
            text in have || push!(lines, string("Inf\t", text))
        end
        written = loaded !== nothing && loaded[1] == key ? loaded[4] : isfile(joinpath(dir, string(_Images.buildsname(key, pkgs), ".ji")))
        isempty(lines) && written && return nothing
        isempty(lines) || _Images.atomic_write(joinpath(dir, string(key, ".new.", getpid(), "-", string(rand(UInt32); base = 16))), join(lines, "\n") * "\n")
        _start_keeping(dir, key)
    catch err
        @debug "what the session's checks left was not saved" exception = err
    end
    return nothing
end

function _start_keeping(dir::String, key::String)
    env = copy(ENV)
    env["JULIA_SESSION_STORE"] = "0"
    env["JULIA_LOAD_PATH"] = join(Base.load_path(), Sys.iswindows() ? ';' : ':')
    env["JULIA_DEPOT_PATH"] = join(Base.DEPOT_PATH, Sys.iswindows() ? ';' : ':')
    delete!(env, "JULIA_PROJECT")
    pending = joinpath(dir, string("writer.pending.", getpid()))
    touch(pending)
    code = string("const Library = Base.require(", Base._pkg_str(Base.PkgId(@__MODULE__)), "); Library._write_left(ARGS)")
    log = joinpath(dir, "writer.log")
    cmd = `$(Base.julia_cmd()) --startup-file=no --history-file=no -e $code $dir $key $pending`
    run(pipeline(detach(setenv(cmd, env)); stdin = devnull, stdout = log, stderr = log, append = true); wait = false)
    return nothing
end

# ---- the writer --------------------------------------------------------------------------------------

function _write_left((dir, key, pending)::Vector{String})
    try
        # one writer at a time; what another session appended while it ran is written by the next
        _Images.trylock(joinpath(dir, "writer.pid")) do
            _Images.write_list(dir, key; source = _left_source)
            _Images.prune(dir)
            true
        end === false && println(stderr, "another writer runs; the list ", key, " stays behind")
    finally
        rm(pending; force = true)
    end
    return nothing
end
# the image's module: the signatures, then the one check of them all
_left_source(name::String, pkgs::Vector{Base.PkgId}, sigs::Vector{String}) =
    _Images.entry_source(name, pkgs, String[[startswith(s, "none ") ? string("TraitWorld._left_none(", chopprefix(s, "none "), ")") : string("TraitWorld._left_again(", s, ")") for s in sigs]; "TraitWorld._check_left(@__MODULE__)"])
const _LEFT_AGAIN = Any[]
_left_again(@nospecialize(sig)) = (push!(_LEFT_AGAIN, sig); true)
_left_none(@nospecialize(sig)) = (union!(_KEPT_FOR_NONE, _instances(Any[sig], Base.get_world_counter())); true)
# A check of no program: the code of the signatures and what it reaches, beside the start of a program, by a program's rules. What
# holds for every program goes to the image being written, with its calls (`__calls`); the rest ends with the check
function _check_left(image::Module)
    world, base = Base.get_world_counter(), _laid_base()
    sigs = Any[_LEFT_AGAIN; _START]
    empty!(_LEFT_AGAIN)
    keep = _empty_program_check(base, world; kept = true)
    try
        _with_build_settings(() -> _in_compiler(Core.kwcall, world, (; keep, beside = _instances(sigs, world)), CC.closed_check, Any[], world))
        _hidden_recursion(keep, IdSet{Any}(), world) && error("code kept in an image hid a recursion from what this one is to keep")
        calls = _Calls()
        _leave!(calls, keep, world)
        Core.eval(image, :(const __calls = $calls; const __none = $(collect(Any, _KEPT_FOR_NONE))))
        println(stderr, length(sigs), " signatures checked, ", length(keep.made), " instances kept")
    finally
        _in_compiler(CC.closed_drop!, world, keep, world)
    end
    return true
end

precompile(_load_left!, ())
precompile(_save_left, ())
precompile(_note_left!, (CC.ClosedCheck,))
precompile(_left_roots, (Vector{Core.CodeInstance},))
precompile(_named_modules!, (Set{Module}, Core.MethodInstance))
precompile(_start_keeping, (String, String))
