# Included at the end of a quick program's own module `Main` (`quick.jl`), while its image is written: what starts the
# program, and what is compiled into its image.

# What a run of the program does. The real `Main` sees what the program's module sees, so that a type prints as at the
# prompt; an error that leaves `main` ends the program as it ends the trimmed one (`Base._built_main`, build_errors.jl): one
# message, exit 1, the frames with `JULIA_BACKTRACE=1`. The message is the session's `showerror`, which names a type with its
# module and gives a `MethodError` its candidates and an error its hints.
function var"#start"()
    global_names = names(@__MODULE__; all = true, imported = true)
    for m in ccall(:jl_module_usings, Any, (Any,), @__MODULE__)::Vector{Any}
        m === Base || m === Core || ccall(:jl_module_using, Cvoid, (Any, Any, Csize_t), Core.Main, m, 0)
    end
    for n in global_names
        (n in (:Main, :eval, :include) || first(String(n)) == '#' || !isdefined(@__MODULE__, n) || isdefined(Core.Main, n)) && continue
        isconst(@__MODULE__, n) && Core.declare_const(Core.Main, n, getglobal(@__MODULE__, n))
    end
    setglobal!(Base, :PROGRAM_FILE, popfirst!(ARGS))
    code = try
        r = var"#main"(ARGS)
        r === nothing ? Cint(0) : Cint(r)
    catch e
        flush(stdout)
        println(stderr, "ERROR: ", e isa Exception ? sprint(showerror, e) : repr(e))
        if get(ENV, "JULIA_BACKTRACE", "0") != "0"
            flush(stderr)
            ccall(:jl_print_backtrace, Cvoid, ())
        end
        Cint(1)
    end
    exit(code)
end

precompile(var"#main", (Vector{String},))
precompile(var"#start", ())

# The instances the check of `main` reached are named by their modules: a module where each root module has its name, and
# `Main` is the program's. (Code is evaluated here only while this module is being written.)
module var"#instances"
let own = parentmodule(@__MODULE__)
    # what is loaded before the program, in order: the packages that Julia's image, or the prepared one, does not hold
    for m in Base.loaded_modules_array()
        id = Base.PkgId(m)
        m === own || m === Core.Main || Core.eval(@__MODULE__, :(const $(nameof(m)) = $m))
        (Base.in_sysimage(id) || m === own) && continue
        o = Base.pkgorigins[id]
        println("image\t", id.uuid === nothing ? "-" : id.uuid, " ", id.name, "\t", string(Base.module_build_id(m); base = 16), "\t", o.cachepath, "\t", o.path)
    end
    foreach(d -> isabspath(d[2]) && println("file\t", d[2]), Base._require_dependencies)     # (packages are in the list too)
    Core.eval(@__MODULE__, :(const Main = $own))
    # they come while the session checks
    for l in eachline(stdin)
        isempty(l) && continue
        ok = try Core.eval(@__MODULE__, Meta.parse(l)) === true catch; false end
        ok || println("missed\t", l)
    end
end
end
