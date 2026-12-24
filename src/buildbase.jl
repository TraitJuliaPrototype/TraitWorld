# The build's Base (traits §16; compiler §7.6). A `juliac` build replaces some of Base's and the
# standard libraries' methods by forms a closed build can compile: printing a type, `sprint`,
# deprecation warnings (the build script's files `juliac-trim-base.jl` and `juliac-trim-stdlib.jl`), and,
# for `make_executable` and `make_library`, the text of an error and logging (`build_errors.jl`).
# The check that answers for the build (`fully_typed`) infers against the same replacements: the
# files' method definitions are read once a session into an overlay method table, which the compiler's
# check lays over the session's methods. The session's own methods and code are not touched.

Base.Experimental.@MethodTable _BUILD_BASE

"What the session read of the build's replacements: the definitions laid over, and the statements left out."
mutable struct BuildBase
    read::Bool
    files::Vector{String}
    replaced::Vector{Any}     # (module, definition)
    left_out::Vector{Any}     # (module, statement): what an overlay cannot hold
    settings::Vector{Any}     # (function's TypeName or Method, field, value): a setting the build makes, applied
                              # for the check's duration (`_with_build_settings`)
end
const _BUILD_BASE_STATE = BuildBase(false, String[], Any[], Any[], Any[])

# the files of replacements, beside the build script
function _build_base_files()
    script = try _juliac_buildscript() catch; return String[] end
    return String[f for f in (joinpath(dirname(script), "juliac-trim-base.jl"),
                              joinpath(dirname(script), "juliac-trim-stdlib.jl"), _BUILD_ERRORS, _BUILD_IO) if isfile(f)]
end
# the errors and the logging of a program built by this library: read by the check, and by the build after its own files
const _BUILD_ERRORS = joinpath(@__DIR__, "build_errors.jl")
# what a program prints of its values, and the lines it reads: the check reads it after the errors' file, which includes it in the build
const _BUILD_IO = joinpath(@__DIR__, "build_io.jl")

# The errors whose `showerror` the build cannot compile (traits §16): a program prints each by its type and its message,
# as a method of the build's Base says. Decided by the program's check, in the world it read; definitions made after it
# may give the error a `showerror` that compiles, so a later check decides again
const _BY_NAME = Any[]                   # (the exception's type, the method laid over, the refused call)
const _BY_NAME_WORLD = Ref{UInt}(0)
function _print_by_name!((T, call))
    # (Base's method, as the build's process defines it)
    m = Core.eval(Base, Expr(:macrocall, GlobalRef(Base.Experimental, Symbol("@overlay")), LineNumberNode(0, :none),
                             GlobalRef(@__MODULE__, :_BUILD_BASE), :(showerror(io::IO, e::$T) = print(io, _built_name(e)))))
    push!(_BY_NAME, (T, m, call))
    _drop_kept_checks!()
    _BY_NAME_WORLD[] = Base.get_world_counter()
    return nothing
end
function _forget_by_name!()
    (isempty(_BY_NAME) || _BY_NAME_WORLD[] == Base.get_world_counter()) && return nothing
    foreach(x -> Base.delete_method(x[2]), _BY_NAME)
    empty!(_BY_NAME)
    _drop_kept_checks!()
    return nothing
end

_is_overlay_definition(@nospecialize(ex)) = _is_definition(Base.unwrap_macrocalls(ex)) ||
    (Meta.isexpr(Base.unwrap_macrocalls(ex), :function) && Meta.isexpr(Base.unwrap_macrocalls(ex).args[1], (:call, :where, :(::))))

# the name a definition defines, where it is a plain name
function _definition_name(@nospecialize(ex))
    sig = Base.unwrap_macrocalls(ex).args[1]
    while Meta.isexpr(sig, :where) || Meta.isexpr(sig, :(::))
        sig = sig.args[1]
    end
    return Meta.isexpr(sig, :call) ? sig.args[1] : nothing
end

# one statement of the files, written for `mod`: a method's definition goes to the overlay table
function _overlay_eval(mod::Module, @nospecialize(ex))
    st = _BUILD_BASE_STATE
    if ex isa LineNumberNode || ex === nothing
    elseif Meta.isexpr(ex, :block)
        for a in ex.args
            _overlay_eval(mod, a)
        end
    elseif ex isa Expr && _is_overlay_definition(ex)
        name = _definition_name(ex)
        try
            if name isa Symbol && !isdefined(mod, name)
                # a function the files add: it replaces nothing, and is defined as it is written
                Core.eval(mod, ex)
            else
                Core.eval(mod, Expr(:macrocall, GlobalRef(Base.Experimental, Symbol("@overlay")), LineNumberNode(0, :none),
                                    GlobalRef(@__MODULE__, :_BUILD_BASE), ex))
            end
            push!(st.replaced, (mod, ex))
        catch
            push!(st.left_out, (mod, ex))
        end
    elseif Meta.isexpr(ex, :struct)
        # a type the files add
        Core.eval(mod, ex)
        push!(st.replaced, (mod, ex))
    elseif _setting(mod, ex) !== nothing
        push!(st.settings, _setting(mod, ex))
        push!(st.replaced, (mod, ex))
    elseif _rebinding(mod, ex) !== nothing
        # `const f = g`, `g` a function the files add: the build's calls through the name `f` are calls of `g`.
        # Laid over as a method of `f` that calls `g` with its arguments, which every call through the name takes
        name, other = _rebinding(mod, ex)
        def = :($name(args...; kwargs...) = $other(args...; kwargs...))
        try
            Core.eval(mod, Expr(:macrocall, GlobalRef(Base.Experimental, Symbol("@overlay")), LineNumberNode(0, :none),
                                GlobalRef(@__MODULE__, :_BUILD_BASE), def))
            push!(st.replaced, (mod, ex))
        catch
            push!(st.left_out, (mod, ex))
        end
    else
        push!(st.left_out, (mod, ex))
    end
    return nothing
end

# `setfield!(typeof(f).name, :max_args, Int32(n), :monotonic)`: `(f's TypeName, :max_args, n)`, else `nothing`: how many
# arguments of a varargs call are specialized. `setfield!(m, :nospecialize, Int32(0))`, `m` a method: `(m, :nospecialize, 0)`,
# its arguments are specialized though it says `@nospecialize`. And `:declared`, a function's declared signatures (traits §10.4),
# where Base's own say less than a build relies on. The only settings the build's files make
function _setting(mod::Module, @nospecialize(ex))
    (Meta.isexpr(ex, :call) && length(ex.args) >= 4 && ex.args[1] === :setfield!) || return nothing
    fld = ex.args[3]
    fld isa QuoteNode && fld.value in (:max_args, :nospecialize, :declared) || return nothing
    x = try Core.eval(mod, ex.args[2]) catch; return nothing end
    x isa (fld.value === :nospecialize ? Method : Core.TypeName) || return nothing
    v = try Core.eval(mod, ex.args[4]) catch; return nothing end
    v isa (fld.value === :declared ? Core.SimpleVector : Int32) || return nothing
    return (x, fld.value, v)
end

"""
Run `f()` with the build's settings of functions applied (`max_args`, `_setting`), as the build applies them for its
whole process; each is restored after. The check's own inference reads them (traits §16).
"""
function _with_build_settings(f)
    st = _BUILD_BASE_STATE
    order(fld) = fld === :nospecialize ? :not_atomic : :monotonic
    # (a function with no declared signature has an empty list after)
    old = Any[(x, fld, isdefined(x, fld) ? getfield(x, fld, order(fld)) : Core.svec()) for (x, fld, _) in st.settings]
    try
        for ((x, fld, v), (_, _, was)) in zip(st.settings, old)
            fld === :declared && (v = Core.svec(was..., (e for e in v if !any(o -> o === e, was))...))
            setfield!(x, fld, v, order(fld))
        end
        return f()
    finally
        for (x, fld, v) in old
            setfield!(x, fld, v, order(fld))
        end
    end
end

# `const f = g` where `f` names a function of `mod` and `g` a function the files define: `(f, g)`, else `nothing`
function _rebinding(mod::Module, @nospecialize(ex))
    Meta.isexpr(ex, :const) && length(ex.args) == 1 || return nothing
    a = ex.args[1]
    (Meta.isexpr(a, :(=)) && a.args[1] isa Symbol && a.args[2] isa Symbol) || return nothing
    name, other = a.args[1]::Symbol, a.args[2]::Symbol
    # the files' own definitions are newer than this call: read in the latest world
    (Base.invokelatest(isdefinedglobal, mod, name) && Base.invokelatest(isdefinedglobal, mod, other)) || return nothing
    f, g = Base.invokelatest(getglobal, mod, name), Base.invokelatest(getglobal, mod, other)
    # a builtin has no methods to lay over: Core's `invokelatest` is read by the closed rules (compiler §7.6)
    (f isa Function && g isa Function && f !== g && !(f isa Core.Builtin)) || return nothing
    return (name, other)
end

# the library's own files hold only `@eval Mod begin … end`: each definition is laid over as it is read, with no `include`
function _read_build_errors(file::String)
    for ex in Meta.parseall(read(file, String); filename = file).args
        Meta.isexpr(ex, :macrocall) && _overlay_eval(Core.eval(Main, ex.args[3])::Module, Core.eval(Main, Expr(:quote, ex.args[4])))
    end
    return nothing
end

"""
The overlay method table with the build's replacements of Base's methods, read from the build
script's files at the first call in a session; `nothing` in a build's own process, while a package
is precompiled, and where this Julia has no such files.
"""
function _build_base()
    st = _BUILD_BASE_STATE
    ccall(:jl_generating_output, Cint, ()) != 0 && return nothing
    if !st.read
        st.read = true
        st.files = _build_base_files()
        for file in st.files
            file in (_BUILD_ERRORS, _BUILD_IO) && (_read_build_errors(file); continue)
            # the file's `@eval Mod begin … end` is this module's: it lays the definitions over
            M = Module(:BuildBase)
            ev = GlobalRef(@__MODULE__, :_overlay_eval)
            Core.eval(M, :(macro eval(mod, ex); Expr(:call, $ev, esc(mod), esc(Expr(:quote, ex))); end))
            Core.eval(M, :(macro eval(ex); Expr(:call, $ev, $M, esc(Expr(:quote, ex))); end))
            mapexpr = ex -> (ex isa Expr && _is_overlay_definition(ex)) ? Expr(:call, ev, M, QuoteNode(ex)) : ex
            try
                Base.invokelatest(Base.include, mapexpr, M, file)
            catch err
                _runtime_site(() -> @warn "the build's replacements of Base could not be read; the fully typed check runs without them" file err)
            end
        end
    end
    return isempty(st.replaced) ? nothing : _BUILD_BASE
end

"""
    build_base_report() -> (; files, replaced, left_out)

What the fully typed check knows of the methods a build replaces in Base (traits §16): the files
read, the definitions laid over the session's methods for the check, and the statements of the files
that are no method's definition and are left out.
"""
function build_base_report()
    _build_base()
    st = _BUILD_BASE_STATE
    return (; files = copy(st.files), replaced = copy(st.replaced), left_out = copy(st.left_out))
end
