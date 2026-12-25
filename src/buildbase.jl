# The build's Base (traits §16; compiler §7.6). A `juliac` build replaces some of Base's and the
# standard libraries' methods by forms a closed build can compile: printing a type, `sprint`,
# deprecation warnings (the build script's files `juliac-trim-base.jl` and `juliac-trim-stdlib.jl`), and,
# for `make_executable` and `make_library`, the text of an error and logging (`build_errors.jl`).
# The check that answers for the build (`fully_typed`) infers against the same replacements: the
# files' method definitions are read once a session into an overlay method table, which the compiler's
# check lays over the session's methods. The session's own methods and code are not touched.

Base.Experimental.@MethodTable _BUILD_BASE

# a setting the build makes of a function or a method (`_setting`)
struct _BuildSetting
    of::Any                             # a function's `TypeName`, or a `Method`
    field::Symbol
    value::Any
end
"What the session read of the build's replacements: the definitions laid over, and the statements left out."
mutable struct BuildBase
    read::Bool
    files::Vector{String}
    replaced::Vector{Any}     # (module, definition)
    left_out::Vector{Any}     # (module, statement): what an overlay cannot hold
    settings::Vector{_BuildSetting}     # applied for the check's duration (`_with_build_settings`)
end
const _BUILD_BASE_STATE = BuildBase(false, String[], Any[], Any[], _BuildSetting[])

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

# A definition as it is evaluated: of a function the files add, as it is written, for it replaces nothing; else laid over
function _definition(mod::Module, @nospecialize(ex))
    name = _definition_name(ex)
    name isa Symbol && !isdefined(mod, name) && return ex
    return Expr(:macrocall, GlobalRef(Base.Experimental, Symbol("@overlay")), LineNumberNode(0, :none), GlobalRef(@__MODULE__, :_BUILD_BASE), ex)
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
        try
            Core.eval(mod, _definition(mod, ex))
            push!(st.replaced, (mod, ex))
        catch
            push!(st.left_out, (mod, ex))
        end
    elseif (setting = _setting(mod, ex)) !== nothing
        push!(st.settings, setting)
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
# where Base has none and a build relies on them. The only settings the build's files make
function _setting(mod::Module, @nospecialize(ex))::Union{Nothing,_BuildSetting}
    (Meta.isexpr(ex, :call) && length(ex.args) >= 4 && ex.args[1] === :setfield!) || return nothing
    q = ex.args[3]
    fld = q isa QuoteNode ? q.value : nothing
    (fld === :max_args || fld === :nospecialize || fld === :declared) || return nothing
    x = try Core.eval(mod, ex.args[2]) catch; return nothing end
    v = try Core.eval(mod, ex.args[4]) catch; return nothing end
    (fld === :nospecialize ? x isa Method : x isa Core.TypeName) || return nothing
    (fld === :declared ? v isa Core.SimpleVector : v isa Int32) || return nothing
    return _BuildSetting(x, fld::Symbol, v)
end
# what a setting's field holds, and a new value for it. (A function with no declared signature has an empty list)
function _held(s::_BuildSetting)
    x = s.of
    x isa Method && return x.nospecialize
    tn = x::Core.TypeName
    s.field === :max_args && return getfield(tn, :max_args, :monotonic)
    return isdefined(tn, :declared) ? getfield(tn, :declared, :monotonic)::Core.SimpleVector : Core.svec()
end
function _with_declared(new::Core.SimpleVector, held::Core.SimpleVector)
    all = Any[x for x in new]
    for x in held
        any(y -> y === x, all) || push!(all, x)
    end
    return Core.svec(all...)
end
function _hold!(s::_BuildSetting, @nospecialize(v))
    x = s.of
    if x isa Method
        setfield!(x, :nospecialize, v::Int32)
    elseif s.field === :max_args
        setfield!(x::Core.TypeName, :max_args, v::Int32, :monotonic)
    else
        setfield!(x::Core.TypeName, :declared, v::Core.SimpleVector, :monotonic)
    end
    return nothing
end

"""
Run `f()` with the build's settings of functions applied (`max_args`, `_setting`), as the build applies them for its
whole process; each is restored after. The check's own inference reads them (traits §16).
"""
function _with_build_settings(f)
    settings = _BUILD_BASE_STATE.settings
    old = Any[]
    for s in settings
        push!(old, _held(s))
    end
    try
        for s in settings
            _hold!(s, s.field === :declared ? _with_declared(s.value::Core.SimpleVector, _held(s)::Core.SimpleVector) : s.value)
        end
        return f()
    finally
        for i in length(old):-1:1
            _hold!(settings[i], old[i])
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

# The library's own files hold only `@eval Mod begin … end`. Their statements are read and lowered when the library's image
# is made, and a session's first check only evaluates them: `(module, statement, its lowered form)`, `nothing` for the form
# of a statement `_overlay_eval` reads as it stands (a setting)
function _lowered_statements(file::String)
    out = Tuple{Module,Any,Any}[]
    for ex in Meta.parseall(read(file, String); filename = file).args
        Meta.isexpr(ex, :macrocall) || continue
        mod = Core.eval(@__MODULE__, ex.args[3])::Module
        for st in (Core.eval(@__MODULE__, Expr(:quote, ex.args[4]))::Expr).args
            st isa Expr || continue
            form = _is_overlay_definition(st) ? _definition(mod, st) : Meta.isexpr(st, :struct) ? st : nothing
            push!(out, (mod, st, form === nothing ? nothing : Meta.lower(mod, form)))
        end
    end
    return out
end
const _LOWERED = Dict{String,Vector{Tuple{Module,Any,Any}}}(_BUILD_ERRORS => _lowered_statements(_BUILD_ERRORS), _BUILD_IO => _lowered_statements(_BUILD_IO))
foreach(include_dependency, (_BUILD_ERRORS, _BUILD_IO))
# The functions of Julia's these two files replace methods of, by name. A process that writes an image does not read the
# build's Base (`_build_base`): the closed check there meets the session's methods of them, whose calls left to run time
# (`show` of a type) are none in a build. So it has no answer for a call below one that prints or reads (it takes an `IO`),
# and refuses none (`_read_refusals`).
const _REPLACED_NAMES = Set{Symbol}()
for (_, ex, form) in Iterators.flatten(values(_LOWERED))
    form === nothing && continue
    name = Meta.isexpr(Base.unwrap_macrocalls(ex), :struct) ? nothing : _definition_name(ex)
    name isa Expr && Meta.isexpr(name, :.) && (name = (name.args[2]::QuoteNode).value)
    name isa Symbol && push!(_REPLACED_NAMES, name)
end
# whether the refused call `e` is in Julia's code below a method of one of them (no code of a package's between)
function _in_replaced(e, parents)
    ccall(:jl_generating_output, Cint, ()) != 0 || return false
    for (mi, _) in _chain_places(e, parents)
        m = mi isa Core.MethodInstance ? mi.def : nothing
        (m isa Method && (Base.moduleroot(m.module) in (Base, Core) || _is_stdlib(m.module))) || return false
        m.name in _REPLACED_NAMES && any(p -> p isa Type && p <: IO, (Base.unwrap_unionall(mi.specTypes)::DataType).parameters) && return true
    end
    return false
end
function _read_build_errors(file::String)
    st = _BUILD_BASE_STATE
    for (mod, ex, form) in _LOWERED[file]
        form === nothing && (_overlay_eval(mod, ex); continue)
        try
            Core.eval(mod, form)
            push!(st.replaced, (mod, ex))
        catch
            push!(st.left_out, (mod, ex))
        end
    end
    return nothing
end

# a statement of the build script's own files, for `include`: a definition is laid over
struct _LaidOver <: Function
    mod::Module
end
(l::_LaidOver)(@nospecialize(ex)) =
    ex isa Expr && _is_overlay_definition(ex) ? Expr(:call, GlobalRef(@__MODULE__, :_overlay_eval), l.mod, QuoteNode(ex)) : ex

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
            try
                Base.invokelatest(Base.include, _LaidOver(M), M, file)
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

# The files are read at a session's first check, never while an image is made: their reading is compiled here
precompile(_build_base, ())
precompile(_read_build_errors, (String,))
precompile(_overlay_eval, (Module, Expr))
precompile(_setting, (Module, Expr))
precompile(_rebinding, (Module, Expr))
precompile(_held, (_BuildSetting,))
precompile(_hold!, (_BuildSetting, Int32))
precompile(_hold!, (_BuildSetting, Core.SimpleVector))
precompile(_with_declared, (Core.SimpleVector, Core.SimpleVector))
precompile(Tuple{_LaidOver, Expr})
precompile(Base.include, (_LaidOver, Module, String))
precompile(Base.include_string, (_LaidOver, Module, String, String))
precompile(Base.Experimental.overlay_def!, (GlobalRef, Any))
precompile(Core.kwcall, (@NamedTuple{filename::String}, typeof(Meta.parseall), String))
