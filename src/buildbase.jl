# The build's Base (traits §16; compiler §7.6). A `juliac` build replaces some of Base's and the
# standard libraries' methods by forms a closed build can compile: printing a type, `sprint`,
# deprecation warnings (the build script's files `juliac-trim-base.jl` and `juliac-trim-stdlib.jl`), and,
# for `make_executable` and `make_library`, the text of an error and logging (`build_errors.jl`).
# The check that answers for the build (`fully_typed`) infers against the same replacements: the
# files' method definitions are read into an overlay method table, which the compiler's
# check lays over the session's methods. The session's own methods and code are not touched.
#
# The files are read when the library's image is made, so that code a check leaves for every program can
# rest on them, and be kept in an image itself. What they replace in a standard library that is not loaded
# then is read at a session's first check that finds it loaded.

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
    _define!(Base, :(showerror(io::IO, e::$T) = print(io, _built_name(e))))
    m = only(_make_methods!())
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

# The files write each definition for a module of Julia's (`@eval Base begin … end`). A process that writes an image evaluates
# nothing in a closed module, for it would not be kept: the definitions are evaluated in a module of the library that stands
# for Julia's, one for each. Every name of Julia's module that a definition uses is imported there first; the functions and
# types the files add are this module's own. In the build they are Julia's module's.
const _BUILD_MODULES = Pair{Module,Module}[]
function _build_module(mod::Module)
    Base.moduleroot(mod) === @__MODULE__() && return mod
    for (m, s) in _BUILD_MODULES
        m === mod && return s
    end
    name = Symbol("BuildBase_", join(fullname(mod), "_"))
    # (in a session, for a standard library loaded since: made without the checks at a module's end, which it has no use for)
    s = ccall(:jl_generating_output, Cint, ()) != 0 ? Core.eval(@__MODULE__, Expr(:module, false, name, Expr(:block)))::Module :
        ccall(:jl_new_module, Ref{Module}, (Any, Any), name, @__MODULE__)
    push!(_BUILD_MODULES, mod => s)
    return s
end
# what the build's files define under `name` in `mod`
_built(mod::Module, name::Symbol) = Base.invokelatest(getglobal, _build_module(mod), name)

# `ex`, written for `mod`, as it is evaluated in `mod`'s build module `s`: `mod`'s names it uses are imported, and a name that
# the files add to another of Julia's modules (`Base._built_print`) is read where it is defined
_for_build_module(@nospecialize(ex), mod::Module, s::Module) = (s === mod || _import_names!(ex, mod, s); _for_build_module(ex, mod))
function _import_names!(@nospecialize(ex), mod::Module, s::Module)
    if ex isa Symbol
        Base.invokelatest(isdefinedglobal, mod, ex) || return nothing
        Base.invokelatest(isdefinedglobal, s, ex) && Base.invokelatest(getglobal, s, ex) === Base.invokelatest(getglobal, mod, ex) ||
            Core._import(s, mod, ex, ex, true)
    elseif ex isa Expr
        for a in ex.args
            _import_names!(a, mod, s)
        end
    end
    return nothing
end
function _for_build_module(@nospecialize(ex), mod::Module)
    ex isa Expr || return ex
    if ex.head === :. && length(ex.args) == 2 && ex.args[1] === :Base && ex.args[2] isa QuoteNode
        n = ex.args[2].value
        n isa Symbol && !isdefinedglobal(Base, n) && return GlobalRef(_build_module(Base), n)
    end
    return Expr(ex.head, Any[_for_build_module(a, mod) for a in ex.args]...)
end

# A definition of the files, written for `mod`: of a function they add, a method of the build module's; else laid over, and then
# the method is `mod`'s, as in the build. The files define some methods twice, the later one in the place of the earlier, which
# an image cannot hold: the methods are made once a file's definitions are read, the last of each signature (`_make_methods!`)
function _define!(mod::Module, @nospecialize(ex))
    s = _build_module(mod)
    name = _definition_name(ex)
    added = name isa Symbol && (s === mod || !Base.invokelatest(isdefinedglobal, mod, name))
    ex = _for_build_module(ex, mod, s)
    added || (ex = Expr(:macrocall, GlobalRef(Base.Experimental, Symbol("@overlay")), LineNumberNode(0, :none), GlobalRef(@__MODULE__, :_BUILD_BASE), ex))
    Core.eval(s, _methods_of(Base.invokelatest(Meta.lower, s, ex), added ? s : mod, s))
    return nothing
end
const _TO_MAKE = Any[]                  # (method table, signature data, code, module, its signature)
_methods_of(@nospecialize(x), ::Module, ::Module) = x
function _methods_of(low::Expr, mod::Module, s::Module)
    if low.head === :thunk
        src = low.args[1]::Core.CodeInfo
        for (i, x) in enumerate(src.code)
            src.code[i] = _methods_of(x, mod, s)
        end
    elseif low.head === :method && length(low.args) == 3
        src = low.args[3]
        # (the code a generated function returns is read in its method's module, which must know the names the files add)
        src isa Core.CodeInfo && any(x -> Meta.isexpr(x, :meta) && !isempty(x.args) && x.args[1] === :generated, src.code) && (mod = s)
        return Expr(:call, GlobalRef(@__MODULE__, :_method_to_make), low.args[1], low.args[2], src isa Core.CodeInfo ? QuoteNode(src) : src, mod, s)
    elseif low.head === :(=) || low.head === :toplevel || low.head === :block
        return Expr(low.head, Any[_methods_of(a, mod, s) for a in low.args]...)
    end
    return low
end
function _method_to_make(@nospecialize(table), data::Core.SimpleVector, src, mod::Module, s::Module)
    sig = Tuple{data[1]...}
    for v in Iterators.reverse(data[2])
        sig = UnionAll(v, sig)
    end
    # (a definition's inner function, of its keyword arguments, is in no table but the session's: an image keeps such a method
    # where its module is the image's)
    over = table isa Core.MethodTable
    push!(_TO_MAKE, (over ? table : Core.methodtable, data, src, over ? mod : s, sig))
    return nothing
end
# the methods laid over in this session: no image of what earlier checks left knows them (`_load_left!`)
const _LAID_LATE = Method[]
# (in the latest world: the names imported and defined since the call began)
_make_methods!() = Base.invokelatest(_make_the_methods!)
function _make_the_methods!()
    made = Method[]
    for (i, (table, data, src, mod, sig)) in enumerate(_TO_MAKE)
        again = false
        for k in i+1:length(_TO_MAKE)
            x = _TO_MAKE[k]::Tuple{Any,Core.SimpleVector,Any,Module,Any}
            x[1] === table && x[5] == sig && (again = true; break)
        end
        again && continue
        push!(made, ccall(:jl_method_def, Any, (Any, Any, Any, Any), data, table, src, mod)::Method)
    end
    empty!(_TO_MAKE)
    ccall(:jl_generating_output, Cint, ()) == 0 && append!(_LAID_LATE, made)
    foreach(_end_what_it_replaces!, made)
    return made
end

# A method laid over once checks have left code: the code that calls what it replaces ends, as a method added to the
# session's own table ends it (compiler §7.6). (That a call finds no method there is ended by the table itself)
function _end_what_it_replaces!(m::Method)
    (ccall(:jl_generating_output, Cint, ()) != 0 || !isdefined(m, :external_mt)) && return nothing
    world = Base.get_world_counter()
    # (what the session's own table has for its calls, and what was laid over before it: a lookup leaves out what `m` hides)
    for (table, w) in ((nothing, world), (_BUILD_BASE, m.primary_world - 1)), r in something(Base._methods_by_ftype(m.sig, table, -1, w), ())
        for mi in Base.specializations((r::Core.MethodMatch).method)
            (isdefined(mi, :backedges) && typeintersect(mi.specTypes, m.sig) !== Union{}) || continue
            for e in copy(mi.backedges)
                e isa Core.CodeInstance && e.owner === _BUILD_BASE && e.max_world == typemax(UInt) &&
                    CC.closed_end_code!(e, world)       # (before this world, in which a check may ask next)
            end
        end
    end
    return nothing
end

# one statement of the files, written for `mod`: a method's definition goes to the overlay table
const _SETTINGS_TO_READ = Tuple{Module,Expr}[]
function _read_settings!()
    st = _BUILD_BASE_STATE
    for (mod, ex) in _SETTINGS_TO_READ
        setting = Base.invokelatest(_setting, mod, ex)
        setting === nothing ? push!(st.left_out, (mod, ex)) : (push!(st.settings, setting); push!(st.replaced, (mod, ex)))
    end
    empty!(_SETTINGS_TO_READ)
    return nothing
end
const _ONLY_NEW = Ref{Union{Nothing,Set{Module}}}(nothing)     # modules whose replacements are laid already (`_read_loaded!`)
function _overlay_eval(mod::Module, @nospecialize(ex))
    st = _BUILD_BASE_STATE
    _ONLY_NEW[] === nothing || !(mod in _ONLY_NEW[]) || return nothing
    if ex isa LineNumberNode || ex === nothing
    elseif Meta.isexpr(ex, :block)
        for a in ex.args
            _overlay_eval(mod, a)
        end
    elseif ex isa Expr && _is_overlay_definition(ex)
        try
            _define!(mod, ex)
            push!(st.replaced, (mod, ex))
        catch
            push!(st.left_out, (mod, ex))
        end
    elseif Meta.isexpr(ex, :struct)         # one the files add
        s = _build_module(mod)
        Core.eval(s, _for_build_module(ex, mod, s))
        push!(st.replaced, (mod, ex))
    elseif Meta.isexpr(ex, :call) && ex.args[1] === :setfield!      # (read once the methods are there)
        push!(_SETTINGS_TO_READ, (mod, ex))
    elseif _rebinding(mod, ex) !== nothing
        # `const f = g`, `g` a function the files add: the build's calls through the name `f` are calls of `g`.
        # Laid over as a method of `f` that calls `g` with its arguments, which every call through the name takes
        name, other = _rebinding(mod, ex)
        try
            _define!(mod, :($name(args...; kwargs...) = $other(args...; kwargs...)))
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
    s = _build_module(mod)
    x = try Core.eval(s, _for_build_module(ex.args[2], mod, s)) catch; return nothing end
    v = try Core.eval(s, _for_build_module(ex.args[4], mod, s)) catch; return nothing end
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
    (Base.invokelatest(isdefinedglobal, mod, name) && Base.invokelatest(isdefinedglobal, _build_module(mod), other)) || return nothing
    f, g = Base.invokelatest(getglobal, mod, name), _built(mod, other)
    # a builtin has no methods to lay over: Core's `invokelatest` is read by the closed rules (compiler §7.6)
    (f isa Function && g isa Function && f !== g && !(f isa Core.Builtin)) || return nothing
    return (name, other)
end

# The functions of Julia's the library's two files replace methods of, by name. A process that writes an image does not read
# the build's Base (`_build_base`): the closed check there meets the session's methods of them, whose calls left to run time
# (`show` of a type) are none in a build. So it has no answer for a call below one that prints or reads (it takes an `IO`),
# and refuses none (`_read_refusals`).
const _REPLACED_NAMES = Set{Symbol}()
function _note_replaced!(@nospecialize(st))
    st isa Expr && _is_overlay_definition(st) || return nothing
    name = _definition_name(st)
    name isa Expr && Meta.isexpr(name, :.) && (name = (name.args[2]::QuoteNode).value)
    name isa Symbol && push!(_REPLACED_NAMES, name)
    return nothing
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

# The library's own files hold only `@eval Mod begin … end`
function _read_build_errors(file::String)
    for ex in Meta.parseall(read(file, String); filename = file).args
        Meta.isexpr(ex, :macrocall) || continue
        mod = Core.eval(@__MODULE__, ex.args[3])::Module
        for st in (Core.eval(@__MODULE__, Expr(:quote, ex.args[4]))::Expr).args
            _overlay_eval(mod, st)
            _note_replaced!(st)
        end
    end
    return nothing
end
# The build script's files: their `@eval Mod begin … end` is this module's, which lays the definitions over, and so are their
# other statements (`_LaidOver`)
baremodule _BuildScript end
Core.eval(_BuildScript, :(import Base; using Base; macro eval(mod, ex); Expr(:call, $_overlay_eval, esc(mod), esc(Expr(:quote, ex))); end;
                          macro eval(ex); Expr(:call, $_overlay_eval, $_BuildScript, esc(Expr(:quote, ex))); end))
_read_build_script(file::String) = Base.invokelatest(Base.include, _LaidOver(_BuildScript), _BuildScript, file)

# a statement of the build script's own files, for `include`: a definition is laid over
struct _LaidOver <: Function
    mod::Module
end
(l::_LaidOver)(@nospecialize(ex)) =
    ex isa Expr && _is_overlay_definition(ex) ? Expr(:call, GlobalRef(@__MODULE__, :_overlay_eval), l.mod, QuoteNode(ex)) : ex

# The standard libraries whose methods the file replaces, named in it (`PkgId(UUID(…), "Name")`): those that are not loaded yet
function _named_packages(@nospecialize(ex), out::Vector{Base.PkgId} = Base.PkgId[])
    ex isa Expr || return out
    if ex.head === :call && length(ex.args) == 3 && _macro_name(ex.args[1]) === :PkgId && ex.args[3] isa String
        push!(out, Core.eval(@__MODULE__, ex)::Base.PkgId)
    else
        foreach(a -> _named_packages(a, out), ex.args)
    end
    return out
end
const _NOT_LOADED = Base.PkgId[]
_note_not_loaded!() = filter!(p -> Base.maybe_root_module(p) === nothing, _NOT_LOADED)

function _read_build_base!()
    st = _BUILD_BASE_STATE
    st.read = true
    st.files = _build_base_files()
    for file in st.files
        include_dependency(file)
        try
            if file in (_BUILD_ERRORS, _BUILD_IO)
                _read_build_errors(file)
            else
                append!(_NOT_LOADED, _named_packages(Meta.parseall(read(file, String))))
                _read_build_script(file)
            end
        catch err
            @warn "the build's replacements of Base could not be read; the fully typed check runs without them" file exception = (err, catch_backtrace())
        end
    end
    _make_methods!()
    _read_settings!()
    _note_not_loaded!()
    return nothing
end
# a standard library loaded since: what the files replace in it, and in no module read before
function _read_loaded!()
    n = length(_NOT_LOADED)
    (n == 0 || length(_note_not_loaded!()) == n) && return nothing
    _ONLY_NEW[] = Set{Module}(first.(_BUILD_MODULES))
    try
        for file in _BUILD_BASE_STATE.files
            file in (_BUILD_ERRORS, _BUILD_IO) || basename(file) == "juliac-trim-base.jl" || _read_build_script(file)
        end
        _make_methods!()
        _read_settings!()
    finally
        _ONLY_NEW[] = nothing
    end
    return nothing
end

"""
The overlay method table with the build's replacements of Base's methods, read from the build
script's files when the library was precompiled; `nothing` where this Julia has no such files. (A process that
writes an image defines nothing in it: it reads what the library's image holds, not the replacements in a
standard library loaded since.)
"""
function _build_base()
    ccall(:jl_generating_output, Cint, ()) != 0 && return _laid_base()
    _runtime_site(_read_loaded!)
    _runtime_site(_load_left!)                      # (what earlier sessions' checks left, once the replacements are laid)
    return _laid_base()
end
_laid_base() = isempty(_BUILD_BASE_STATE.replaced) ? nothing : _BUILD_BASE

# Whether a program's check leaves its code that holds for every program to the checks after it (compiler §7.6), owned by the
# table of the build's Base
const _KEEP_CHECKS = Ref(true)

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

_read_build_base!()

# what a session still reads: a standard library loaded later, and an error printed by name
precompile(_read_loaded!, ())
precompile(_read_build_script, (String,))
precompile(_overlay_eval, (Module, Expr))
precompile(_define!, (Module, Expr))
precompile(_make_the_methods!, ())
precompile(_end_what_it_replaces!, (Method,))
precompile(_end_what_it_replaces!, (Method,))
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
