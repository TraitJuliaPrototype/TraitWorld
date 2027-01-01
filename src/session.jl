# The definitions of a session, for a build of a function written at the prompt (traits §16): the build's process loads what
# the session holds, by replaying its definitions. Two questions, and no guess at either:
# - *Which inputs are this session's?* The prompt's history is a file that every prompt open at once writes to, and an entry of
#   it does not say whose it is. So the library notes each input as it is evaluated. An input from before the library was
#   loaded, or one that ended with an error, is replayed where what it defines is what the session holds (`_held`).
# - *What does the program need?* `main`'s definition, those of the names it mentions, and so on; the methods and memberships
#   that the types reached give to others' functions and traits. A struct is replayed as the session holds it: by its text
#   where an input has it, else from the type, whatever made it (a macro, `eval`). A name the program needs and no definition
#   gives is refused here, before a build that would find it missing, or a program that would.

"""
One input of the session: its text, its number in the prompt (`REPL[n]`, the file of what it defines), whether this session
ran it to its end, and the world it began in. A number or a world that is not known is 0.
"""
struct _Input
    text::String
    n::Int
    ran::Bool
    world::UInt
end
_Input(text::String) = _Input(text, 0, true, 0)

# ---- the inputs of this session's prompt ----------------------------------------------------------

const _INPUTS = _Input[]                # in the order they were evaluated
const _INPUTS_NOTED = Ref(false)        # whether a prompt of this session shows its inputs
const _LAST_NOTED = Ref(false)          # whether the last thing evaluated is the last of these (not a shell command, `;ls`)

# The prompt, its history and where in it this session began. (An entry has its mode and its text. Entries of other prompts come
# in between where this one writes to the file.) The types are REPL's, which the library does not load: their values are `Any` here,
# read by builtins that need no code of theirs, so this code is in the library's image and no session compiles it at `using`.
struct _Prompt
    repl::Any
    history::Any            # a vector of the entries
    start::Int
    _Prompt(@nospecialize(repl), @nospecialize(history), start::Int) = new(repl, history, start)
end
_field(@nospecialize(x), s::Symbol) = isdefined(x, s) ? getfield(x, s) : nothing
function _prompt_history()
    repl = isdefined(Base, :active_repl) ? Base.active_repl : nothing
    modes = _field(_field(repl, :interface), :modes)
    modes isa Vector || return nothing
    for mode in Core.svec(modes...)
        hp = _field(mode, :hist)
        history, start = _field(hp, :history), _field(hp, :start_idx)
        history !== nothing && start isa Int && return _Prompt(repl, history, start)
    end
    return nothing
end
# an entry of the history as an input of this session, where it is Julia code
function _entry_input(p::_Prompt, i::Int, ran::Bool, world::UInt)
    entry = p.history[i]
    _field(entry, :mode) === :julia || return nothing
    text = _field(entry, :content)
    return _Input(text isa String ? text : String(text)::String, max(i - p.start + 1, 1), ran, world)
end

# At each input of the prompt, before it is evaluated (one of the REPL's `ast_transforms`): the prompt has just written it to its
# history as the last entry. (The entry's text can change later: the prompt keeps an edit of an old line there, run or not.)
function _note_input(@nospecialize(ex))
    _runtime_site(_note_last_input, ex)
    return ex
end
function _note_last_input(@nospecialize(ex))
    ex isa Expr && any(a -> !(a isa LineNumberNode || a === nothing), ex.args) || return nothing      # (a line of blanks is no entry)
    got = _prompt_history()
    got === nothing && return nothing
    # the input before this one ended with an error: what it defined up to there is asked of the session
    if _field(got.repl, :waserror) === true && _LAST_NOTED[] && !isempty(_INPUTS)
        x = last(_INPUTS)
        _INPUTS[end] = _Input(x.text, x.n, false, x.world)
    end
    n = length(got.history)::Int
    input = n == 0 ? nothing : _entry_input(got, n, true, Base.get_world_counter())
    _LAST_NOTED[] = input !== nothing
    input === nothing || push!(_INPUTS, input)
    return nothing
end

# Where a process loads the library: from here on the prompt shows its inputs; those before it are taken from the history. The
# prompt is there already (a package's load callback, still within the input that loads the library), or comes later (a script,
# `startup.jl`: the prompt's hook). A program that a build writes has neither, and holds neither.
function _inputs_init!()
    _callback_once!(_note_inputs!, true, Base.repl_hooks)
    _callback_once!(_inputs_at_load!)
    return nothing
end
function _inputs_at_load!(_pkg = nothing)
    (_INPUTS_NOTED[] || Base.active_repl_backend === nothing || ccall(:jl_generating_output, Cint, ()) != 0) && return nothing
    _runtime_site(_note_inputs!, nothing)
    got = _runtime_site(_prompt_history)
    got === nothing || _runtime_site(_inputs_before!, got)
    return nothing
end
function _note_inputs!(@nospecialize(repl))
    b = Base.active_repl_backend
    # (a prompt that starts copies the list its module has)
    list = _field(b === nothing ? parentmodule(typeof(repl)) : b, b === nothing ? :repl_ast_transforms : :ast_transforms)
    list isa Vector{Any} || return nothing
    any(f -> f === _note_input, list) || push!(list, _note_input)
    _INPUTS_NOTED[] = true
    return nothing
end
function _inputs_before!(p::_Prompt)
    n = length(p.history)::Int
    for i in max(1, p.start):n
        # the last one is being evaluated: it loads the library
        input = _entry_input(p, i, i == n, UInt(0))
        input === nothing || push!(_INPUTS, input)
    end
    _LAST_NOTED[] = !isempty(_INPUTS)
    return nothing
end

"The inputs of this session's prompt, in order; `nothing` where it has none."
_prompt_inputs() = _INPUTS_NOTED[] && !isempty(_INPUTS) ? copy(_INPUTS) : nothing

# ---- what a statement defines ---------------------------------------------------------------------

const _DEFINING_MACROS = (Symbol("@trait"), Symbol("@implement"), Symbol("@trait_module"), Symbol("@enum"),
                          Symbol("@kwdef"), Symbol("@main"), Symbol("@ccallable"), Symbol("@joint_owners"))

# whether a top-level statement defines something a build needs: a module, a type, a function, a
# constant, an import, a trait or a membership. Anything else (a call, an assignment to a global, a
# `make_executable`) is the session's own doing and is not replayed.
function _is_session_definition(@nospecialize(ex))
    ex isa Expr || return false
    h = ex.head
    h in (:using, :import, :export, :public, :struct, :abstract, :primitive, :module, :const, :macro) && return true
    h === :function && return length(ex.args) >= 1 && !(ex.args[1] isa Expr && ex.args[1].head === :tuple)
    if h === :(=)
        l = ex.args[1]
        while l isa Expr && l.head in (:where, :(::))
            l = l.args[1]
        end
        return l isa Expr && l.head === :call
    end
    if h === :macrocall
        name = ex.args[1]
        name isa Expr && name.head === :. && (name = name.args[end]; name isa QuoteNode && (name = name.value))
        name isa GlobalRef && (name = name.name)
        name in _DEFINING_MACROS && return true
        return any(_is_session_definition, ex.args[2:end])       # `@inline f(x) = …`, a docstring on a definition
    end
    h === :call && ex.args[1] === :include && return true
    (h === :block || h === :toplevel) && return any(_is_session_definition, ex.args)
    return false
end

# the top-level statements of a session's inputs, each with its source text. Statements joined by `;`
# on one line parse as one; they are taken apart, and printed from their expressions. With each, its input's index.
function _statements(inputs::Vector{String})
    stmts = Tuple{String,Any,Int}[]
    for (k, input) in enumerate(inputs)
        pos = 1
        while pos <= ncodeunits(input)
            ex, next = try Meta.parse(input, pos; greedy = true, raise = false) catch; (nothing, ncodeunits(input) + 1) end
            next > pos || break
            if ex isa Expr && ex.head === :toplevel
                for sub in ex.args
                    sub isa LineNumberNode && continue
                    push!(stmts, (string(Base.remove_linenums!(deepcopy(sub))), sub, k))
                end
            elseif ex !== nothing && !(ex isa Expr && ex.head in (:error, :incomplete))
                push!(stmts, (String(strip(input[pos:prevind(input, next)], [' ', '\n', ';'])), ex, k))
            end
            pos = next
        end
    end
    return stmts
end

"The definitions among a session's inputs, as source text, and the number of statements left out."
function _definitions(inputs::Vector{String})
    stmts = _statements(inputs)
    kept = String[t for (t, ex, _) in stmts if _is_session_definition(ex)]
    return kept, length(stmts) - length(kept)
end

# every symbol a statement mentions
function _symbols!(out::Set{Symbol}, @nospecialize(ex))
    if ex isa Symbol
        push!(out, ex)
    elseif ex isa QuoteNode
        ex.value isa Symbol && push!(out, ex.value)
    elseif ex isa Expr
        foreach(a -> _symbols!(out, a), ex.args)
    end
    return out
end

_defname(@nospecialize(x)) =
    x isa Symbol ? x :
    x isa Expr && x.head in (:curly, :where, :(::), :(<:), :call, :macrocall) ? _defname(x.args[x.head === :macrocall ? end : 1]) :
    x isa Expr && x.head === :. ? (x.args[end] isa QuoteNode ? x.args[end].value : nothing) : nothing

# the names a definition gives: a function's, a type's, a constant's, a module's, a trait's and its
# operations'. An import, an `include` and a membership give none.
function _defined!(out::Set{Symbol}, @nospecialize(ex))
    ex isa Expr || return out
    h = ex.head
    if h === :function || h === :macro
        n = _defname(ex.args[1]); n === nothing || push!(out, h === :macro ? Symbol("@", n) : n)
    elseif h === :(=)
        for l in (Meta.isexpr(ex.args[1], :tuple) ? ex.args[1].args : ex.args[1:1])        # `const a, b = 1, 2`
            n = _defname(l); n === nothing || push!(out, n)
        end
    elseif h === :struct
        n = _defname(ex.args[2]); n === nothing || push!(out, n)
    elseif h === :abstract || h === :primitive || h === :module
        n = _defname(ex.args[h === :module ? 2 : 1]); n === nothing || push!(out, n)
    elseif h === :const
        foreach(a -> _defined!(out, a), ex.args)
        ex.args[1] isa Symbol && push!(out, ex.args[1])
    elseif h === :macrocall
        name = ex.args[1]
        name isa Expr && name.head === :. && (name = name.args[end]; name isa QuoteNode && (name = name.value))
        name isa GlobalRef && (name = name.name)
        args = Any[a for a in ex.args[2:end] if !(a isa LineNumberNode)]
        if name === Symbol("@trait") && !isempty(args)
            n = _defname(args[1]); n === nothing || push!(out, n)
            # a trait's operations are functions of its module
            body = length(args) >= 2 ? args[end] : nothing
            if body isa Expr && body.head === :block
                for item in body.args
                    item isa Expr || continue
                    n = _defname(item.head === :(=) ? item.args[1] : item)
                    n === nothing || push!(out, n)
                end
            end
        elseif name === Symbol("@enum") && !isempty(args)
            for a in args, x in (Meta.isexpr(a, :block) ? a.args : (a,))
                n = _defname(Meta.isexpr(x, :(=)) ? x.args[1] : x); n === nothing || push!(out, n)
            end
        elseif name !== Symbol("@implement")
            foreach(a -> _defined!(out, a), args)
        end
    elseif h === :block || h === :toplevel
        foreach(a -> _defined!(out, a), ex.args)
    end
    return out
end

_always_replayed(@nospecialize(ex)) =
    ex isa Expr && (ex.head in (:using, :import) ||
                    (ex.head === :macrocall && _session_macro_name(ex) in (Symbol("@trait_module"), Symbol("@joint_owners"))))
function _session_macro_name(ex::Expr)
    name = ex.args[1]
    name isa Expr && name.head === :. && (name = name.args[end]; name isa QuoteNode && (name = name.value))
    name isa GlobalRef && (name = name.name)
    return name
end


# the definition in a statement, without the macros and the documentation around it
function _inner_definition(@nospecialize(ex))
    while ex isa Expr && ex.head === :macrocall && !(_session_macro_name(ex) in _DEFINING_MACROS)
        i = findlast(_is_session_definition, ex.args)
        i === nothing && return ex
        ex = ex.args[i]
    end
    ex isa Expr && ex.head === :macrocall && _session_macro_name(ex) === Symbol("@kwdef") && (ex = ex.args[end])
    return ex
end

# ---- a file the session included --------------------------------------------------------------------

# the file of an `include("…")` of the prompt, by its whole path; nothing for any other statement
function _included(@nospecialize(ex), dir::String = pwd())
    Meta.isexpr(ex, :call, 2) && ex.args[1] === :include && ex.args[2] isa String || return nothing
    file = normpath(joinpath(dir, ex.args[2]))
    return isfile(file) ? file : nothing
end
function _defined_in!(gives::Set{Symbol}, mentions::Set{Symbol}, file::String)
    for ex in Meta.parseall(read(file, String); filename = file).args
        ex isa Expr || continue
        inner = _included(ex, dirname(file))
        inner === nothing ? (_is_session_definition(ex) && _defined!(gives, ex); _symbols!(mentions, ex)) : _defined_in!(gives, mentions, inner)
    end
    return nothing
end

# ---- a struct as the session holds it ---------------------------------------------------------------

# the struct types a name of `Main` has stood for, the oldest first, each with the world it was defined in: a struct defined again leaves the earlier one to what was
# defined with it
function _structs_of(name::Symbol)
    out = Pair{Any,UInt}[]
    isdefinedglobal(Main, name) || return out
    b = convert(Core.Binding, GlobalRef(Main, name))
    p = isdefined(b, :partitions) ? b.partitions : nothing
    while p !== nothing
        if Base.binding_kind(p) == Base.PARTITION_KIND_CONST
            T = Base.partition_restriction(p)
            D = Base.unwrap_unionall(T)
            D isa DataType && T isa Type && D.name.module === Main && D.name.name === name && isstructtype(D) &&
                !isabstracttype(D) && !(D <: Function) && !any(S -> first(S) === T, out) && pushfirst!(out, T => UInt(p.min_world))
        end
        p = isdefined(p, :next) ? p.next : nothing
    end
    return out
end

# whether a struct's text and a type are one: the fields and their types. A type written with a name that is not known, or a
# variable of the struct's own, is taken for the same.
function _same_struct(ex::Expr, @nospecialize(T))
    D = Base.unwrap_unionall(T)::DataType
    ismutabletype(D) == (ex.args[1] === true) || return false
    names, types = Symbol[], Any[]
    for f in (ex.args[3]::Expr).args
        f isa Expr && f.head in (:const, :macrocall) && (f = f.args[end])           # `const a::T`, `@atomic a::T`
        f isa Expr && f.head === :(=) && f.args[1] isa Union{Symbol,Expr} && !(Meta.isexpr(f.args[1], (:call, :where))) && (f = f.args[1])   # `@kwdef`
        f isa Symbol && (push!(names, f); push!(types, Any))
        Meta.isexpr(f, :(::), 2) && f.args[1] isa Symbol && (push!(names, f.args[1]); push!(types, f.args[2]))
    end
    names == collect(Symbol, fieldnames(D)) || return false
    for (t, F) in zip(types, fieldtypes(D))
        S = t === Any ? Any : try Core.eval(Main, t) catch; continue end
        F isa Type && !Base.has_free_typevars(F) || continue
        S isa Type && _type_source(S) == _type_source(F) || return false
    end
    return true
end

# the struct as text, from the type
function _struct_text(name::Symbol, @nospecialize(T))
    vars, D = TypeVar[], T
    while D isa UnionAll
        push!(vars, D.var); D = D.body
    end
    D = D::DataType
    io = IOBuffer()
    print(io, ismutabletype(D) ? "mutable struct " : "struct ", sprint(Base.show_sym, name))
    isempty(vars) || print(io, "{", join((_variable_source(v) for v in vars), ", "), "}")
    supertype(D) === Any || print(io, " <: ", _type_source(supertype(D)))
    for i in 1:fieldcount(D)
        F = fieldtype(D, i)
        print(io, "\n    ", ismutabletype(D) && isconst(D, i) ? "const " : "", Base.isfieldatomic(D, i) ? "@atomic " : "",
              sprint(Base.show_sym, fieldname(D, i)), F === Any ? "" : string("::", _type_source(F)))
    end
    print(io, "\nend")
    return String(take!(io))
end
_variable_source(v::TypeVar) = string(v.lb === Union{} ? "" : string(_type_source(v.lb), " <: "), v.name, v.ub === Any ? "" : string(" <: ", _type_source(v.ub)))

# the input of the prompt that made a type, or a method: 0 where it was none
function _input_number(m::Method)
    x = match(r"^REPL\[(\d+)\]$", String(m.file))
    return x === nothing ? 0 : parse(Int, x[1])
end
_own_constructors(@nospecialize(T)) = Method[m for m in methods(T) if Base.moduleroot(m.module) === Main]
# a constructor Julia makes for each struct: a value for each field, converted, and nothing else done with it. (One that is
# written in the struct reads the struct's name.)
const _CONSTRUCTOR_CALLS = (GlobalRef(Core, :apply_type), GlobalRef(Core, :fieldtype), GlobalRef(Core, :isa), GlobalRef(Base, :convert))
function _is_default_constructor(m::Method)
    for x in Base.uncompressed_ast(m).code
        Meta.isexpr(x, :(=)) && (x = x.args[2])
        x isa GlobalRef && return false
        Meta.isexpr(x, :call) && !any(c -> c == x.args[1], _CONSTRUCTOR_CALLS) && return false
        x isa Expr && !(x.head in (:call, :new, :static_parameter)) && return false
    end
    return true
end

# ---- whether the session holds what a statement defines ---------------------------------------------

# For a statement of an input that this session is not known to have run to its end: `true`, `false`, or `nothing` where what
# the session holds does not say. (The method's file is the input's name, so a method shows whose input it is.)
function _held(@nospecialize(ex), n::Int)
    ex.head in (:using, :import) && return _imports_held(ex)
    file = _included(ex)
    file === nothing || return haskey(_INCLUDED, file)
    def = _inner_definition(ex)
    h = def.head
    if h === :function || h === :macro || (h === :(=) && !Meta.isexpr(ex, :const))
        name = def.args[1]
        while name isa Expr && name.head in (:where, :(::), :call, :curly)
            name.head === :(::) && length(name.args) == 1 && return nothing         # an object that is called
            name = name.args[1]
        end
        f = try Core.eval(Main, h === :macro ? Symbol("@", name) : name) catch; return false end
        return any(m -> _input_number(m) == n, methods(f))
    end
    names = _defined!(Set{Symbol}(), ex)
    all(s -> isdefinedglobal(Main, s), names) || return false
    if h === :struct
        return any(T -> _same_struct(def, first(T)), _structs_of(_defname(def.args[2])::Symbol))
    elseif h === :abstract || h === :primitive
        return all(s -> (T = getglobal(Main, s); T isa Type && nameof(T) === s && isabstracttype(T) == (h === :abstract)), names)
    elseif h === :const && Meta.isexpr(def.args[1], :(=)) && def.args[1].args[1] isa Symbol
        x = def.args[1].args[2]
        x isa Union{Number,String,Char,Bool,QuoteNode} || return nothing
        return getglobal(Main, def.args[1].args[1]) === (x isa QuoteNode ? x.value : x)
    end
    any(s -> (f = getglobal(Main, s); f isa Function && any(m -> _input_number(m) == n, methods(f))), names) && return true
    return nothing
end
function _imports_held(ex::Expr)
    for a in ex.args
        list = Meta.isexpr(a, :(:)) ? a.args[2:end] : ()
        whole = Meta.isexpr(a, :(:)) ? a.args[1] : a
        path = Meta.isexpr(whole, :as) ? whole.args[1] : whole
        Meta.isexpr(path, :.) && path.args[1] isa Symbol || return false
        M = path.args[1] === :. ? Main : begin
            id = path.args[1] in (:Base, :Core, :Main) ? nothing : Base.identify_package(String(path.args[1]))
            id !== nothing ? get(Base.loaded_modules, id, nothing) :
                path.args[1] in (:Base, :Core, :Main) ? getglobal(Main, path.args[1]) : nothing
        end
        M === nothing && return false
        for s in path.args[2:end]
            s === :. && continue
            (M isa Module && isdefined(M, s)) || return false
            M = getglobal(M, s)
        end
        if isempty(list) && ex.head === :using && whole === path
            M isa Module && any(m -> m === M, ccall(:jl_module_usings, Any, (Any,), Main)::Vector{Any}) || return false
            continue
        end
        for x in (isempty(list) ? (whole,) : list)
            s = Meta.isexpr(x, :as) ? x.args[2] : last(x.args)
            isdefinedglobal(Main, s) || return false
        end
    end
    return true
end

# ---- what the program needs --------------------------------------------------------------------------

# The names of the types that a method's signature, or a membership, speaks of; nothing for a statement that gives a name of
# the session's own, which is needed where the name is. A method that the session gives a function of someone else's
# (`Base.show(io::IO, v::Visit) = …`) is called where no code of the program names it.
function _speaks_of(@nospecialize(ex), own::Set{Symbol})
    if ex isa Expr && ex.head === :macrocall && _session_macro_name(ex) === Symbol("@implement")
        args = Any[a for a in ex.args[2:end] if !(a isa LineNumberNode)]
        length(args) >= 2 || return nothing
        s = intersect!(_symbols!(Set{Symbol}(), args[2]), own)
        return isempty(s) ? intersect!(_symbols!(Set{Symbol}(), args[1]), own) : s
    end
    def = _inner_definition(ex)
    def isa Expr && def.head in (:function, :(=)) || return nothing
    sig, out = def.args[1], Set{Symbol}()
    while sig isa Expr && sig.head in (:where, :(::))
        sig.head === :where && foreach(v -> _symbols!(out, v), sig.args[2:end])
        sig = sig.args[1]
    end
    Meta.isexpr(sig, :call) || return nothing
    f = sig.args[1]
    if Meta.isexpr(f, :(::))                                 # an object that is called
        _symbols!(out, f.args[end])
    elseif f isa Symbol
        (f in own || !isdefinedglobal(Main, f) || Base.moduleroot(Base.binding_module(Main, f)) === Main) && return nothing
    elseif !Meta.isexpr(f, :.)
        return nothing
    end
    for a in sig.args[2:end], x in (Meta.isexpr(a, :parameters) ? () : (a,))
        while Meta.isexpr(x, (:kw, :(=), :..., :macrocall))
            x = x.args[x.head === :macrocall ? length(x.args) : 1]
        end
        Meta.isexpr(x, :(::)) && _symbols!(out, x.args[end])
    end
    return intersect!(out, own)
end

# the global names that a definition's code reads, exactly (`_symbols!` holds the names of its variables, too)
function _free_names!(out::Set{Symbol}, @nospecialize(ex))
    return _globals_in!(out, try Meta.lower(Main, ex) catch; nothing end)
end
function _globals_in!(out::Set{Symbol}, @nospecialize(x))
    if x isa GlobalRef
        x.mod === Main && push!(out, x.name)
    elseif x isa Expr
        foreach(a -> _globals_in!(out, a), x.args)
    elseif x isa Core.CodeInfo
        foreach(a -> _globals_in!(out, a), x.code)
    elseif x isa Core.ReturnNode
        isdefined(x, :val) && _globals_in!(out, x.val)
    elseif x isa Core.GotoIfNot
        _globals_in!(out, x.cond)
    end
    return out
end
# whether `Main` itself holds the name: not a package's, by `using`, and no module that an import names
function _is_mains(s::Symbol)
    isdefinedglobal(Main, s) && !(getglobal(Main, s) isa Module) || return false
    kind = Base.binding_kind(Main, s)
    return kind in (Base.PARTITION_KIND_CONST, Base.PARTITION_KIND_GLOBAL, Base.PARTITION_KIND_DECLARED, Base.PARTITION_KIND_BACKDATED_CONST)
end

"""
The definitions among a session's inputs that `root` depends on, as source text in the session's order, and the number of
statements left out. A definition is kept where it gives a name that is needed; what it mentions is needed in turn. A
method for someone else's function, and a membership (`@implement X S`), are kept where a type of the session they speak
of is needed, or where they speak of none. Imports are always kept. A struct that no statement writes out is given as the
session holds it. `said` takes the definitions that may be another session's.
"""
function _needed_definitions(inputs::Vector{_Input}, root::Symbol; said::Vector{String} = String[])
    stmts = _statements(String[x.text for x in inputs])
    N = length(stmts)
    texts = String[t for (t, _, _) in stmts]
    isdef, gives, mentions = falses(N), [Set{Symbol}() for _ in 1:N], [Set{Symbol}() for _ in 1:N]
    unsure = Int[]
    for (i, (_, ex, k)) in enumerate(stmts)
        _symbols!(mentions[i], ex)
        _is_session_definition(ex) || continue
        if !inputs[k].ran
            held = _held(ex, inputs[k].n)
            held === false && continue                       # another session's, or of an input that failed
            held === nothing && push!(unsure, i)
        end
        isdef[i] = true
        file = _included(ex)
        if file === nothing
            _defined!(gives[i], ex)
        else
            _defined_in!(gives[i], mentions[i], file)
            texts[i] = "include($(repr(file)))"
        end
    end
    # (a constant that this session gave a value again, after: the session holds the later one)
    for i in filter(i -> Meta.isexpr(_inner_definition(stmts[i][2]), :const), unsure)
        any(j -> isdef[j] && !(j in unsure) && Meta.isexpr(_inner_definition(stmts[j][2]), :const) && issubset(gives[i], gives[j]), i+1:N) || continue
        isdef[i] = false; empty!(gives[i])
    end
    filter!(i -> isdef[i], unsure)
    own = reduce(union!, gives; init = Set{Symbol}())
    # (a name for a type, `const Doses = Vector{Dose}`: who speaks of it speaks of what it names)
    for _ in 1:2, i in 1:N
        isdef[i] && Meta.isexpr(stmts[i][2], :const) || continue
        foreach(s -> s in own && !(s in gives[i]) && push!(mentions[i], s), mentions[i])
    end
    aliases = [i for i in 1:N if isdef[i] && Meta.isexpr(stmts[i][2], :const)]
    # (a method defined again: the earlier one, and what it needs, is no part of the session)
    again = _defined_again(stmts, isdef)
    speaks = Any[isdef[i] ? _speaks_of(stmts[i][2], own) : nothing for i in 1:N]
    for s in speaks, i in aliases
        s === nothing || isdisjoint(gives[i], s) || union!(s, intersect(mentions[i], own))
    end
    keep = Bool[isdef[i] && !again[i] && (_always_replayed(stmts[i][2]) || (speaks[i] !== nothing && isempty(speaks[i]))) for i in 1:N]
    needed = Set{Symbol}((root,))
    foreach(i -> keep[i] && !_always_replayed(stmts[i][2]) && union!(needed, mentions[i]), 1:N)
    made, asked = Tuple{Int,String,Symbol}[], Set{Symbol}()  # structs from their types: after which statement
    changed = true
    while changed
        changed = false
        for s in setdiff(needed, asked)
            push!(asked, s)
            for (at, text) in _structs_without_text(s, stmts, inputs, isdef, gives, mentions)
                push!(made, (at, text, s))
                _symbols!(needed, Meta.parse(text))
                changed = true
            end
        end
        for i in 1:N
            (keep[i] || !isdef[i] || again[i]) && continue
            isdisjoint(speaks[i] === nothing ? gives[i] : speaks[i], needed) && continue
            keep[i] = true
            union!(needed, mentions[i])
            changed = true
        end
    end
    kept = Int[i for i in 1:N if keep[i]]
    for i in unsure
        keep[i] && !_always_replayed(stmts[i][2]) || continue
        any(j -> j != i && !isdisjoint(gives[i], gives[j]), unsure) && throw(BuildError(string("an input of the prompt from before TraitWorld was loaded, or one that ended with an error, may be another ",
            "session's: the prompt's history does not say whose it is, and two of them give ", join(gives[i], ", "), ". Enter the right one again"), texts[i]))
        push!(said, texts[i])
    end
    # each name the program needs of the session is given by one of these
    if any(i -> root in gives[i], kept)
        given = Set{Symbol}()
        foreach(i -> union!(given, gives[i]), kept)
        foreach(m -> push!(given, m[3]), made)
        _refuse_missing(Any[stmts[i][2] for i in kept], given, stmts, isdef, mentions)
    elseif isdefinedglobal(Main, root)
        throw(BuildError("this session's inputs hold no definition of `$root`: write it out at the prompt, or in a file", ""))
    end
    out = String[]
    for i in 0:N
        i > 0 && keep[i] && push!(out, texts[i])
        for (at, text, _) in made
            at == i && push!(out, text)
        end
    end
    return out, N - length(kept)
end
_needed_definitions(inputs::Vector{String}, root::Symbol) = _needed_definitions([_Input(t) for t in inputs], root)

# which statements define methods that later ones all define again. (A method at a struct that the session has defined again is
# another one, though it reads the same: it stays.)
function _defined_again(stmts, isdef)
    out, later = falses(length(stmts)), Any[]
    for i in reverse(eachindex(stmts))
        isdef[i] && !(stmts[i][2].head in (:using, :import, :struct, :module)) || continue
        sigs = _signatures(stmts[i][2], Main)
        any(S -> any(T -> length(_structs_of(T)) > 1, _own_type_names(S)), sigs) && continue
        out[i] = !isempty(sigs) && all(S -> any(T -> S == T, later), sigs)
        append!(later, sigs)
    end
    return out
end
function _own_type_names(@nospecialize(T), out::Set{Symbol} = Set{Symbol}())
    T = Base.unwrap_unionall(T)
    if T isa Union
        foreach(t -> _own_type_names(t, out), Base.uniontypes(T))
    elseif T isa DataType
        T.name.module === Main && push!(out, T.name.name)
        foreach(t -> t isa Type && _own_type_names(t, out), T.parameters)
    end
    return out
end

# The structs a name stands for that no statement writes out, each with the statement after which it is defined: the one that
# made it: of the input in whose worlds the struct began, or, where these are not known, of the number that its constructor
# carries; else the next one that speaks of the name and defines nothing
function _structs_without_text(name::Symbol, stmts, inputs::Vector{_Input}, isdef, gives, mentions)
    out = Tuple{Int,String}[]
    types = _structs_of(name)
    isempty(types) && return out
    by = zeros(Int, length(types))
    k = 1
    for i in eachindex(stmts)
        isdef[i] && name in gives[i] || continue
        _included(stmts[i][2]) === nothing || return out
        def = _inner_definition(stmts[i][2])
        Meta.isexpr(def, :struct) || continue
        j = findnext(T -> _same_struct(def, first(T)), types, k)
        j === nothing && return out                          # (its text is the session's own: it stands)
        by[j] = i; k = j
    end
    last = 0
    for (j, (T, world)) in enumerate(types)
        if by[j] == 0
            made = _own_constructors(T)
            here(i) = i > last && !isdef[i] && name in mentions[i]
            k = findlast(x -> 0 < x.world < world, inputs)
            i = k === nothing ? nothing : findfirst(i -> stmts[i][3] == k && here(i), eachindex(stmts))
            if i === nothing
                n = maximum(_input_number, filter(_is_default_constructor, made); init = 0)
                i = findfirst(i -> here(i) && (n == 0 || inputs[stmts[i][3]].n in (0, n)), eachindex(stmts))
            end
            by[j] = i !== nothing ? i : max(last, k !== nothing ? something(findlast(x -> x[3] <= k, stmts), 0) :
                something(findfirst(x -> !_always_replayed(x[2]), stmts), length(stmts) + 1) - 1)      # (after the first imports)
            # a constructor of its own, whose text the session does not have
            for m in made
                _is_default_constructor(m) || any(i -> isdef[i] && name in gives[i] && inputs[stmts[i][3]].n in (0, _input_number(m)), eachindex(stmts)) ||
                    throw(BuildError(string("`", name, "` was defined by `", i === nothing ? "code of this session" : stmts[i][1], "` with a constructor of its own, ",
                        "whose text this session does not have: write the struct and the constructor out"), ""))
            end
            push!(out, (by[j], _struct_text(name, T)))
        end
        last = by[j]
    end
    return out
end

function _refuse_missing(kept::Vector{Any}, given::Set{Symbol}, stmts, isdef, mentions)
    free = Set{Symbol}()
    for ex in kept
        (_always_replayed(ex) || Meta.isexpr(ex, :module) || _included(ex) !== nothing) && continue
        _free_names!(free, ex)
        # (a macro can define more than its argument says)
        Meta.isexpr(ex, :macrocall) && try _defined!(given, macroexpand(Main, ex)) catch end
    end
    missed = sort!(Symbol[s for s in free if !(s in given) && !contains(String(s), '#') && _is_mains(s)])
    isempty(missed) && return nothing
    lines = String[]
    for s in missed
        v = getglobal(Main, s)
        i = findlast(i -> !isdef[i] && s in mentions[i], eachindex(stmts))
        from = i === nothing ? "" : string(" (`", _short_call(stmts[i][1]), "`)")
        push!(lines, string("  `", s, "`, ", Base.binding_kind(Main, s) != Base.PARTITION_KIND_CONST ?
            string("a variable of this session", from, ": a program takes a constant, `const ", s, " = …`, or an argument") :
            string(v isa Function ? "a function" : v isa Type ? "a type" : "a constant", " that no statement of this session writes out", from, ": write it out")))
    end
    throw(BuildError(string("the program needs what this session holds and none of its definitions gives"), join(lines, "\n")))
end
