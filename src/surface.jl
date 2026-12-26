# A fully typed module's surface rules as a report (the design of fully typed packages, rules 5, 6, 8, 12, with rule 7
# at each entry; its implementation plan §3.5, stage FT-2). `check_fully_typed(M)` gathers them and refuses nothing:
# the modes act on them at FT-4. The fix-it for rule 5 proposes declarations; it never applies one.

"""
    SurfaceFault

A fault of a module's surface: the rule (5, 6, 8 or 12), the item (a method, a declaration, a type's field), why, a
proposed fix where the fix-it has one (rule 5), and where the item is.
"""
struct SurfaceFault
    rule::Int
    what::String
    why::String
    fix::String
    file::Symbol
    line::Int
end

"""
    FullyTypedModuleReport

What [`check_fully_typed`](@ref) returns: the module, its fully typed mode (`:off`, `:warn`, `:enforce`), the faults of
its surface (rules 5, 6, 8, 12), each entry checked at its check signature (rule 7, `MethodCheck`), and the methods
exempt from rule 5 (Julia's untyped default constructors, checked at their callers; a method whose result is what a function given to it returns).
"""
struct FullyTypedModuleReport
    mod::Module
    mode::Symbol
    faults::Vector{SurfaceFault}
    methods::Vector{MethodCheck}
    exempt::Vector{String}
end

"Whether the module's surface keeps rules 5, 6, 8 and 12, and every entry is fully typed at its check signature."
isfullytyped(r::FullyTypedModuleReport) = isempty(r.faults) && all(isfullytyped, r.methods)

# --- the module's functions, types and methods ------------------------------------------------------------------------

function _modules_of(root::Module)
    out = Module[root]
    for n in names(root; all = true, imported = false)
        isdefined(root, n) || continue
        x = try getglobal(root, n) catch; continue end
        if x isa Module && x !== root && parentmodule(x) === root
            append!(out, _modules_of(x))
        end
    end
    return unique(out)
end

# the module that owns a function or a type
function _owner_module(@nospecialize(x))
    x isa Function && return parentmodule(typeof(x))
    if x isa Type
        u = Base.unwrap_unionall(x)
        return u isa DataType ? u.name.module : nothing
    end
    return nothing
end

# the public functions and types of `M`'s package (exported or `public` by one of its modules, owned there)
function _public_items(M::Module)
    out = IdDict{Any,Module}()
    for N in _modules_of(M), n in names(N; all = true)
        isdefined(N, n) || continue
        Base.ispublic(N, n) || continue
        x = try getglobal(N, n) catch; continue end
        (x isa Function || x isa Type) || continue
        x isa Module && continue
        o = _owner_module(x)
        (o !== nothing && _within_module(o, M)) || continue
        out[x] = N
    end
    return out
end

# the function or type a method is of
function _function_of_method(m::Method)
    u = Base.unwrap_unionall(m.sig)
    (u isa DataType && !isempty(u.parameters)) || return nothing
    F = u.parameters[1]
    F isa DataType && isdefined(F, :instance) && return F.instance
    (F isa DataType && F <: Type && length(F.parameters) == 1) && return F.parameters[1]
    return nothing
end

# Julia's default constructors (traits §6.5): the typed one, which the struct's definition declares, and the untyped
# one (`S(a, b)`, which converts), exempt from rule 5 and checked at its callers
function _default_ctor(m::Method)
    u = Base.unwrap_unionall(m.sig)
    (u isa DataType && !isempty(u.parameters)) || return :none
    F = u.parameters[1]
    (F isa DataType && F <: Type && length(F.parameters) == 1) || return :none
    T = Base.unwrap_unionall(F.parameters[1])
    (T isa DataType && !isabstracttype(T) && isstructtype(T) && T.name.module === m.module) || return :none
    n = length(u.parameters) - 1
    n == Base.datatype_fieldcount(T) || return :none       # (nothing where the count is open: a `Tuple`, a `NamedTuple`)
    args = u.parameters[2:end]
    n > 0 && all(a -> a === Any, args) && return :untyped
    ft = Base.unwrap_unionall(T.name.wrapper)
    for i in 1:n
        (args[i] == fieldtype(ft, i) || args[i] isa TypeVar) || return :none
    end
    return :typed
end

# the library's machinery: methods `@trait` and `@implement` define (an operation's forwarders at the kept forms,
# `implements`), the library's and Core's functions; a closure or a keyword body
function _machinery(m::Method, @nospecialize(f))
    startswith(string(m.name), "#") && return true
    u = Base.unwrap_unionall(m.sig)
    F = (u::DataType).parameters[1]
    F === typeof(Core.kwcall) && return true
    F isa DataType && F <: Function && isdefined(F.name, :singletonname) && startswith(string(F.name.singletonname), "#") && return true
    o = _owner_module(f)
    (o !== nothing && (_within_module(o, @__MODULE__) || o === Core)) && return true
    occursin("TraitWorld/src", string(m.file)) && return true
    _is_operation_fn(F) && any(p -> _kept_family(p), (u::DataType).parameters[2:end]) && return true
    return _is_trait_method(m)
end
function _kept_family(@nospecialize(p))
    p = _upper(p)
    p isa UnionAll || return false
    u = Base.unwrap_unionall(p)
    return u isa DataType && u.name in _KEPT_NAMES
end

"""
The methods `M`'s package defines, each classed: `:public` (of a function or type the package owns that one of its
modules exports or declares `public`), `:foreign` (of another package's function, `Base.show(::IO, ::MyType)`),
`:internal`, `:machinery` (the library's), `:default` (Julia's untyped default constructor).
"""
function _package_methods(M::Module)
    public = _public_items(M)
    out = Tuple{Method,Symbol}[]
    seen = Set{Method}()
    Base.visit(Core.methodtable) do m
        m isa Method || return
        _within_module(m.module, M) || return
        m in seen && return
        push!(seen, m)
        f = _function_of_method(m)
        f === nothing && return
        if _machinery(m, f)
            push!(out, (m, :machinery)); return
        end
        o = _owner_module(f)
        kind = o === nothing ? :internal : !_within_module(o, M) ? :foreign :
               haskey(public, f) || (f isa Type && _same_type_in(keys(public), f)) ? :public : :internal
        kind === :public && _default_ctor(m) === :untyped && (kind = :default)
        push!(out, (m, kind))
    end
    sort!(out; by = x -> (string(x[1].file), x[1].line))
    return out
end
_same_type(@nospecialize(a), @nospecialize(b)) = (ua = Base.unwrap_unionall(a); ub = Base.unwrap_unionall(b);
    ua isa DataType && ub isa DataType && ua.name === ub.name)
# whether a type among `ts` is the same type as `f` (a loop: a closure capturing `f` would be compiled for each type)
function _same_type_in(ts, @nospecialize(f))
    for y in ts
        (y isa Type && _same_type(y, f)) && return true
    end
    return false
end

_where(m::Method) = string(m.file, ":", m.line)

# --- rule 6 over a signature as written ---------------------------------------------------------------------------------

# The parts of a signature that are not rule 6: an argument's type, a `where` variable bounded by an abstract type that
# is no trait
function _signature_not_rule6(@nospecialize(sig))
    bad = String[]
    while sig isa UnionAll
        v = sig.var
        ub = v.ub
        ub === Any || _istrait_type(ub) || is_declared_type(ub) ||
            push!(bad, string("the variable ", v.name, " <: ", ub, " is bounded by a type that is no trait"))
        sig = sig.body
    end
    ps = (sig::DataType).parameters
    for i in 2:length(ps)
        is_declared_type(ps[i]; top = true) || push!(bad, string("argument ", i - 1, "::", ps[i]))
    end
    return bad
end

_written_result(m::Method) = _stated(m) !== nothing

# --- rule 5: each public method in a declared signature; the fix-it ------------------------------------------------------

# how a public method is declared: by `@declare` (an entry contains it), by a trait's contract (an operation), by its
# struct's definition (the typed default constructor), implicitly (a written result over a rule 6 signature); or nothing
function _declared_by(m::Method, @nospecialize(f))
    for e in _entries(f)
        m.sig <: (e::Core.SimpleVector)[1] && return :declare
    end
    F = (Base.unwrap_unionall(m.sig)::DataType).parameters[1]
    _is_operation_fn(F) && return :contract
    _default_ctor(m) === :typed && return :struct
    _written_result(m) && isempty(_signature_not_rule6(m.sig)) && return :implicit
    return nothing
end

# A result that is what a function given to the method returns, `f::Callable{A, R}`'s `R` under no bound: no call binds `R` (traits §9), so no
# result can be written that names it. The argument states it: such a method needs none
const _BY_ITS_ARGUMENT = "the result is what a function given as an argument returns, a variable no call binds (traits §9)"

"""
    DeclarationProposal

The fix-it's proposal for a method with no declared signature (rule 5): the declaration in the implicit form
`(f(…)::R) where {…}` to write on the method (`text`), or why it proposes none (`refused`); a note where the result is
narrower than the author may want to promise. Never applied: a declaration is a promise, fixed once made.
"""
struct DeclarationProposal
    method::Method
    text::String
    refused::String
    note::String
end

"""
    propose_declaration(m::Method; found = nothing) -> DeclarationProposal

The fix-it for rule 5: the result inferred at `m`'s check signature (or `found`, a check signature and the result there), its
stand-ins mapped back to the method's variables and its boxes to their traits, written as the implicit declaration
`f(…)::R` on the method. It proposes no result that is `Any`, an abstract type that is no trait, a union wider than
four concrete parts or with an abstract one, or `Union{}` (the method only throws at its check signature: a symptom,
not a declaration). It never applies the proposal.
"""
function propose_declaration(m::Method; found = nothing)
    cs = found === nothing ? check_signature(m) : found[1]::CheckSignature
    cs.sig === nothing && return DeclarationProposal(m, "", string("no check signature (", join(cs.unhandled, "; "), ")"), "")
    rt = if found !== nothing
        found[2]
    else
        ct = try Base.code_typed_by_type(cs.sig; optimize = false, interp = _walk_interp(Base.get_world_counter())) catch; Any[] end
        length(ct) == 1 ? ct[1].second : Any
    end
    rt = _of_items(CC.widenconst(rt))
    rt === Union{} && return DeclarationProposal(m, "", "the result at the check signature is `Union{}`: the method only throws there (an assertion, a trait with no member), a symptom, not a declaration", "")
    rt === Any && return DeclarationProposal(m, "", "the result at the check signature is `Any`", "")
    if rt isa Union
        ts = Base.uniontypes(rt)
        (length(ts) > 4 || !all(t -> is_declared_type(t), ts)) &&
            return DeclarationProposal(m, "", string("the result at the check signature is a wide union, ", _tstr(rt)), "")
    end
    # (a concrete type can be written whatever its parameters are, `Table{Any}`)
    isconcretetype(rt) || is_declared_type(rt) || return DeclarationProposal(m, "", string("the result at the check signature, ", _tstr(rt),
        ", is an abstract type that is no trait: bound the variable by a trait, or narrow the method"), "")
    text, note = _declaration_text(m, cs, rt)
    isempty(text) && return DeclarationProposal(m, "", _BY_ITS_ARGUMENT, "")
    return DeclarationProposal(m, text, "", note)
end

# the array of a comprehension as a result says it: of its items' type, to which a declared result converts it
function _of_items(@nospecialize(T))
    if T isa Union
        us = filter!(t -> !(t isa DataType && t.name === Array.body.body.name && t.parameters[1] === Union{}), Base.uniontypes(T))
        return length(us) == 1 ? _of_items(us[1]) : T
    end
    b = Base.unwrap_unionall(T)
    return T isa UnionAll && b isa DataType && b.name === Array.body.body.name && b.parameters[1] === T.var && T.var.ub !== Any ?
           Array{_of_items(T.var.ub), b.parameters[2]} : T
end

# the method's signature as written, with the result: `f(a::A, b)::R where {T}`; an implicit variable the result names
# (an untyped argument, a trait's parameter left open) gets a name, `A1`
function _declaration_text(m::Method, cs::CheckSignature, @nospecialize(rt))
    sig = m.sig
    wvars = TypeVar[]
    while sig isa UnionAll
        push!(wvars, sig.var)
        sig = sig.body
    end
    back = IdDict{Any,Any}()                      # a stand-in => the variable it stands for
    implicit = TypeVar[]
    for v in cs.vars
        v.kind in (:open, :under, :member) || continue
        i = findfirst(w -> string(w.name) == v.name, wvars)
        back[v.standin] = i === nothing ? v : wvars[i]
    end
    named = IdDict{Any,TypeVar}()
    unwritten = TypeVar[]                         # (a variable that a keyword's type alone names is in no signature)
    function unstand(@nospecialize(T), depth = 0)
        depth > 10 && return T
        if T isa DataType
            if haskey(back, T)
                x = back[T]
                x isa TypeVar && return x
                occursin(r"\barg \d", x.name) || (push!(unwritten, TypeVar(Symbol(x.name), x.bound isa Type ? x.bound : Any)); return unwritten[end])
                return get!(named, x) do
                    tv = TypeVar(Symbol("A", length(named) + 1), x.kind in (:under, :member) ? x.bound : Any)
                    push!(implicit, tv); tv
                end
            end
            T <: Core.Dynamic && !isempty(T.parameters) && return unstand(T.parameters[1], depth + 1)
            isempty(T.parameters) && return T
            ps = Any[p isa Type ? unstand(p, depth + 1) : p for p in T.parameters]
            return try T.name.wrapper{ps...} catch; T end
        elseif T isa Union
            return Union{unstand(T.a, depth + 1), unstand(T.b, depth + 1)}
        end
        return T
    end
    R = unstand(rt)
    foreach(v -> R = UnionAll(v, R), unwritten)
    # a variable that a call leaves unbound (one only a `Callable`'s inputs name, traits §9) is no value a result can name: its bound is
    for (v, _) in _callable_unbound(m)
        Base.has_typevar(R, v) && (R = UnionAll(v, R))
    end
    R === Any && return "", ""
    names = Base.method_argnames(m)
    ps = (sig::DataType).parameters
    io = IOContext(IOBuffer(), :module => m.module)
    ts(T) = _written(T, io)
    args = String[]
    for i in 2:length(ps)
        p = ps[i]
        nm = i <= length(names) ? string(names[i]) : ""
        va = p isa Core.TypeofVararg
        va && (p = isdefined(p, :T) ? p.T : Any)
        # an untyped argument whose implicit variable the result names
        k = findfirst(v -> v.name == "arg $(i - 1)" || v.name == "arg $(i - 1) (vararg)", cs.vars)
        if p === Any && k !== nothing && haskey(named, cs.vars[k])
            p = named[cs.vars[k]]
        elseif p isa UnionAll       # (a family written bare, `x::Holder`, whose parameter the result names)
            vs = _vars_of(p); p = Base.unwrap_unionall(p)
            for v in reverse(vs)
                k = findfirst(x -> x.name == string(v.name, " of arg ", i - 1), cs.vars)
                w = k === nothing ? nothing : get(named, cs.vars[k], nothing)
                p = w === nothing ? UnionAll(v, p) : UnionAll(v, p){w}
            end
        end
        t = p === Any ? "" : string("::", ts(p))
        push!(args, string(nm == "#unused#" ? "" : nm, t, va ? "..." : ""))
    end
    f = _function_of_method(m)
    fname = f isa Function ? string(nameof(f)) : ts(f)
    allvars = vcat(wvars, implicit)
    text = string(fname, "(", join(args, ", "), ")::", ts(R))
    # (in brackets: without them a definition in the short form, `f(x)::R where {T} = …`, has the result `R where {T}`)
    isempty(allvars) || (text = string("(", text, ") where {", join([_written_var(v, ts) for v in allvars], ", "), "}"))
    note = ""
    if isempty(standins_in(rt)) && !(rt <: Core.Dynamic) && any(v -> v.kind in (:open, :under, :member), cs.vars)
        note = string("the result, ", ts(R), ", names none of the method's variables: a concrete type promised for every one")
    end
    !isempty(Base.kwarg_decl(m)) &&
        (note = string(note, isempty(note) ? "" : "; ", "beside the method's keywords, left out here"))
    return text, note
end

# a variable of a signature as a `where` writes it, with both its bounds
_written_var(v::TypeVar, ts) = v.lb === Union{} ? (v.ub === Any ? string(v.name) : string(v.name, " <: ", ts(v.ub))) :
                               v.ub === Any ? string(v.name, " >: ", ts(v.lb)) : string(ts(v.lb), " <: ", v.name, " <: ", ts(v.ub))
# a type as written in a signature: a variable by its name, `Vector{T}` for `Array{T, 1}`
function _written(@nospecialize(T), io)
    T isa TypeVar && return string(T.name)
    if T isa DataType && !isempty(T.parameters) && Base.has_free_typevars(T)
        ps = T.parameters
        T.name === Array.body.body.name && ps[2] === 1 && return string("Vector{", _written(ps[1], io), "}")
        T.name === Array.body.body.name && ps[2] === 2 && return string("Matrix{", _written(ps[1], io), "}")
        head = sprint(show, T.name.wrapper; context = io)
        return string(head, "{", join([p isa Type || p isa TypeVar ? _written(p, io) : repr(p) for p in ps], ", "), "}")
    end
    T isa Union && Base.has_free_typevars(T) && return string("Union{", join([_written(t, io) for t in Base.uniontypes(T)], ", "), "}")
    return sprint(show, T; context = io)
end

# --- rule 8: the fields of exported types --------------------------------------------------------------------------------

function _field_faults!(out::Vector{SurfaceFault}, M::Module, public)
    queue = Any[]
    for (x, _) in public
        x isa Type && push!(queue, x)
    end
    seen = Set{Any}()
    while !isempty(queue)
        T = popfirst!(queue)
        u = Base.unwrap_unionall(T)
        u isa DataType || continue
        u.name in seen && continue
        push!(seen, u.name)
        o = u.name.module
        _within_module(o, M) || continue
        if isabstracttype(u)
            _istrait_type(T) && continue
            push!(out, SurfaceFault(8, string(T), "an abstract type that is no trait crosses the boundary: no declared type can name it (rule 6)",
                                    "", Symbol(""), 0))
            continue
        end
        isstructtype(u) || continue
        W = Base.unwrap_unionall(u.name.wrapper)::DataType
        for v in W.parameters
            v isa TypeVar || continue
            ub = v.ub
            ub === Any || _istrait_type(ub) || is_declared_type(ub) ||
                push!(out, SurfaceFault(8, string(T, "'s parameter ", v.name), string("bounded by ", ub, ", an abstract type that is no trait"),
                                        "", Symbol(""), 0))
        end
        fns = fieldnames(W)
        for i in 1:fieldcount(W)
            F = fieldtype(W, i)
            if !is_declared_type(F)
                push!(out, SurfaceFault(8, string("field `", fns[i], "::", F, "` of ", T),
                    "its type is not built from concrete types, traits and the type's parameters, each bound at every depth (rule 6)",
                    "", Symbol(""), 0))
            end
            _enqueue_types!(queue, F, 0)
        end
    end
    return out
end
function _enqueue_types!(queue, @nospecialize(F), depth::Int)
    depth > 6 && return
    if F isa DataType
        push!(queue, F)
        for p in F.parameters; p isa Type && _enqueue_types!(queue, p, depth + 1); end
    elseif F isa Union
        _enqueue_types!(queue, F.a, depth + 1); _enqueue_types!(queue, F.b, depth + 1)
    elseif F isa UnionAll
        _enqueue_types!(queue, Base.unwrap_unionall(F), depth + 1)
    end
end

# --- the report ----------------------------------------------------------------------------------------------------------

# The faults of a module's surface (rules 5, 6, 8 and 12), and the methods exempt from rule 5. `found(m)`: what the check of the
# entries found at `m`, its check signature and the result there, for the proposal (`nothing`: it was not checked).
# (`constructs`: whether the check found that a constructor's method returns what its name states, a `T` of `T(…)`: it needs no
# written result. Asked by the bounds engine, finding 584)
function _surface_faults(found, M::Module; own::Bool = false, constructs = Returns(false))
    faults = SurfaceFault[]
    exempt = String[]
    public = _public_items(M)
    for (m, kind) in _package_methods(M)
        own && m.module !== M && continue
        f = _function_of_method(m)
        if kind === :default
            push!(exempt, string(_callform(m.sig), " at ", _where(m)))
            continue
        end
        kind === :public || continue
        by = _declared_by(m, f)
        # a written result over a signature that is not rule 6's declares nothing (refused at the definition in enforce
        # mode): a rule 6 fault, not a missing declaration
        by === nothing && _written_result(m) && !isempty(_signature_not_rule6(m.sig)) && (by = :implicit)
        by === nothing && f isa Type && constructs(m)::Bool && (by = :implicit)
        if by === nothing
            why = String[]
            _written_result(m) || push!(why, "its result is not written")
            bad = _signature_not_rule6(m.sig)
            append!(why, bad)
            p = isempty(bad) ? propose_declaration(m; found = found(m)) : DeclarationProposal(m, "", "its signature is no declaration's (rule 6)", "")
            p.refused == _BY_ITS_ARGUMENT && (push!(exempt, string(_callform(m.sig), " at ", _where(m))); continue)
            fix = isempty(p.text) ? string("no proposal: ", p.refused) :
                  string("write `", p.text, "` (proposed, not applied", isempty(p.note) ? "" : string("; ", p.note), ")")
            push!(faults, SurfaceFault(5, _callform(m.sig), string("no declared signature contains it: ", join(why, "; ")), fix, m.file, Int(m.line)))
        elseif by === :implicit || _written_result(m)
            bad = _signature_not_rule6(m.sig)
            isempty(bad) || push!(faults, SurfaceFault(6, _callform(m.sig), join(bad, "; "), "", m.file, Int(m.line)))
        end
    end
    # rule 6: the declarations the package's modules made
    for (x, _) in public
        x isa Function || continue
        for e in _entries(x)
            e = e::Core.SimpleVector
            mod = e[4]::Module
            _within_module(mod, M) || continue
            bad = _signature_not_rule6(e[1])
            rt = e[2]
            (rt isa TypeVar || is_declared_type(rt)) || push!(bad, string("the result ", rt))
            # an implicit declaration is its method's: reported there
            any(f -> f.rule == 6 && f.file === e[5] && f.line == e[6], faults) && continue
            isempty(bad) || push!(faults, SurfaceFault(6, string("@declare ", _callform(e[1])), join(bad, "; "), "", e[5]::Symbol, e[6]::Int))
        end
    end
    # rule 8
    _field_faults!(faults, M, public)
    # rule 12
    if _module_mode(M) != 0 && !_no_pirates(M)
        push!(faults, SurfaceFault(12, string(M), "a module in a fully typed mode runs under `no_pirates`; this one declares `no_pirates = false`",
                                   "remove `no_pirates = false` from `@trait_module`", Symbol(""), 0))
    end
    return faults, exempt
end

"""
    check_fully_typed(M::Module; methods = true) -> FullyTypedModuleReport

The rules of a fully typed module, as a report: it refuses nothing. For any module, a plain one too.
- **Rule 5:** each method of a function or type the package owns and exports or declares `public` lies in a declared
  signature: by `@declare`, a trait's contract, its struct's definition (the typed default constructor), or the
  implicit form (a written result over a rule 6 signature). Julia's untyped default constructor is exempt, and checked
  at its callers. The fix-it proposes a declaration for each that has none (`propose_declaration`).
- **Rule 6:** each declared signature of the package's functions, and each public method with a written result, is
  built from concrete types, traits, types with a contract and `where` variables (`is_declared_type`).
- **Rule 7** (`methods = true`): each entry (the public methods, the methods of other packages' functions) checked at
  its check signature (`check_method`).
- **Rule 8:** the fields of the exported types, and of the package's types their fields hold, follow rule 6.
- **Rule 12:** a module in a fully typed mode runs under `no_pirates`.
"""
function check_fully_typed(M::Module; methods::Bool = true, own::Bool = false, strict_base::Bool = false,
                           residuals::Union{Nothing,Vector{Any}} = nothing, rule10::Union{Nothing,Vector{Method}} = nothing,
                           reach::Union{Nothing,IdDict{Any,Vector{Method}}} = nothing)
    faults = SurfaceFault[]
    haskey(_SURFACE, M) && (_SURFACE_CALLS[M] = Any[])   # the calls of this check (proposal 3)
    mode = (:off, :warn, :enforce)[_module_mode(M) + 1]
    # the entries, all in one closed check of a package (traits §14.3): the module's own and, unless `own`, its
    # submodules'; each reading's result kept for rule 10 (traits §6.8)
    entries = methods ? package_entries(M; own) : Method[]
    rows = Any[]
    checks = isempty(entries) ? MethodCheck[] : _check_methods(entries; root = _package_root(M), strict_base, residuals,
                                                               results = rows, tags = Any[m for m in entries], reach)
    # rule 10 at the module's end (traits §6.8): the methods of declared functions defined in it, each judged against the
    # declarations by the same walk; an entry's readings serve where it was checked at the meeting's check signature
    if rule10 !== nothing && !isempty(rule10)
        reqs = _result_requests(rule10)
        prior = (IdDict{Method,Any}(m => m for m in entries), rows)
        for v in _judge_results(reqs; prior, reach = _RULE10_REACH)
            v.kind === :within && continue
            m = v.method
            msg = _verdict_message(v)
            # once per definition: an erasing method's kept forms are one method as written
            any(f -> f.rule == 10 && f.file === m.file && f.line == m.line && f.why == msg, faults) && continue
            push!(faults, SurfaceFault(10, _callform(m.sig), msg, "", m.file, Int(m.line)))
        end
    end
    bycheck = IdDict{Method,MethodCheck}(c.method => c for c in checks)
    fs, exempt = _surface_faults(M; own) do m
        c = get(bycheck, m, nothing)
        c === nothing || c.sig === nothing ? nothing : (check_signature(m), c.result)
    end
    append!(faults, fs)
    _WALK_INTERP[] = nothing      # the walk's code at the stand-ins goes with the check
    methods && _drop_standin_code!()   # and any code at a stand-in a reading left in Julia's caches (traits §14.1; T-194)
    return FullyTypedModuleReport(M, mode, faults, checks, exempt)
end

function _show_surface_fault(io::IO, f::SurfaceFault)
    print(io, "\n  rule ", f.rule, ": ", f.what, f.line > 0 ? string(" (", basename(string(f.file)), ":", f.line, ")") : "", ": ", f.why)
    isempty(f.fix) || print(io, "\n      ", f.fix)
end
function Base.show(io::IO, ::MIME"text/plain", r::FullyTypedModuleReport)
    nm = count(c -> !isfullytyped(c), r.methods)
    print(io, "check_fully_typed(", r.mod, "), mode ", r.mode, ": ", length(r.faults), " surface fault",
          length(r.faults) == 1 ? "" : "s", "; ", length(r.methods), " entr", length(r.methods) == 1 ? "y" : "ies",
          " checked at their check signatures, ", nm, " not fully typed there")
    foreach(f -> _show_surface_fault(io, f), r.faults)
    for c in r.methods
        isfullytyped(c) && isempty(c.rests_on) && continue
        print(io, "\n  rule 7: ", _callform(c.method.sig), c.sig === nothing ? string(": no check signature (", c.unhandled, ")") : "")
        for v in c.vars
            v.kind in (:concrete, :count) && continue
            print(io, "\n      ", v.name, " (", v.kind, "): ", get(c.verdicts, v.k, :none))
        end
        for f in c.faults
            print(io, "\n      ", f.kind, isempty(f.branch) ? "" : string(" [", f.branch, "]"), ": ", first(f.what, 300))
        end
        for x in c.narrowed; print(io, "\n      narrowed: ", x); end
        for x in c.rests_on; print(io, "\n      rests on: ", first(x, 200)); end
        for x in c.notes; print(io, "\n      note: ", x); end
    end
    isempty(r.exempt) || print(io, "\n  exempt from rule 5, checked at their callers: ", join(r.exempt, "; "))
end
