# The fully typed surface of Base and the standard libraries (traits §10.5; the design note, rule 26), and the option
# `surface` of a trait module (traits §13): a name the module uses that is bound in Base, Core or a standard library and is
# not in the surface is a fault at the module's end, at its line.

# Base's functions that have declared signatures (traits §10.4; rule 22): read from each function's TypeName, where
# `base/declared.jl` puts its entries, when the library is compiled. A declaration Base breaks stays out until Base is
# fixed or the declaration widened (traits §10.5); gate `n86_base_declared` holds Base's methods within each one.
const _SURFACE_HELD_OUT = Symbol[]
function _surface_declared_names()
    out = Symbol[]
    for n in names(Base)            # exported and public
        n in _SURFACE_HELD_OUT && continue
        isdefined(Base, n) || continue
        f = getglobal(Base, n)
        # a function, or a type called as a constructor (`IteratorSize`, traits §10.6), with declared signatures
        (f isa Function || f isa Type) || continue
        _has_declared(_callee_type(f)) && push!(out, n)
    end
    return sort!(out)
end
"""
    TraitBase

The surface of Base and the standard libraries for fully typed code (traits §10.5). It exports Base's functions that have
declared signatures (traits §10.4), Base's traits (`Equatable`, `BoolLike`, the numeric hierarchy `Additive`, `Arithmetic`,
`IntegerLike`, `Floatable`, `FloatLike`, `Comparable`, `Bounded`, `HasTLength`, `HasLength`),
BaseTraits' traits (traits §10.1), and the operations of those traits. It defines no function of its own: each name is the
same object as in Base, so a package's method of `show`, `iterate` or `==` is Base's. A standard library joins by a
submodule on the same terms: `TraitBase.LinearAlgebra`.

A trait module may see only the surface: `@trait_module surface = TraitBase`, which binds the surface's names in it.
"""
module TraitBase

using ..BaseTraits

const DECLARED = parentmodule(@__MODULE__)._surface_declared_names()

# Base's traits, and BaseTraits' (traits §10.1), but those of LinearAlgebra (its submodule)
const TRAITS = [:Equatable, :BoolLike, :IntegerLike, :Additive, :Arithmetic, :Floatable, :FloatLike, :Elementary, :Comparable, :Bounded, :HasTLength, :HasLength, :lengthtype, :Iterable, :Reiterable,
                :iterstate, :Indexable, :MutableIndexable, :Resizable, :Keyed, :HasProperty, :BoundedText, :textbound,
                :asvector, :retain!, :ConvertsTo]
# the operations of the exported traits: each has a declared signature at its trait (the trait's contract), so it comes with
# the trait. The name enters with the trait; a call at a type that is no member is the package check's to judge.
const OPERATIONS = [:iterate, :length, :getindex, :firstindex, :setindex!, :push!, :resize!, :haskey, :get, :keytype,
                    :valtype, :eltype, :+, :-, :*, :isless, :<=, :one, :zero, :oftype, :/, :isnan, :eps, :typemin,
                    :typemax, :<, :abs, :sqrt, :max, :min, :clamp, :abs2, :^,
                    :iszero, :isfinite, :isinf, :inv, :sign, :float, :hypot, :exp, :expm1, :log, :log1p, :log10, :sin, :cos, :tanh]

for n in DECLARED
    Core.eval(TraitBase, Expr(:import, Expr(:(:), Expr(:., :Base), Expr(:., n))))
end
for n in OPERATIONS
    n in DECLARED || Core.eval(TraitBase, Expr(:import, Expr(:(:), Expr(:., :Base), Expr(:., n))))
end
import Base: Equatable, BoolLike
for n in unique!(vcat(DECLARED, TRAITS, OPERATIONS))
    Core.eval(TraitBase, Expr(:export, n))
end
# the results of Base's trait functions (traits §10.6), which a case analysis on one names: `IndexLinear` and
# `IndexCartesian` by name; the iterator traits in a submodule, since Base's `HasLength` (a value of `IteratorSize`) is
# not BaseTraits' `HasLength` (the alias of `HasTLength`)
import Base: IndexLinear, IndexCartesian
export IndexLinear, IndexCartesian, IteratorTraits

"""
    TraitBase.IteratorTraits

The values of Base's trait functions `IteratorSize` and `IteratorEltype` (traits §10.6): `HasLength` (Base's, a value of
`IteratorSize`), `HasShape`, `IsInfinite`, `SizeUnknown`, `HasEltype`, `EltypeUnknown`.
"""
module IteratorTraits
import Base: HasLength, HasShape, IsInfinite, SizeUnknown, HasEltype, EltypeUnknown
export HasLength, HasShape, IsInfinite, SizeUnknown, HasEltype, EltypeUnknown
end

"""
    TraitBase.LinearAlgebra

LinearAlgebra's part of the surface: `Solvable`, `LinearOp` and their operations (`ldiv!`, `apply!`, `size`).
"""
module LinearAlgebra
using ...BaseTraits: Solvable, LinearOp, apply!
import LinearAlgebra: ldiv!
import Base: size
export Solvable, LinearOp, apply!, ldiv!, size
end

end # module TraitBase

# --- the option `surface` (traits §13) --------------------------------------------------------------------------------

# the surface each module declared with `@trait_module surface = M`, read at its end (a module's options are read while it
# is defined; a module loaded from an image was checked when its image was written)
const _SURFACE = IdDict{Module,Module}()
function _set_surface!(m::Module, S)
    S isa Module || throw(ArgumentError("@trait_module surface = $S: the surface is a module (`TraitBase`)"))
    _SURFACE[m] = S
    return nothing
end
_surface_of(m::Module) = (s = get(_SURFACE, m, nothing); s !== nothing ? s : (parentmodule(m) === m ? nothing : _surface_of(parentmodule(m))))

"""
    SurfaceUse

A name a module restricted to a surface uses that is bound in Base, Core or a standard library and is not in the surface
(traits §13): `name` as written (`Base.similar`), `kind` (`:name`, a name used; `:qualified`, `Base.f`; `:syntax`, a call
the lowering of a syntax makes; `:constructor`, a type of Base's called; `:method`, a method the module adds to the
function), `form` the syntax where `kind` is `:syntax`, and where it is.
"""
struct SurfaceUse
    name::String
    kind::Symbol
    form::String
    method::Method
    file::Symbol
    line::Int
end
function Base.show(io::IO, u::SurfaceUse)
    what = u.kind === :syntax ? string("`", u.name, "`, which ", u.form, " calls,") :
           u.kind === :constructor ? string("the constructor `", u.name, "`") :
           u.kind === :method ? string("`", u.name, "`, which the module adds a method to,") : string("`", u.name, "`")
    print(io, what, " is not in the fully typed surface (", basename(string(u.file)), ":", u.line, ")")
end

"""
    SurfaceError

Raised at the end of a module in `@enforce_fully_typed @trait_module surface = M` that uses names of Base, Core or a
standard library outside the surface (traits §13): every such use in one report.
"""
struct SurfaceError <: Exception
    mod::Module
    surface::Module
    uses::Vector{SurfaceUse}
end
function Base.showerror(io::IO, e::SurfaceError)
    print(io, "SurfaceError: the module ", e.mod, " sees only the fully typed surface `", e.surface, "` (traits §13), and uses ",
          length(e.uses), " name", length(e.uses) == 1 ? "" : "s", " outside it:")
    for u in e.uses; print(io, "\n  ", u); end
end

# Julia's own: Base, Core (with the compiler) and the standard libraries
function _julias_own(m::Module)
    r = Base.moduleroot(m)
    (r === Base || r === Core || nameof(r) === :Compiler) && return true
    p = pathof(r)
    return p !== nothing && startswith(normpath(p), normpath(Sys.STDLIB))
end
# the objects a surface holds: what it and its submodules export
function _surface_objects(S::Module)
    objs = IdSet{Any}()
    for n in names(S)
        isdefined(S, n) || continue
        v = getglobal(S, n)
        if v isa Module && v !== S && parentmodule(v) === S
            union!(objs, _surface_objects(v))
        else
            push!(objs, v)
        end
    end
    return objs
end
# the language itself, which every type has: builtins, intrinsics, the keyword call, the kept forms and the library's box API
_is_language(@nospecialize(v)) = v isa Core.Builtin || v isa Core.IntrinsicFunction || v === Core.kwcall ||
    v === Core.Dynamic || v === Core.Compiled || v === Core.Typeof || v === Core._declared_result ||
    v === Core._declared_wider || v === Core.implements || v === Core._typeof_captured_variable || v === TypeVar ||
    v === UnionAll || v === Base.kwerr
# the methods the lowering or the library's macros make, not the module's code: a keyword call's sorter (its body is the
# lowering's: `diff_names`, `kwerr`), a trait's equation (`Base._equation_value`)
function _is_machinery(m::Method)
    F = Base.unwrap_unionall(m.sig)
    (F isa DataType && !isempty(F.parameters)) || return false
    ft = F.parameters[1]
    ft === typeof(Core.kwcall) && return true
    isdefined(Base, :_equation_value) && ft === typeof(Base._equation_value) && return true
    return false
end

# the syntax whose lowering calls a function of Base (traits §13): Base's function by name, as the lowering names it
const _SYNTAX_FORMS = Dict{Symbol,String}(
    :iterate => "iteration (`for`, a splat)", :indexed_iterate => "destructuring (`a, b = t`)",
    :getindex => "indexing (`a[i]`)", :setindex! => "indexed assignment (`a[i] = x`)",
    :lastindex => "`end` in indexing", :firstindex => "`begin` in indexing",
    :getproperty => "field access (`x.f`)", :setproperty! => "field assignment (`x.f = v`)",
    :string => "string interpolation (`\"\$x\"`)", :convert => "a typed place (a declared result, a typed local or field)",
    :vect => "an array literal (`[a, b]`)", :vcat => "concatenation (`[a; b]`)", :hcat => "concatenation (`[a b]`)",
    :hvcat => "concatenation (`[a b; c d]`)", :typed_vcat => "a typed concatenation", :typed_hcat => "a typed concatenation",
    :broadcasted => "dot syntax (broadcast)", :materialize => "dot syntax (broadcast)", :materialize! => "dot syntax (broadcast)",
    :Generator => "a generator or comprehension", :collect => "a comprehension", :Filter => "a comprehension with `if`",
    :flatten => "a nested comprehension", :Colon => "a range (`a:b`)", :(:) => "a range (`a:b`)", :adjoint => "`x'`",
    :merge => "keyword arguments", :pairs => "keyword arguments", :NamedTuple => "a named tuple", :(=>) => "a pair (`a => b`)",
    :afoldl => "an operator chain (`a + b + c`)", :literal_pow => "a power with a literal (`x^2`)", :ifelse => "`ifelse`",
    :cmd_gen => "a command literal", :print_to_string => "string interpolation", :Pair => "a pair (`a => b`)",
    :lastindex => "`end` in indexing", :dotview => "a dotted view", :setindex_widen_up_to => "a comprehension",
    :push! => "a comprehension", :AssertionError => "`@assert`", :inferencebarrier => "a macro's expansion")

# the methods a module defines, its submodules' included, from its own source (not the library's macros' machinery)
function _module_methods(M::Module)
    out = Method[]
    seen = IdSet{Any}()
    mods = Module[M]
    i = 1
    while i <= length(mods)
        m = mods[i]; i += 1
        for n in names(m; all = true)
            isdefined(m, n) || continue
            v = try getglobal(m, n) catch; continue end
            if v isa Module && v !== m && parentmodule(v) === m
                push!(mods, v); continue
            end
            (v isa Function || v isa Type) || continue
            v in seen && continue
            push!(seen, v)
        end
    end
    lib = normpath(dirname(@__FILE__))
    Base.visit(Core.methodtable) do x
        x isa Method || return
        any(mm -> mm === x.module, mods) || return
        startswith(normpath(string(x.file)), lib) && return
        push!(out, x)
    end
    return out
end

function _stmt_line(src::Core.CodeInfo, i::Int, m::Method)
    nodes = try Base.IRShow.buildLineInfoNode(src.debuginfo, nothing, i) catch; Any[] end
    isempty(nodes) && return (m.file, Int(m.line))
    n = nodes[end]
    return (Symbol(n.file), Int(n.line))
end

"""
    surface_uses(M::Module, S::Module = TraitBase) -> Vector{SurfaceUse}

The names `M`'s methods use that are bound in Base, Core or a standard library and are not in the surface `S` (traits §13):
names as written, qualified names, the calls the lowering of a syntax makes, constructors of Julia's types, and the
functions of Julia's to which the module adds methods. One use per name and line.
"""
function surface_uses(M::Module, S::Module = TraitBase)
    objs = _surface_objects(S)
    out = SurfaceUse[]
    seen = Set{Tuple{String,Symbol,Int}}()
    add!(m, name, kind, form, file, line) = ((name, file, line) in seen || (push!(seen, (name, file, line));
                                             push!(out, SurfaceUse(name, kind, form, m, file, line))); nothing)
    owned(gr::GlobalRef) = (b = try Base.binding_module(gr.mod, gr.name) catch; gr.mod end; _julias_own(b) ? b : nothing)
    for m in _module_methods(M)
        _is_machinery(m) && continue
        # a method of Julia's function, outside the surface
        F = Base.unwrap_unionall(m.sig)
        if F isa DataType && !isempty(F.parameters)
            ft = F.parameters[1]
            # (a function's method, or a constructor's, `Base.IteratorSize(::Type{W})`: the callable `_callee_object` names)
            fo = _callee_object(ft)
            if (fo isa Function || fo isa Type) && _julias_own(_callee_module(fo)) && !(fo in objs) && !_is_language(fo)
                add!(m, string(_callee_module(fo), ".", (u = Base.unwrap_unionall(fo); u isa Union ? u : nameof(fo))), :method, "", m.file, Int(m.line))
            end
        end
        src = try Base.uncompressed_ast(m) catch; nothing end
        src isa Core.CodeInfo || continue
        code = src.code
        taken = _assumed_callees(code)
        for (i, st) in enumerate(code)
            Core.SSAValue(i) in taken && continue
            ex = Meta.isexpr(st, :(=)) ? st.args[2] : st
            if Meta.isexpr(ex, :call) && !isempty(ex.args)
                f = ex.args[1]
                # a qualified name: `getproperty(<Julia's module>, :name)`, and `getglobal` or `getfield` of one with a
                # constant name (the review of FT-S3, choice 5)
                if f isa GlobalRef && f.name in (:getproperty, :getglobal, :getfield) && length(ex.args) == 3 && ex.args[3] isa QuoteNode
                    a = ex.args[2]
                    a isa Core.SSAValue && (a = code[a.id])
                    if a isa GlobalRef && isdefined(a.mod, a.name)
                        mod = getglobal(a.mod, a.name)
                        if mod isa Module && _julias_own(mod)
                            n = (ex.args[3]::QuoteNode).value
                            v = isdefined(mod, n) ? getglobal(mod, n) : nothing
                            if !(v isa Module) && !(v isa Type && !_called_at(code, i)) && !(v in objs) && !_is_language(v) &&
                               (v isa Function || v isa Type)
                                file, line = _stmt_line(src, i, m)
                                add!(m, string(mod, ".", n), :qualified, "", file, line)
                            end
                            continue
                        end
                    end
                end
            end
            # every global the statement names
            _foreach_globalref(ex) do gr, callee
                (i, gr) in taken && return
                b = owned(gr)
                b === nothing && return
                isdefined(gr.mod, gr.name) || return
                v = getglobal(gr.mod, gr.name)
                (v isa Module || _is_language(v) || v in objs) && return
                file, line = _stmt_line(src, i, m)
                if v isa Type || v isa UnionAll
                    callee || return                      # a type used as a type is no call
                    add!(m, string(gr.name), :constructor, "", file, line)
                elseif v isa Function
                    # (field access and assignment are syntax in the surface, traits §10.5: the lowering's
                    # `getproperty` and `setproperty!`, named in Julia's own module; a type's own `getproperty` is a use
                    # of that method, which the package check's calls report, `surface_calls`. Written by name, either
                    # is a use like any other)
                    _julias_own(gr.mod) && (gr.name === :getproperty || gr.name === :setproperty!) && return
                    if _julias_own(gr.mod)
                        add!(m, string(gr.mod, ".", gr.name), :syntax, get(_SYNTAX_FORMS, gr.name, "a syntax or a macro's expansion"), file, line)
                    else
                        add!(m, string(gr.name), :name, "", file, line)
                    end
                end
            end
        end
    end
    sort!(out; by = u -> (string(u.file), u.line, u.name))
    return out
end
# The function an `@assume` names is taken from outside the surface on purpose, and listed as such (`assumptions(M)`): the
# statement that reads it, or its name in the call's own statement `(i, name)`
function _assumed_callees(code::Vector{Any})
    out = Set{Any}()
    is(x, f) = (x isa Core.SSAValue && (x = code[x.id]); x isa GlobalRef && isdefined(x.mod, x.name) && getglobal(x.mod, x.name) === f)
    for (i, st) in enumerate(code)
        ex = Meta.isexpr(st, :(=)) ? st.args[2] : st
        (Meta.isexpr(ex, :call) && length(ex.args) >= 4 && is(ex.args[1], assumed)) || continue
        c = is(ex.args[4], Core.kwcall) && length(ex.args) >= 6 ? ex.args[6] : ex.args[4]
        push!(out, c isa GlobalRef ? (i, c) : c)
    end
    return out
end
# a statement's value at `i` called by a later statement (a constructor from a qualified type)
_called_at(code, i) = any(st -> (ex = Meta.isexpr(st, :(=)) ? st.args[2] : st; Meta.isexpr(ex, :call) && !isempty(ex.args) &&
                                  ex.args[1] == Core.SSAValue(i)), code)
function _foreach_globalref(f, @nospecialize(ex), callee::Bool = false)
    if ex isa GlobalRef
        f(ex, callee)
    elseif ex isa Expr
        if ex.head === :call || ex.head === :invoke
            for (k, a) in enumerate(ex.args)
                _foreach_globalref(f, a, k == (ex.head === :invoke ? 2 : 1))
            end
        else
            for a in ex.args; _foreach_globalref(f, a, false); end
        end
    end
    return nothing
end

"""
    surface_forms(M::Module, S::Module = TraitBase) -> Vector{Pair{String,Int}}

The uses outside the surface by what they are, most frequent first: each syntax form, `Base.f` for a name, a qualified
name or a constructor, "a method of Base.f" for a method the module adds. It ranks what the surface's next tier must
take for `M` to fit in it.
"""
function surface_forms(M::Module, S::Module = TraitBase)
    d = Dict{String,Int}()
    for u in surface_uses(M, S)
        k = u.kind === :syntax ? string(u.form, " (", u.name, ")") : u.kind === :method ? string("a method of ", u.name) :
            u.kind === :constructor ? string("the constructor ", u.name) : u.name
        d[k] = get(d, k, 0) + 1
    end
    return sort!(collect(d); by = x -> (-x[2], x[1]))
end

# At a module's end: a module restricted to a surface is checked (traits §13); refused in `@enforce_fully_typed`, reported
# otherwise
function _surface_at_end(M::Module)
    S = get(_SURFACE, M, nothing)
    S === nothing && return nothing
    uses = surface_uses(M, S)
    isempty(uses) && return nothing
    err = SurfaceError(M, S, uses)
    _module_mode(M) == 2 && throw(err)
    @warn sprint(showerror, err)
    return nothing
end

# --- the calls a surface did not settle (the review of FT-S3, proposal 3) -----------------------------------------------

# per module restricted to a surface: `(the module's method, the types of the frame of Julia's code it entered)`, from the
# package check's own record of the frames it inferred; a call the surface settled (at a declaration) left no frame
const _SURFACE_CALLS = IdDict{Module,Vector{Any}}()

"""
    surface_calls(M::Module) -> Vector{Tuple{Method,Any}}

The calls of `M`'s own code (a module with `surface = …` whose package check ran) into Julia's code that no declaration
settled: each frame of Julia's code the check inferred, entered directly from the module's code, with the method that
entered it. It is the surface's guarantee read at the calls, beside the names `surface_uses` reads.
"""
surface_calls(M::Module) = Tuple{Method,Any}[(x[1], x[2]) for x in get(_SURFACE_CALLS, M, Any[])]

# Julia's default `getproperty` and `setproperty!` (`getfield`, `setfield!` with `convert`): field access as syntax in the
# surface (traits §10.5), so their frames are no call the surface left unsettled; a type's own method is
const _DEFAULT_PROPERTY = Method[]
function _is_default_property(m::Method)
    if isempty(_DEFAULT_PROPERTY)
        push!(_DEFAULT_PROPERTY, which(getproperty, Tuple{Any, Symbol}), which(setproperty!, Tuple{Any, Symbol, Any}))
    end
    return m === _DEFAULT_PROPERTY[1] || m === _DEFAULT_PROPERTY[2]
end

# at the module's end, after its package check: reported, not refused, while the surface's tiers grow (traits §13)
function _surface_calls_report(M::Module)
    haskey(_SURFACE, M) || return nothing
    v = get(_SURFACE_CALLS, M, Any[])
    isempty(v) && return nothing
    lines = [string("  `", x[2], "` from ", x[1].name, " (", basename(string(x[1].file)), ":", x[1].line, ")") for x in first(v, 12)]
    @warn string(M, " sees only the fully typed surface; its package check entered ", length(v), " frame",
                 length(v) == 1 ? "" : "s", " of Julia's code no declaration settled (traits §13):\n", join(lines, "\n"),
                 length(v) > 12 ? "\n  …" : "")
    return nothing
end
