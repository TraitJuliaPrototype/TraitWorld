# Assumptions (traits §14): what a fully typed module takes as given of code nobody declared, written where it is used.
#
#     total(v::Vector{F})::F where {F <: FloatLike} = @assume sum(v)::F
#
# The call runs, and its result is asserted when it runs, always: a wrong assumption is an error at its line that names it.
# The bounds check takes the call as settled, with that result (`src/bounds.jl`, `assumed_call`): what `sum` runs is not
# read, and whether it has a method at every type under the bound is not asked. The list of a module's assumptions is read
# from its methods' code, so that its image keeps it and an edit changes it.

"Where an assumption is written, and what: kept in the code of its method."
struct AssumptionSite
    mod::Module
    file::Symbol
    line::Int
    text::String
end

"""
    AssumptionError

What `@assume f(x)::T` raises where `f(x)` returned no `T`: the assumption, where it is written, and the type returned.
"""
struct AssumptionError <: Exception
    site::AssumptionSite
    expected::Any
    got::Any
end
function Base.showerror(io::IO, e::AssumptionError)
    print(io, "AssumptionError: the assumption `", e.site.text, "` (", e.site.mod, ", ", e.site.file, ":", e.site.line,
          ") does not hold: the call returned a ", e.got, ", not a ", e.expected)
end

"""
    @assume f(args...)::T

In a fully typed module, a call of a function nobody declared (Base's, another package's), with what its author takes as
given of it: its result is a `T`. The call runs as written, and its result is asserted; an `AssumptionError` names an
assumption that does not hold. The bounds check settles the call with the result `T`, at types left open too.
What the assumption does not say stays checked: the arguments, and a function given to `f`, as at any call: where the check cannot
read at which types `f` runs it, the call is refused (give `f` a declared method that takes a `Callable{A, S}`, or write the call
in the module). A `T` that is a `Callable{A, S}` gives the function in its box, which holds each call to the signature. An assumption about
the module's own function is refused (declare its result), one in a generated function too, one of a call that returns at no type,
and one about a call the check settles itself is reported.
`assumptions(M)` lists them, `check_assumptions(M)` asks each at the members the session has.
"""
macro assume(ex)
    Meta.isexpr(ex, :(::)) && length(ex.args) == 2 || error("@assume: an assumption is a call and its result's type, f(x)::T; got $ex")
    call, T = ex.args
    parts = _assumed_call(call)
    parts === nothing && error("@assume: an assumption is about a call, f(x)::T; got $call")
    site = AssumptionSite(__module__, something(__source__.file, :none), __source__.line, string(_no_lines(ex)))
    return esc(Expr(:call, GlobalRef(@__MODULE__, :assumed), T, QuoteNode(site), parts...))
end
_no_lines(@nospecialize(x)) = x isa LineNumberNode ? nothing : !(x isa Expr) ? x :
    Expr(x.head, Any[_no_lines(a) for a in x.args if !(a isa LineNumberNode) || x.head === :macrocall]...)
# the callee and the arguments of a call as written (a keyword call's as Julia calls it), or `nothing`
function _assumed_call(@nospecialize(call))
    Meta.isexpr(call, :ref) && !_names_end(call) && return Any[GlobalRef(Base, :getindex), call.args...]
    if Meta.isexpr(call, :., 2) && Meta.isexpr(call.args[2], :tuple)                 # f.(x)
        return Any[GlobalRef(Base, :broadcast), call.args[1], call.args[2].args...]
    end
    Meta.isexpr(call, :call) || return nothing
    f, args = call.args[1], call.args[2:end]
    if f isa Symbol && length(string(f)) > 1 && startswith(string(f), ".") && Base.isoperator(f)   # a .+ b
        return Any[GlobalRef(Base, :broadcast), Symbol(string(f)[2:end]), args...]
    end
    kws = Any[]
    for a in args
        Meta.isexpr(a, :parameters) ? append!(kws, a.args) : Meta.isexpr(a, :kw) ? push!(kws, a) : nothing
    end
    pos = Any[a for a in args if !(Meta.isexpr(a, :parameters) || Meta.isexpr(a, :kw))]
    isempty(kws) && return Any[f, pos...]
    return Any[GlobalRef(Core, :kwcall), Expr(:tuple, Expr(:parameters, kws...)), f, pos...]
end
_names_end(@nospecialize(x)) = x === :end || x === :begin || (x isa Expr && any(_names_end, x.args))

@inline function assumed(::Type{T}, site::AssumptionSite, f::F, args::Vararg{Any,N}) where {T,F,N}
    r = f(args...)
    r isa T || throw(AssumptionError(site, T, typeof(r)))
    _signatures(T) === () && return r
    # (a function known by its signatures: in the box, which holds each call to them)
    r isa Dynamic{T} && return r
    _callable_met(T, r) || throw(AssumptionError(site, T, typeof(r)))
    return Dynamic{T}(r)
end

"""
    Assumption

One `@assume` of a module's code: the method it stands in, where, its text, the call's function and argument types and the
result's, each at the types the method declares (`nothing` where a splat hides them).
"""
struct Assumption
    mod::Module
    method::Method
    site::AssumptionSite
    call::Any       # Tuple{typeof(f), args...}, or nothing
    result::Any     # T, or nothing
end
Base.show(io::IO, a::Assumption) =
    print(io, a.site.text, "  in ", a.method.name, " (", a.mod, ", ", basename(string(a.site.file)), ":", a.site.line, ")",
          a.call === nothing ? "" : string("  at ", a.call), a.result === nothing ? "" : string(" returns ", a.result))

_site(@nospecialize(x)) = x isa QuoteNode ? _site(x.value) : x isa AssumptionSite ? x : nothing
function _sites_in(@nospecialize(x), out = AssumptionSite[])
    s = _site(x)
    s === nothing ? (x isa Expr && foreach(a -> _sites_in(a, out), x.args)) : push!(out, s)
    return out
end
_sites_of(m::Method) = isdefined(m, :source) && !isdefined(m, :generator) && m.source !== nothing ?
    unique!(reduce(append!, (_sites_in(x) for x in (Base.uncompressed_ast(m)::Core.CodeInfo).code); init = AssumptionSite[])) : AssumptionSite[]

# the assumed calls of a method at a signature, as Julia infers them: `site => (the call's types, the result's type)`
function _assumed_at(@nospecialize(sig), m::Method)
    out = Dict{AssumptionSite,Tuple{Any,Any}}()
    env = ccall(:jl_type_intersection_with_env, Any, (Any, Any), sig, m.sig)::Core.SimpleVector
    env[1] === Union{} && return out
    mi = CC.specialize_method(m, sig, env[2]::Core.SimpleVector)
    fr = CC.typeinf_frame(CC.NativeInterpreter(Base.get_world_counter()), mi, false)
    fr === nothing && return out
    src = fr.src
    for x in src.code
        Meta.isexpr(x, :(=)) && (x = x.args[2])
        (Meta.isexpr(x, :call) && length(x.args) >= 4) || continue
        s = _site(x.args[3])
        s === nothing && continue
        types = Any[CC.widenconst(CC.argextype(a, src, fr.sptypes)) for a in x.args[4:end]]
        X = CC.argextype(x.args[2], src, fr.sptypes)
        T = X isa Core.Const ? X.val : (t = CC.widenconst(X); u = Base.unwrap_unionall(t); u isa DataType && u.name === Type.body.name ?
                                        Base.rewrap_unionall(u.parameters[1], t) : nothing)
        f = CC.argextype(x.args[4], src, fr.sptypes)
        f isa Core.Const && (types[1] = Core.Typeof(f.val))
        out[s] = (Tuple{types...}, T)
    end
    return out
end

"""
    assumptions(M::Module; own = false) -> Vector{Assumption}

The assumptions the code of `M` makes (`@assume`), and those of the packages and modules it uses, at any depth (`own = true`:
`M`'s alone). Read from the methods, so a precompiled package's are listed as its source's are.
"""
function assumptions(M::Module; own::Bool = false)
    out = Assumption[]
    mods = own ? Any[M] : _used_modules(M)
    byroot = IdSet{Any}(mods)
    Base.visit(Core.methodtable) do m
        m isa Method || return
        any(x -> within_module(m.module, x), byroot) || return
        for s in _sites_of(m)
            at = get(_assumed_at(m.sig, m), s, (nothing, nothing))
            push!(out, Assumption(s.mod, m, s, at...))
        end
    end
    return sort!(out; by = a -> (string(a.mod), string(a.site.file), a.site.line))
end
function within_module(m::Module, root::Module)
    while m !== root
        p = parentmodule(m)
        p === m && return false
        m = p
    end
    return true
end
# the modules a module's names come from, at any depth, itself first (Julia's own none of them, nor the library)
function _used_modules(M::Module)
    out = Any[M]
    julias(m) = (r = Base.moduleroot(m); r === Base || r === Core || r === @__MODULE__() || (r === Main && m === Main))
    for m in out                        # (grows while it is walked)
        used = Any[]
        append!(used, ccall(:jl_module_usings, Any, (Any,), m)::Array{Any,1})
        for n in names(m; all = true, imported = true)
            isdefined(m, n) || continue
            try push!(used, Base.binding_module(m, n)) catch end
            x = Base.invokelatest(getglobal, m, n)
            x isa Module && push!(used, x)
        end
        for u in used
            (u isa Module && !julias(u) && !any(x -> within_module(u, x), out)) && push!(out, u)
        end
    end
    return out
end

"What `check_assumptions` found of one assumption at one signature of its method: `state` is `:holds`, `:no_method`, `:breaks` or `:unknown`."
struct AssumptionCheck
    assumption::Assumption
    sig::Any                # the method's signature asked, or nothing
    state::Symbol
    why::String
end
struct AssumptionReport
    mod::Module
    rows::Vector{AssumptionCheck}
end

"""
    check_assumptions(M::Module; at = Dict(), own = false) -> AssumptionReport

Each assumption of `M` (`assumptions(M)`) asked at the types the session knows: the members of the traits its method's variables
stand under, and the signatures the method already ran at. At each, the closed check of the assumed call alone, at concrete
types: `:holds`, `:no_method` (a call in it that no method takes), `:breaks` (its result is no `T`), or `:unknown`, with the reason: a result that inference does not
decide, a variable that any type may take. `at = Dict(f => [Tuple{…}, …])` names more signatures of the method of `f`.
"""
function check_assumptions(M::Module; at = Dict(), own::Bool = false)
    rows = AssumptionCheck[]
    for a in assumptions(M; own)
        sigs, open = _known_signatures(a.method)
        for (f, ts) in at
            f === _callee_object(Base.unwrap_unionall(a.method.sig).parameters[1]) &&
                append!(sigs, Any[Tuple{Core.Typeof(f), t.parameters...} for t in ts])
        end
        for v in open
            push!(rows, AssumptionCheck(a, nothing, :unknown, v))
        end
        for sig in unique(sigs)
            push!(rows, AssumptionCheck(a, sig, _check_assumption(a, sig)...))
        end
        (isempty(open) && isempty(sigs)) && push!(rows, AssumptionCheck(a, nothing, :unknown, "the session has no type its method takes"))
    end
    return AssumptionReport(M, rows)
end
function _check_assumption(a::Assumption, @nospecialize(sig))
    call, T = get(_assumed_at(sig, a.method), a.site, (nothing, nothing))
    call === nothing && return :unknown, "the call is not reached, or its arguments are splatted"
    (Base.isdispatchtuple(call) && T isa Type) || return :unknown, "the call's types are not concrete: $call"
    isempty(Base._methods_by_ftype(call, -1, Base.get_world_counter())) && return :no_method, "no method: $call"
    r = fully_typed_by_type(call)
    isempty(r.nomethods) && isempty(r.nomethods_reported) || return :no_method, "a call in it that no method takes: $call"
    rt = Core.Compiler.widenconst(r.result)
    left = isempty(r.sites) ? "" : "; $(length(r.sites)) call(s) in it are left to dispatch"
    rt === Union{} && return :breaks, "it never returns" * left
    rt <: T && return :holds, "returns $rt" * left
    typeintersect(rt, T) === Union{} && return :breaks, "returns $rt, no $T" * left
    return :unknown, "inferred to return $rt, which may be no $T" * left
end
# The concrete signatures of a method the session knows, and why there are others: its variables at the members of the
# traits they stand under, the outer ones first, and the signatures it was compiled at
const _SIGNATURES_ASKED = 256
function _known_signatures(m::Method)
    sigs, open = Any[], String[]
    for mi in Base.specializations(m)
        mi isa Core.MethodInstance && Base.isdispatchtuple(mi.specTypes) && !Core.Compiler.has_standin(mi.specTypes) && push!(sigs, mi.specTypes)
    end
    note(s) = (s in open || push!(open, s); nothing)
    members(@nospecialize(X)) = Any[c for c in members_of(X) if c isa DataType && isconcretetype(c) && c <: X && !(c <: Dynamic) && !(c <: Compiled)]
    function walk(@nospecialize(s))
        length(sigs) >= _SIGNATURES_ASKED && return note("more than $_SIGNATURES_ASKED signatures")
        if s isa UnionAll
            ub = s.var.ub
            _istrait_type(ub) || return isconcretetype(ub) ? walk(s{ub}) : note("$(s.var.name) stands for any type under $ub, not a list of members")
            return foreach(c -> walk(s{c}), members(ub))
        end
        ps = collect(Any, s.parameters)
        i = findfirst(p -> !(p isa Type && isconcretetype(p) || p isa DataType && p.name === Type.body.name), ps)
        i === nothing && return (push!(sigs, s); nothing)
        p = ps[i]
        p isa Union && return foreach(c -> walk(Tuple{ps[1:i-1]..., c, ps[i+1:end]...}), Base.uniontypes(p))
        (p isa Type && _istrait_type(p)) || return note("an argument of any type under $p, not a list of members")
        return foreach(c -> walk(Tuple{ps[1:i-1]..., c, ps[i+1:end]...}), members(p))
    end
    walk(m.sig)
    return unique!(sigs), open
end
function Base.show(io::IO, ::MIME"text/plain", r::AssumptionReport)
    n(s) = count(x -> x.state === s, r.rows)
    print(io, r.mod, ": ", length(unique(x -> (x.assumption.method, x.assumption.site), r.rows)), " assumptions asked at the types the session knows: ",
          n(:holds), " hold, ", n(:no_method), " have no method, ", n(:breaks), " break, ", n(:unknown), " could not be told")
    for x in r.rows
        x.state === :holds && !occursin("dispatch", x.why) && continue
        print(io, "\n  ", x.state, "  ", x.assumption.site.text, " (", basename(string(x.assumption.site.file)), ":", x.assumption.site.line, ")",
              x.sig === nothing ? "" : string(" at ", x.sig), ": ", x.why)
    end
end

export @assume, assumptions, check_assumptions, AssumptionError
