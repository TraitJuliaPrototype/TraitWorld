# Declared signatures (traits §6.5, §6.8, §12.2; compiler §6.8, §10.1; the design of fully typed packages, rules 5,
# 10 and 22). A function's owner declares `f(a::T, …)::R where {…}`, one per form of call, several per function; the
# entries live on the TypeName of the function's type, where Julia's inference reads them in fully typed code, and a
# package's image keeps them. Where two entries overlap, the narrower one's result lies within the wider one's. A
# method another module adds to a declared function lies within an entry, and its result is checked against the
# entry's where it is defined: within, disjoint or wider. Refused under `@enforce_fully_typed`, reported under
# `@warn_not_fully_typed`; for a plain module only a disjoint result is reported, and only where its author sees it.

"""
    DeclaredSignature

One declared signature of a function (traits §6.5): `f`, the signature `sig` as a tuple type of the function's type
and its arguments wrapped in the declaration's variables, the result `rt` in the same variables, the keywords `kw` (a
`NamedTuple` type, or `nothing`), and where it was declared.
"""
struct DeclaredSignature
    f::Any
    sig::Any
    rt::Any
    kw::Any
    mod::Module
    file::Symbol
    line::Int
end

"""
    declared_signatures(f) -> Vector{DeclaredSignature}

The signatures declared for the function `f` (traits §6.5), from its type's TypeName, where Julia's inference reads
them and its package's image keeps them; empty where it has none.
"""
function declared_signatures(@nospecialize(f))
    ds = ccall(:jl_declared_signatures, Any, (Any,), f)
    out = DeclaredSignature[]
    ds isa Core.SimpleVector || return out
    for e in ds
        e = e::Core.SimpleVector
        push!(out, DeclaredSignature(f, e[1], e[2], e[3], e[4]::Module, e[5]::Symbol, e[6]::Int))
    end
    return out
end
_entries(@nospecialize(f)) = (ds = ccall(:jl_declared_signatures, Any, (Any,), f); ds isa Core.SimpleVector ? ds : Core.svec())
# The entries of the calls whose callee's type is `F` (compiler §6.8): a function's type's; a type's constructor's
# (`F` is `Type{X}`, `IteratorSize(T)`, traits §10.6) on `X`'s own TypeName, which its instances' calls share, so each
# entry is taken where its signature's callee type holds `F`
function _entries_at(@nospecialize(F))
    tn = CC.declared_typename(F)
    (tn === nothing || !isdefined(tn, :declared)) && return Core.svec()
    es = getfield(tn, :declared)::Core.SimpleVector
    out = Any[]
    for e in es
        sig = (e::Core.SimpleVector)[1]
        u = Base.unwrap_unionall(sig)
        (u isa DataType && !isempty(u.parameters)) || continue
        c = Base.rewrap_unionall(u.parameters[1], sig)
        (try F <: c catch; false end) && push!(out, e)
    end
    return length(out) == length(es) ? es : Core.svec(out...)
end
_has_declared(@nospecialize(F)) = !isempty(_entries_at(F))
# Julia declares a part of what its functions take, `copy(::Array)`: a declaration states that part, and what lies beside it, a
# package's own method or a call, is an undeclared function's. (A package's declarations are the whole of its function, traits §6.8; `convert`
# too: its missing method is Julia's failure signal, §10.6.)
_declared_in_part(@nospecialize(f)) = f !== convert && owner(_callee_module(f)) === owner(Base)

# What a method owes its callers beside the declared signatures: entries of the same form, whose third part is `:owed`.
# - By what its function means: `convert(T, x)` is a `T`; a sum or a product of three or more values is that of two at a time, as its callers
#   read it, so its declared result is what the calls of two return, inferred where it is judged (`_owed_at`).
# - By another package's method at a trait of its own, `Base.copy(x::X)::Int`: a caller at a value known by `X` reads that one, whatever
#   method a member's package adds for its type.
_owes(@nospecialize(F)) = F === typeof(convert) || F === typeof(+) || F === typeof(*)
const _CONVERT_OWED = let T = TypeVar(:T); Core.svec(UnionAll(T, Tuple{typeof(convert), Type{T}, Any}), T, :owed, Base, Symbol("essentials.jl"), 0); end
function _owed_entry(@nospecialize(msig))
    F = (Base.unwrap_unionall(msig)::DataType).parameters[1]
    F === typeof(convert) && return _CONVERT_OWED
    (F === typeof(+) || F === typeof(*)) || return nothing
    s = _at_three(msig)
    return s === nothing ? nothing : Core.svec(s, Any, :owed, Base, Symbol("operators.jl"), 0)
end
# the methods of other packages at a trait of theirs that meet the method: each an entry, its result as written, else inferred at the meeting
# (then the seventh part, the method)
function _trait_entries(m::Method, @nospecialize(msig))
    out = Any[]
    F = (Base.unwrap_unionall(msig)::DataType).parameters[1]
    f = _callee_object(F)
    (f isa Function && Base.moduleroot(_callee_module(f)) in (Base, Core)) || return out
    P = _package_root(m.module)
    for x in methods(f)
        x = x::Method
        r = Base.moduleroot(x.module)
        (r === Base || r === Core || r === @__MODULE__) && continue
        (_within_module(x.module, P) || _is_trait_method(x) || !_at_trait(x.sig)) && continue
        written = isdefined(x, :declared_result) && (x.declared_result isa Type || x.declared_result isa TypeVar)
        push!(out, Core.svec(x.sig, written ? x.declared_result : Any, :owed, x.module, x.file, Int(x.line), x))
    end
    return out
end
function _at_trait(@nospecialize(sig))
    for p in (Base.unwrap_unionall(sig)::DataType).parameters[2:end]
        p isa Core.TypeofVararg && continue
        p isa TypeVar && (p = p.ub)
        p isa Type && istrait(p) && !(Base.moduleroot((Base.unwrap_unionall(p)::DataType).name.module) in (Base, Core)) && return true
    end
    return false
end
# the signature at three arguments, or at as many more as the method asks for
function _at_three(@nospecialize(msig))
    ps = Any[(Base.unwrap_unionall(msig)::DataType).parameters...]
    if ps[end] isa Core.TypeofVararg
        v = pop!(ps)
        isdefined(v, :N) && return nothing
        while length(ps) < 4; push!(ps, v.T); end
    end
    return length(ps) < 4 ? nothing : Base.rewrap_unionall(Tuple{ps...}, msig)
end
_chain(f, a, b) = f(a, b)
_chain(f, a, b, c, ds...) = _chain(f, f(a, b), c, ds...)
_chain_sig(@nospecialize(s)) = Base.rewrap_unionall(Tuple{typeof(_chain), (Base.unwrap_unionall(s)::DataType).parameters...}, s)
# the entry with its result at `s`: what the trait's method returns there, or the calls of two (none: no caller reads a chain there)
function _owed_at(e::Core.SimpleVector, @nospecialize(s), world::UInt)
    (e[3] === :owed && e[2] === Any) || return e
    rt = length(e) == 7 ? _infer_new_method(e[7]::Method, s, world) :
         Base.infer_return_type(_chain, Tuple{(Base.unwrap_unionall(_chain_sig(s))::DataType).parameters[2:end]...}; world)
    return Core.svec(e[1], rt === Union{} ? Any : rt, e[3], e[4], e[5], e[6])
end

# A signature at each type of the unions its variables are bounded by, `get(::IO, ::Any, ::T) where {T <: Union{Number, Symbol}}` at a number and at a symbol
function _split_bounds(@nospecialize(s))
    s isa UnionAll || return Any[s]
    out = Any[]
    for u in Base.uniontypes(s.var.ub)
        v = u === s.var.ub ? s.var : TypeVar(s.var.name, u)
        for p in _split_bounds(v === s.var ? s.body : s{v})
            push!(out, UnionAll(v, p))
        end
    end
    return out
end

# Whether a meeting of a method with a declared signature holds only types nobody has: an argument there is of a trait and of a type of
# Julia's at once (a method at the package's own trait `X`, and `isempty(::AbstractArray)`), and no member of the trait is one.
function _nobodys(@nospecialize(s))
    for p in (Base.unwrap_unionall(s)::DataType).parameters[2:end]
        p isa Core.TypeofVararg && continue
        t = Base.rewrap_unionall(p isa TypeVar ? p.ub : p, s)
        _is_meet(t) && !_has_type(t, 0) && return true
    end
    return false
end
_is_meet(@nospecialize(t)) = (u = Base.unwrap_unionall(t); u isa DataType && u.name === _ALL_NAME)
const _ALL_NAME = (Base.unwrap_unionall(All)::DataType).name
function _has_type(@nospecialize(t), depth::Int)
    t === Union{} && return false
    depth > 8 && return true
    u = Base.unwrap_unionall(t)
    if u isa Union
        return _has_type(Base.rewrap_unionall(u.a, t), depth + 1) || _has_type(Base.rewrap_unionall(u.b, t), depth + 1)
    end
    parts = _is_meet(t) ? Any[Base.rewrap_unionall(p, t) for p in Base.unwrap_unionall(u.parameters[1]).parameters] : Any[t]
    k = 0
    for i in 1:length(parts)
        istrait(parts[i]) && (k = i; break)
    end
    k == 0 && return true
    for c in members_of(parts[k])                       # (each beside the other parts)
        x = c
        for i in 1:length(parts)
            i == k || (x = typeintersect(x, parts[i]))
        end
        _has_type(x, depth + 1) && return true
    end
    return false
end
# the callee type of a callable: a function's type, or `Type{X}` for a type called as a constructor
_callee_type(@nospecialize(f)) = f isa Type ? Type{f} : typeof(f)
# the module that owns a callable: a function's type's, or a type's own for a constructor (`typeof(IteratorSize)` is
# `DataType`, whose module is `Core`: never the callee's owner)
# (`(::Type{U})(x)` at a union `U`: its first member's module; `Union{}` is Core's)
_callee_module(@nospecialize(f)) = f isa Type ? (u = Base.unwrap_unionall(f); u isa DataType ? u.name.module : u isa Union ? _callee_module(u.a) : Core) :
                                                typeof(f).name.module
# the callable a callee type names, or nothing: a function, or the type a constructor's `Type{X}` names
function _callee_object(@nospecialize(F))
    F isa DataType || return nothing
    if F.name === Type.body.name
        X = F.parameters[1]
        return X isa TypeVar ? nothing : X
    end
    return isdefined(F, :instance) ? F.instance : nothing
end

# --- the macro -------------------------------------------------------------------------------------------------------

"""
    @declare f(a::T, b::Int; tol::Float64)::R where {T <: X}

At the top level of the function's own module: declares a signature of `f`, one per form of call (traits §6.5). Its
types are concrete types, traits and the `where` variables; the result is in the same variables. A function may have
several declared signatures; where two overlap, the narrower one's result must lie within the wider one's
(`DeclarationError` otherwise). A name the module has not defined yet becomes a function of it.

In fully typed code a call whose argument types do not settle it (a value known by its trait) is typed by the
declared signatures it falls under, and checked when it returns: its `TypeError` names the method and the
declaration. A declared result `Nothing` is not used. A method another module adds lies within a declared signature
and is checked against its result where it is defined (traits §6.8).
"""
macro declare(ex)
    return esc(_declare_expr(__module__, __source__, ex))
end

function _declare_expr(mod::Module, src::LineNumberNode, ex)
    wherevars = Any[]
    sig = ex
    while Meta.isexpr(sig, :where)
        append!(wherevars, sig.args[2:end])
        sig = sig.args[1]
    end
    (Meta.isexpr(sig, :(::)) && length(sig.args) == 2 && Meta.isexpr(sig.args[1], :call)) ||
        error("@declare: a declared signature is f(a::T, …)::R, with an optional `where`; got $ex")
    call, result = sig.args[1], sig.args[2]
    # `f(…)::R where {T}` parses as `f(…)::(R where {T})`: the declaration's `where`
    while Meta.isexpr(result, :where)
        append!(wherevars, result.args[2:end])
        result = result.args[1]
    end
    fname = call.args[1]
    fname isa Symbol ||
        error("@declare: only the function's owner declares its signatures, at the top level of its module: " *
              "write `@declare $(Meta.isexpr(fname, :.) ? fname.args[end] isa QuoteNode ? fname.args[end].value : fname : fname)(…)` " *
              "in the module that defines it; got $fname")
    pos = Any[]
    kws = Pair{Symbol,Any}[]
    for (i, a) in enumerate(call.args[2:end])
        if Meta.isexpr(a, :parameters)
            for k in a.args
                Meta.isexpr(k, :kw) && (k = k.args[1])          # a default is the method's, not the declaration's
                (Meta.isexpr(k, :(::)) && length(k.args) == 2 && k.args[1] isa Symbol) || k isa Symbol ||
                    error("@declare: a keyword is name::T: $k")
                push!(kws, k isa Symbol ? (k => :Any) : (k.args[1] => k.args[2]))
            end
            continue
        end
        va = Meta.isexpr(a, :...)
        va && (i == length(call.args) - 1 || error("@declare: only the last argument is a vararg: $call"))
        b = va ? a.args[1] : a
        ty = b isa Symbol ? :Any :
             Meta.isexpr(b, :(::)) && length(b.args) == 2 ? b.args[2] :
             Meta.isexpr(b, :(::)) && length(b.args) == 1 ? b.args[1] :
             error("@declare: an argument is name, name::T or ::T: $b")
        push!(pos, va ? Expr(:curly, :Vararg, ty) : ty)
    end
    vars = Any[]
    binds = Any[]
    for w in wherevars
        if w isa Symbol
            push!(binds, :($w = TypeVar($(QuoteNode(w)))))
        elseif Meta.isexpr(w, :<:) && length(w.args) == 2 && w.args[1] isa Symbol
            push!(binds, :($(w.args[1]) = TypeVar($(QuoteNode(w.args[1])), $(w.args[2]))))
            w = w.args[1]
        elseif Meta.isexpr(w, :>:) && length(w.args) == 2 && w.args[1] isa Symbol
            push!(binds, :($(w.args[1]) = TypeVar($(QuoteNode(w.args[1])), $(w.args[2]), Any)))
            w = w.args[1]
        elseif Meta.isexpr(w, :comparison) && length(w.args) == 5 && w.args[2] === :<: && w.args[4] === :<:
            push!(binds, :($(w.args[3]) = TypeVar($(QuoteNode(w.args[3])), $(w.args[1]), $(w.args[5]))))
            w = w.args[3]
        else
            error("@declare: a `where` variable is T, T <: U, T >: L or L <: T <: U: $w")
        end
        push!(vars, w)
    end
    lib = GlobalRef(@__MODULE__, :_declare_signature!)
    kwex = isempty(kws) ? nothing :
        :(NamedTuple{$(Tuple(first.(kws))), Tuple{$(last.(kws)...)}})
    body = Expr(:block, binds...,
        :($lib($mod, $fname, Tuple{typeof($fname), $(pos...)}, $result, $kwex, TypeVar[$(vars...)],
               $(QuoteNode(src.file)), $(src.line))))
    out = Expr(:block)
    # a name the module has not defined yet: a function of its own
    isdefined(mod, fname) || push!(out.args, Expr(:function, fname))
    push!(out.args, Expr(:let, Expr(:block), body), nothing)
    return out
end

# --- the declaration ------------------------------------------------------------------------------------------------

# The fully typed mode of a module, 0 off, 1 warn, 2 enforce (compiler §2.7), and of a method (its own, else its
# module's)
function _module_mode(m::Module)
    o = ccall(:jl_get_module_trait_options, Cint, (Any,), m)
    return (o & 32) != 0 ? 2 : (o & 16) != 0 ? 1 : 0
end
_method_mode(m::Method) = Int(ccall(:jl_method_fully_typed, Cint, (Any,), m))

# the entry's relation of arguments and result, `Tuple{R, F, A…}` in the declaration's variables: an entry is narrower
# than another where its relation lies within the other's
function _relation(@nospecialize(sig), @nospecialize(rt))
    vars = TypeVar[]
    s = sig
    while s isa UnionAll
        push!(vars, s.var)
        s = s.body
    end
    r = Tuple{rt, (s::DataType).parameters...}
    for v in reverse(vars)
        r = UnionAll(v, r)
    end
    return r
end
# the relation restricted to the arguments of `I`
function _relation_at(@nospecialize(sig), @nospecialize(rt), @nospecialize(I))
    vars = TypeVar[]
    s = I
    while s isa UnionAll
        push!(vars, s.var)
        s = s.body
    end
    a = Tuple{Any, (s::DataType).parameters...}
    for v in reverse(vars)
        a = UnionAll(v, a)
    end
    return typeintersect(_relation(sig, rt), a)
end

"""
    _declare_signature!(mod, f, sig, rt, kw, vars, file, line)

`@declare`'s work (traits §6.5): the declaring module owns `f`; every variable of the result occurs in the signature;
the entry nests with the entries it overlaps (rule 22); a redeclaration keeps its result. Then the methods `f` has are
checked against it (rule 10) and the entry is written on `f`'s TypeName (`jl_declare_signature`).
"""
function _declare_signature!(mod::Module, @nospecialize(f), @nospecialize(sig), @nospecialize(rt), @nospecialize(kw),
                             vars::Vector{TypeVar}, file::Symbol, line::Int)
    F = typeof(f)
    (F isa DataType && isconcretetype(F)) || throw(DeclarationError("@declare: `$f` is no function"))
    fm = F.name.module
    fm === mod || throw(DeclarationError("@declare $(_callform(sig)) in $mod: only $(_owner_name(owner(fm))), " *
        "the owner of `$(nameof(f))` ($fm), declares its signatures; declare a function of your own"))
    sigfree = _free_vars(sig)
    for v in reverse(vars)
        any(w -> w === v, sigfree) && (sig = UnionAll(v, sig))
    end
    for v in _free_vars(rt)
        any(w -> w === v, vars) || throw(DeclarationError("@declare $(_callform(sig)): the result names $v, which is no `where` variable"))
        any(w -> w === v, sigfree) || throw(DeclarationError(
            "@declare $(_callform(sig)): the result's variable $v occurs in no argument, so no call fixes it"))
    end
    entry = Core.svec(sig, rt, kw, mod, file, line)
    _check_nesting(f, sig, rt, kw)
    ccall(:jl_declare_signature, Cvoid, (Any, Any), f, entry)
    # the methods defined before the declaration: each checked against it, as one defined after it is (its result at its
    # module's end, where the module is open)
    for m in methods(f)
        m = m::Method
        m.sig == sig && continue
        vs, reqs = _declared_cheap(m, Core.svec(entry))
        if !isempty(reqs) && _module_open(m.module)
            _rule10_pend!(m)
        elseif !isempty(reqs)
            append!(vs, _runtime_site(_judge_results, Tuple{Method,Core.SimpleVector,Any}[(m, e, s) for (e, s) in reqs])::Vector{DeclaredVerdict})
        end
        for v in vs
            _act_on(v, m; at_declaration = true)
        end
    end
    _note_declared!(f)
    return nothing
end

# Rule 22: an entry nests with each entry it overlaps (the narrower one's result within the wider one's, at the
# arguments both take); an entry at the same signature and keywords keeps its result
function _check_nesting(@nospecialize(f), @nospecialize(sig), @nospecialize(rt), @nospecialize(kw))
    for d in _entries(f)
        d = d::Core.SimpleVector
        dsig, drt = d[1], d[2]
        I = typeintersect(sig, dsig)
        I === Union{} && continue
        if sig == dsig && (kw === d[3] || (kw !== nothing && d[3] !== nothing && kw == d[3]))
            _relation(sig, rt) == _relation(dsig, drt) && return nothing
            throw(DeclarationError("@declare $(_written_decl(f, sig, rt)): `$(nameof(f))` is declared at this signature " *
                "with the result $drt ($(d[4]), $(basename(string(d[5]))):$(d[6])); a declared result is fixed once declared: " *
                "code compiled with it asserts it"))
        end
        E, D = _relation(sig, rt), _relation(dsig, drt)
        if sig <: dsig
            E <: D && continue
        elseif dsig <: sig
            D <: E && continue
        else
            RE, RD = _relation_at(sig, rt, I), _relation_at(dsig, drt, I)
            (RE <: RD || RD <: RE) && continue
        end
        throw(DeclarationError("@declare $(_written_decl(f, sig, rt)): it overlaps $(_written_decl(f, dsig, drt)) " *
            "($(d[4]), $(basename(string(d[5]))):$(d[6])), and their results do not nest where both apply: the narrower " *
            "signature's result lies within the wider one's (rule 22). Declare a result within $drt, or a signature " *
            "that does not overlap"))
    end
    return nothing
end

# a declared signature as written: `f(::A, ::B)::R where {T <: X}`
_written_decl(@nospecialize(f), @nospecialize(sig), @nospecialize(rt)) =
    sprint(Base.show_declared_signature, nameof(f), sig, rt)

# --- rule 10: a method against the declared signatures ---------------------------------------------------------------

"""
One verdict of a method of a declared function against a declared signature (traits §6.8): `kind` is `:within`,
`:wider` (its result, inferred where both apply, is wider than the declared one), `:disjoint` (it never returns
within the declared result), `:outside` (another module's method in no declared signature) or `:owner` (another
module's method at a position the declaration fixes to a concrete type, which only the function's owner fills).
`rt` is the method's inferred result there, `declared` the declared result.
"""
struct DeclaredVerdict
    method::Method
    kind::Symbol
    sig::Any
    rt::Any
    declared::Any
    entry::Core.SimpleVector
end

# the signature of a method for the declaration's check: its positional part (a keyword call's, `kwcall`'s method)
function _positional_sig(m::Method)
    u = Base.unwrap_unionall(m.sig)
    u isa DataType || return nothing
    ps = u.parameters
    isempty(ps) && return nothing
    if ps[1] === typeof(Core.kwcall)
        length(ps) >= 3 || return nothing
        return Base.rewrap_unionall(Tuple{ps[3:end]...}, m.sig)
    end
    return m.sig
end

# whether the method's function is its definer's own: the same owner (joint owners count)
function _owners_method(m::Method, @nospecialize(f))
    fm = _callee_module(f)
    return owns(owner(m.module), owner(fm))
end

"The verdicts of the method `m` against the entries `es` it overlaps (rule 10): one for each, or `:outside`."
function _declared_verdicts(m::Method, es::Core.SimpleVector)
    out, reqs = _declared_cheap(m, es)
    isempty(reqs) && return out
    # (the stand-ins, the walk and inference handle types of any kind: a run-time site by intent, the definition hook's
    # own code stays in the deep class, gate n36)
    append!(out, _runtime_site(_judge_results, Tuple{Method,Core.SimpleVector,Any}[(m, e, s) for (e, s) in reqs])::Vector{DeclaredVerdict})
    return out
end

# Rule 10's cheap rules (traits §6.8), which run at a definition: the method lies within a declared signature, and only
# the owner defines it where the declaration fixes its arguments; a keyword method's signature. Returns those verdicts
# and the meetings whose result is judged (`(entry, meeting)`), at the module's end or after the definition.
function _declared_cheap(m::Method, es::Core.SimpleVector)
    out = DeclaredVerdict[]
    reqs = Tuple{Core.SimpleVector,Any}[]
    msig = _positional_sig(m)
    msig === nothing && return out, reqs
    u = Base.unwrap_unionall(msig)::DataType
    F = u.parameters[1]
    f = _callee_object(F)
    f === nothing && return out, reqs
    own = _owners_method(m, f)
    # a keyword call's method (`kwcall`), and a forwarder (the bounds engine reads the method it forwards to): the signature only; the result is
    # another method's, checked there
    others = msig !== m.sig || @static(_BOUNDS_COMPILED ? Bounds.use_bounds() && Bounds.is_forwarder(m) : false)
    within_some = false
    for e in es
        e = e::Core.SimpleVector
        esig = e[1]
        s = typeintersect(msig, esig)
        s === Union{} && continue
        msig <: esig ? (within_some = true) : _nobodys(s) && continue
        if !own && msig <: esig && !_method_names_open_position(m, msig, esig) && !(_runtime_site(_breaks_tie, m, _world_before(m))::Bool)
            # only the owner defines it, or who breaks a tie of two packages' methods there (§12.2); a plain module's method exists anyway (a pirate, §12.2), so its result is
            # judged too and a disjoint one reported where its author sees it (rule 18's exception reads it)
            push!(out, DeclaredVerdict(m, :owner, s, nothing, e[2], e))
            others || push!(reqs, (e, s))
            continue
        end
        if others
            msig <: esig && push!(out, DeclaredVerdict(m, :within, s, nothing, CC.declared_result_at(esig, e[2], s), e))
            continue
        end
        push!(reqs, (e, s))
    end
    if !within_some && !own && !isempty(es) && owner(_callee_module(f)) !== owner(Base)
        push!(out, DeclaredVerdict(m, :outside, msig, nothing, nothing, es[1]))
    end
    if !others
        owed = _trait_entries(m, msig)
        e = _owed_entry(msig)
        e === nothing || push!(owed, e)
        for e in owed
            e = e::Core.SimpleVector
            s = typeintersect(msig, e[1])
            s === Union{} || _nobodys(s) || push!(reqs, (e, s))
        end
    end
    return out, reqs
end

_verdict_kind(@nospecialize(rt), @nospecialize(declared)) =
    rt <: declared ? :within : typeintersect(rt, declared) === Union{} ? :disjoint : :wider
_verdict_rank(k::Symbol) = k === :within ? 0 : k === :wider ? 1 : k === :vacuous ? 2 : 3
# the faults of a reading that make it raise: a call no method takes, a call or builtin that only raises at the open
# value, a closed build's refusal, a test by dispatch that narrows no variable
const _RAISE_KINDS = (:nomethod, :throws, :refusal, :dispatch, :needs_method)

"""
Rule 10's judgement of results (traits §6.8), for meetings `(method, entry, meeting)`: the method's result where it meets
the declared signature, against the declared result there.
- Where the declared result names no `where` variable: inference at the meeting with its variables free, which reads a
  result that holds every instance's, in the world it runs in.
- Where it names one: the package check's walk of the method at the meeting's check signature (traits §14.1): each
  variable at a fresh opaque stand-in, the same in the method and the declaration; each type test met in the package's
  own code, a callee's too, and each test by dispatch narrowed, every narrowed branch read in the same way. Each reading's
  result is judged against the declared result at its stand-ins. A reading whose result is `Union{}` is within only
  where it raises on purpose (no fault of the check makes it raise); otherwise it is not within (`:vacuous`). The worst
  reading is the verdict: disjoint, vacuous, wider, within.
`prior`: the rows of a check already made (the package check's own, `(tag of each method, rows)`), read for a method
checked there at the same check signature. `reach`: a function's type => the methods whose judgement rested on it.
"""
function _judge_results(reqs::Vector{Tuple{Method,Core.SimpleVector,Any}}; world::UInt = Base.get_world_counter(),
                        prior::Union{Nothing,Tuple{IdDict{Method,Any},Vector{Any}}} = nothing,
                        reach::Union{Nothing,IdDict{Any,Vector{Method}}} = nothing)
    by_bounds = @static _BOUNDS_COMPILED ? Bounds.use_bounds() : false
    out = Vector{Any}(undef, length(reqs))
    walkreq = Tuple{Int,CheckSignature}[]
    for (i, (m, e, s)) in enumerate(reqs)
        e = _owed_at(e, s, world)
        esig, ert = e[1], e[2]
        names_var = ert isa TypeVar || (ert isa Type && Base.has_free_typevars(ert))
        cs = names_var ? (try check_signature(m; sig = s, counts = by_bounds) catch; nothing end) : nothing
        if cs === nothing || cs.sig === nothing
            out[i] = _judge_free(m, e, s, world, reach)
        else
            push!(walkreq, (i, cs))
        end
    end
    isempty(walkreq) && return DeclaredVerdict[out...]
    rows = Any[]
    todo = Tuple{Int,CheckSignature}[]
    # (the bounds engine reads the method at the meeting as it reads an entry at its own signature)
    @static if _BOUNDS_COMPILED
        by_bounds && (Bounds.read_meetings!(rows, Tuple{Int,Method,CheckSignature}[(i, reqs[i][1], cs) for (i, cs) in walkreq], reach); @goto judged)
    end
    for (i, cs) in walkreq
        m = reqs[i][1]
        # (an entry is checked at the check signature of its own signature: the same reading where the meeting is it)
        if prior !== nothing && haskey(prior[1], m) && (try reqs[i][3] == m.sig catch; false end)
            t = prior[1][m]
            base = findfirst(r -> r[1] == t && isempty(r[5]), prior[2])
            if base !== nothing
                for r in prior[2]
                    r[1] == t && push!(rows, (i, r[2], r[3], r[4], r[5], r[6]))
                end
                continue
            end
        end
        push!(todo, (i, cs))
    end
    # one package check of the rest, per package
    byroot = IdDict{Module,Vector{Tuple{Int,CheckSignature}}}()
    for (i, cs) in todo
        push!(get!(() -> Tuple{Int,CheckSignature}[], byroot, _package_root(reqs[i][1].module)), (i, cs))
    end
    for (root, rs) in byroot
        rr = Any[]
        R = reach === nothing ? nothing : IdDict{Any,Vector{Method}}()
        res = reach === nothing ? nothing : Any[]
        _check_methods(Method[reqs[i][1] for (i, _) in rs]; root, css = CheckSignature[cs for (_, cs) in rs],
                       ats = Any[reqs[i][3] for (i, _) in rs], tags = Any[i for (i, _) in rs], results = rr, reach = R,
                       boundary = false, residuals = res)
        append!(rows, rr)
        if R !== nothing
            # the residual's Base calls can change a verdict too (rule 14's residual, the review of FT-S1, §4)
            for r in res
                (r[2] isa Function || r[2] isa Type) || continue
                F = r[2] isa Function ? typeof(r[2]) : r[2]
                v = get!(() -> Method[], R, F)
                any(x -> x === r[1], v) || push!(v, r[1])
            end
            _merge_reach!(reach, R)
        end
    end
    @label judged
    for (i, cs) in walkreq
        m, e, s = reqs[i]
        esig, ert = e[1], e[2]
        worst = nothing
        for r in rows
            r[1] == i || continue
            sig, rt, nf, wh, vars = r[2], r[3], r[4], r[5], r[6]
            d = CC.declared_result_at(esig, ert, sig)
            k = rt === Union{} ? (nf > 0 ? :vacuous : :within) : _verdict_kind(rt, d)
            if worst === nothing || _verdict_rank(k) > _verdict_rank(worst[1])
                worst = (k, rt, d, wh, vars)
            end
        end
        if worst === nothing
            # the check signature selects another method, or none (a kept form beside the method as written): the method
            # itself inferred at its check signature, not narrowed; `Union{}` within where it raises at the bound too
            d = CC.declared_result_at(esig, ert, cs.sig)
            lr = reach === nothing ? nothing : IdDict{Any,Vector{Method}}()
            rt = _infer_new_method(m, cs.sig, world; reach = lr === nothing ? nothing : (m, lr))
            lr === nothing || _merge_reach!(reach, lr)
            k = rt === Union{} ? (_may_return_at_bound(cs.sig, world) ? :vacuous : :within) : _verdict_kind(rt, d)
            out[i] = DeclaredVerdict(m, k, s, _standins_named(rt, cs.vars), _standins_named(d, cs.vars), e)
            continue
        end
        k, rt, d, wh, vars = worst
        named_rt = _standins_named(rt, vars)
        named_rt = isempty(wh) ? named_rt : string(named_rt, " (where ", wh, ")")
        out[i] = DeclaredVerdict(m, k, s, named_rt, _standins_named(d, vars), e)
    end
    return DeclaredVerdict[out...]
end

# the free judgement (traits §6.8): inference at the meeting with its variables free, in the world it runs in
function _judge_free(m::Method, e::Core.SimpleVector, @nospecialize(s), world::UInt, reach)
    declared = CC.declared_result_at(e[1], e[2], s)
    lr = reach === nothing ? nothing : IdDict{Any,Vector{Method}}()
    rt = _infer_new_method(m, s, world; reach = lr === nothing ? nothing : (m, lr))
    lr === nothing || _merge_reach!(reach, lr)
    return DeclaredVerdict(m, _verdict_kind(rt, declared), s, rt, declared, e)
end
function _merge_reach!(into::IdDict{Any,Vector{Method}}, from::IdDict{Any,Vector{Method}})
    into === _RULE10_REACH || return _merge_reach_unlocked!(into, from)
    lock(_RULE10_LOCK)
    try
        return _merge_reach_unlocked!(into, from)
    finally
        unlock(_RULE10_LOCK)
    end
end
function _merge_reach_unlocked!(into::IdDict{Any,Vector{Method}}, from::IdDict{Any,Vector{Method}})
    for (F, ms) in from
        v = get!(() -> Method[], into, F)
        for m in ms
            any(x -> x === m, v) || push!(v, m)
        end
    end
    return into
end

# a type with each stand-in of `vars` printed as its variable: what the author wrote
function _standins_named(@nospecialize(T), vars::Vector)
    named = false
    for v in vars
        v.standin isa Type && (named = true)
    end
    named && mentions_standin(T) || return T
    str = string(T)
    for v in vars
        v.standin isa Type || continue
        for form in unique!([string(v.standin), repr(v.standin)])
            str = replace(str, form => v.name)
        end
    end
    return str
end

# Rule 10's "who": a method of another module's declared function names one of its definer's own types at a position
# the declaration leaves open (a trait, a variable, an untyped argument); where every such position is concrete in the
# declaration, only the function's owner adds the method
function _method_names_open_position(m::Method, @nospecialize(msig), @nospecialize(esig))
    definer = owner(m.module)
    mu = Base.unwrap_unionall(msig)::DataType
    eu = Base.unwrap_unionall(esig)::DataType
    n = min(length(mu.parameters), length(eu.parameters))
    for i in 2:n
        p = mu.parameters[i]
        q = eu.parameters[i]
        Base.isvarargtype(q) && (q = Base.unwrapva(q))
        qq = Base.rewrap_unionall(_upper(q), esig)
        (qq isa Type && isconcretetype(qq)) && continue
        _owns_any(definer, _owners!(Base.IdSet{Any}(), p)) && return true
    end
    return false
end

const _DECLARED_REPORTED = Set{Tuple{Module,Symbol,Int32,Symbol,Symbol}}()

# What a verdict does, by the definer's mode (traits §6.8): within passes. Under `@enforce_fully_typed` every other
# verdict refuses the method; under `@warn_not_fully_typed` it is reported. In a plain module a disjoint result is
# reported where the method's author sees it (while its package is precompiled, or at the prompt), and nothing else:
# the fully typed caller's check is the net.
function _act_on(v::DeclaredVerdict, m::Method; at_declaration::Bool = false)
    v.kind === :within && return nothing
    # (at a declaration: the owner's own methods by the stricter of the two modes; another module's method exists
    # already, and is reported, not refused)
    mode = _method_mode(m)
    if at_declaration
        F = (Base.unwrap_unionall(_positional_sig(m))::DataType).parameters[1]
        mode = _owners_method(m, _callee_object(F)) ? max(mode, _module_mode(v.entry[4]::Module)) : min(mode, 1)
    end
    if mode == 0
        v.kind === :disjoint || return nothing
        _author_sees(m) || return nothing
    end
    msg = _verdict_message(v)
    mode == 2 && throw(DeclarationError(msg))
    # once per definition: the kept forms an erasing method is made at report at the method as written
    key = (m.module, m.file, m.line, m.name, v.kind)
    key in _DECLARED_REPORTED && return nothing
    push!(_DECLARED_REPORTED, key)
    _runtime_site(() -> @warn msg maxlog = 1 _id = Symbol(msg))
    return nothing
end
# a plain module's author sees a report while the package is precompiled, or at the prompt (rule 3); in a trimmed build
# as in a session: the program's own methods (`Main`), not the methods of Base's the build's script replaces
_author_sees(m::Method) = Base.moduleroot(m.module) === Main ||
                          (ccall(:jl_generating_output, Cint, ()) == 1 && Base.JLOptions().trim == 0)

function _verdict_message(v::DeclaredVerdict)
    m = v.method
    e = v.entry
    F = (Base.unwrap_unionall(_positional_sig(m))::DataType).parameters[1]
    f = _callee_object(F)
    decl = e[3] !== :owed ? string("`", _written_decl(f, e[1], e[2]), "` (", e[4], ", ", basename(string(e[5])), ":", e[6], ")") :
           f === convert ? "`convert(T, x)`, a `T` (what a conversion means)" :
           Base.moduleroot(e[4]::Module) !== Base ? string("`", _written_decl(f, e[1], e[2]), "`, the method of ", e[4], " at its trait, which the trait's callers read (",
                                                           basename(string(e[5])), ":", e[6], ")") :
           string("`", nameof(f), "` of three or more values, that of two at a time (as its callers read `a ", nameof(f), " b ", nameof(f), " c`)")
    where_ = string(_runtime_site(_written_of_form, m)::String, " at ", m.file, ":", m.line, " (", m.module, ")")
    if v.kind === :outside
        sigs = join((string("`", _written_decl(f, d[1], d[2]), "`") for d in _entries(f)), "; ")
        return string(where_, " lies in no declared signature of `", nameof(f), "` (", sigs, "): only ",
                      _owner_name(owner(_callee_module(f))), ", its owner, adds a form of call (traits §6.8)")
    elseif v.kind === :owner
        return string(where_, " lies in ", decl, ", whose arguments are concrete where the method names its own types: ",
                      "only ", _owner_name(owner(_callee_module(f))), ", the function's owner, defines it (traits §6.8)")
    elseif v.kind === :disjoint
        return string(where_, " returns ", v.rt, ", outside ", v.declared, ", the declared result of ", decl,
                      ". Return within ", v.declared, (v.declared === Nothing ? ": end the method with `nothing`" : ""), " (traits §6.8)")
    elseif v.kind === :vacuous
        return string(where_, " only raises where its variables are opaque (its result is ", v.rt, "), by a call its package ",
                      "check finds no method for or that only raises there; where they are known it may return outside ", v.declared,
                      ", the declared result of ", decl, ": not within. Fix the call, or write the method's result (`::", v.declared,
                      "`) (traits §6.8)")
    else
        return string(where_, " infers its result as ", v.rt, ", wider than ", v.declared, ", the declared result of ", decl,
                      ". Write the method's result (`::", v.declared, "`), or fix the inference (traits §6.8)")
    end
end

# Rule 10 in the definition hook (compiler §10.1), before the method enters the table: a method of a declared function
# is checked against the entries it overlaps
function _check_declared_method(m::Method)
    msig = _positional_sig(m)
    msig === nothing && return nothing
    F = (Base.unwrap_unionall(msig)::DataType).parameters[1]
    (_has_declared(F) || _owes(F)) || return nothing
    # a plain module's method is reported only where its author sees it (`_act_on`): elsewhere nothing is inferred, so a
    # package loaded beside the library pays nothing for Base's declarations
    _method_mode(m) == 0 && !_author_sees(m) && return nothing
    es = _entries_at(F)
    # at a definition only the cheap rules run (traits §6.8)
    vs, reqs = _declared_cheap(m, es)
    for v in vs
        _act_on(v, m)
    end
    # its result: at its module's end while the module is open; else after the definition (`_rule10_after_definition`)
    isempty(reqs) || !_module_open(m.module) || _rule10_pend!(m)
    return nothing
end

# --- rule 10 at a module's end (traits §6.8) --------------------------------------------------------------------------

# the methods of declared functions defined while their module is open, judged at its end
const _RULE10_PENDING = IdDict{Module,Vector{Method}}()
# a function's type => the methods (of ended modules) whose judgement rested on it: a method added to it after their
# module's end judges them again
const _RULE10_REACH = IdDict{Any,Vector{Method}}()
# whether the module's `module … end` is still being evaluated (the runtime's `jl_module_being_defined`)
_module_open(M::Module) = ccall(:jl_module_being_defined, Cint, (Any,), M) != 0
# the rule 10 state's lock: definitions from two tasks are legal (the review of FT-S1, §5)
const _RULE10_LOCK = ReentrantLock()
function _rule10_pend!(m::Method)
    lock(_RULE10_LOCK)
    try
        v = get(_RULE10_PENDING, m.module, nothing)
        if v === nothing
            v = Method[]
            _RULE10_PENDING[m.module] = v
        end
        for x in v
            x === m && return nothing
        end
        push!(v, m)
    finally
        unlock(_RULE10_LOCK)
    end
    return nothing
end
# a method still in the table (not replaced by a redefinition, nor deleted)
function _method_in_table(m::Method, world::UInt = Base.get_world_counter())
    ms = try Base._methods_by_ftype(m.sig, -1, world) catch; return false end
    return ms isa Vector && any(x -> (x::Core.MethodMatch).method === m, ms)
end
# the result meetings of methods against their functions' current declarations
function _result_requests(ms::Vector{Method})
    reqs = Tuple{Method,Core.SimpleVector,Any}[]
    for m in ms
        msig = _positional_sig(m)
        msig === nothing && continue
        F = (Base.unwrap_unionall(msig)::DataType).parameters[1]
        (_has_declared(F) || _owes(F)) || continue
        _, rs = _declared_cheap(m, _entries_at(F))
        for (e, s) in rs
            msig <: (e::Core.SimpleVector)[1] || !_served_by_another(m, s, Base.get_world_counter()) || continue
            push!(reqs, (m, e, s))
        end
    end
    return reqs
end
# whether all of a part of a method's signature is another method's to serve: `value(x::Real)` at the `Measurement` that has a method of its own
_served_by_another(m::Method, @nospecialize(s), world::UInt) = (mm = CC._findsup(s, nothing, world)[1]; mm !== nothing && mm.method !== m)
# the pending methods of a module that ends, still in the table
function _take_pending!(M::Module)
    lock(_RULE10_LOCK)
    ms = try pop!(_RULE10_PENDING, M, Method[]) finally unlock(_RULE10_LOCK) end
    world = Base.get_world_counter()
    return Method[m for m in ms if _method_in_table(m, world)]
end

"""
Rule 10 at a module's end (traits §6.8), for a module in no fully typed mode (in a fully typed module the package check
judges them, `check_fully_typed(M; rule10)`): the results of the methods of declared functions defined while it was
open, in the world of its end; each verdict acted on by the method's mode.
"""
function _rule10_at_end(M::Module)
    ms = _take_pending!(M)
    isempty(ms) && return nothing
    reqs = _result_requests(ms)
    isempty(reqs) && return nothing
    for v in _judge_plain(reqs)
        _act_on(v, v.method)
    end
    return nothing
end
# The methods of a plain module. What a method owes by its function's meaning (`convert`, `+`, `*`) is judged once, by its own definition: a later
# method elsewhere judges none of them again. One that only raises at a stand-in, `S{V}(V(n))`, is plain Julia's idiom and no wrong result.
function _judge_plain(reqs; world::UInt = Base.get_world_counter())
    owed = filter(r -> r[2][3] === :owed, reqs)
    vs = _judge_results(filter(r -> r[2][3] !== :owed, reqs); world, reach = _RULE10_REACH)
    return append!(vs, filter(v -> v.kind !== :vacuous, _judge_results(owed; world)))
end

# the key a later method's function is noted under in the reach (`_reach_key` without the owner's filter)
function _reach_lookup_key(@nospecialize(F))
    F = Base.unwrap_unionall(F)
    F isa DataType || return nothing
    if F.name === Type.body.name
        X = Base.unwrap_unionall(F.parameters[1])
        return X isa DataType ? X.name : nothing
    end
    return F
end
function _function_type_of(m::Method)
    msig = _positional_sig(m)
    msig === nothing && return nothing
    u = Base.unwrap_unionall(msig)
    (u isa DataType && !isempty(u.parameters)) || return nothing
    return u.parameters[1]
end

# whether a definition asks rule 10 after it: a method of a declared function whose result is judged now
# (`_judged_after`), or of a function a judged method's result rested on
_judged_after(m::Method, @nospecialize(F)) = !_module_open(m.module) && (_has_declared(F) || _owes(F)) && (_method_mode(m) != 0 || _author_sees(m))
function _rule10_after_needed(m::Method)
    F = _function_type_of(m)
    F isa DataType || return false
    _judged_after(m, F) && return true
    key = _reach_lookup_key(F)
    return (key !== nothing && haskey(_RULE10_REACH, key)) || haskey(_RULE10_REACH, :any)
end

"""
Rule 10 after a definition (traits §6.8): where the method's module has ended or never ends (`Main`), its result judged
now, with the method in the table (under `@enforce_fully_typed` a verdict that is not within refuses it, and it goes);
and, wherever it is defined, every method whose verdict rested on the function it adds a method to, judged again. A
method of the same module that fails is the owner's edit: refused in enforce mode. Another module's method is never
deleted: the newcomer is refused where it is in `@enforce_fully_typed`, else reported to its module, naming both
methods (as the second net reports, traits §14.4).
"""
function _rule10_after_definition(m::Method)
    F = _function_type_of(m)
    F isa DataType || return nothing
    world = Base.get_world_counter()
    refuse(msg) = (ccall(:jl_generating_output, Cint, ()) == 0 && Base.delete_method(m); throw(DeclarationError(msg)))
    if _judged_after(m, F)
        reqs = _result_requests(Method[m])
        if !isempty(reqs)
            for v in (_method_mode(m) == 0 ? _judge_plain(reqs; world) : _judge_results(reqs; world, reach = _RULE10_REACH))
                v.kind === :within && continue
                _method_mode(m) == 2 && refuse(_verdict_message(v))
                _act_on(v, m)
            end
        end
    end
    key = _reach_lookup_key(F)
    again = Method[]
    for k in (key, :any)
        k === nothing && continue
        for x in get(_RULE10_REACH, k, Method[])
            (x === m || any(y -> y === x, again)) && continue
            _method_in_table(x, world) && push!(again, x)
        end
    end
    isempty(again) && return nothing
    for v in _judge_results(_result_requests(again); world, reach = _RULE10_REACH)
        v.kind === :within && continue
        x = v.method
        if x.module === m.module
            _method_mode(x) == 2 && refuse(string(_verdict_message(v), "; since the method ", m, " at ", m.file, ":", m.line))
            _act_on(v, x)
        else
            msg = string("the method ", m, " at ", m.file, ":", m.line, " (", m.module, "), defined after the end of ", x.module,
                         ", changes what ", x.module, "'s method runs: ", _verdict_message(v), ". ", m.module,
                         " answers for it, not ", x.module, " (traits §6.8, §14.4)")
            _method_mode(m) == 2 && throw(DeclarationError(msg))
            _runtime_site(() -> @warn msg maxlog = 1 _id = Symbol(msg))
        end
    end
    return nothing
end

# --- a result written on a definition with default arguments or keywords -----------------------------------------------

# Such a definition makes several methods, and the result written is kept on the one that holds the body: the method with every argument or,
# with keywords, a function `#f#n` of the keywords and the arguments. The code of the others ends in a call of it. This is the method of the
# same definition that `m`'s code calls; `nothing` where `m` holds its body.
function _defined_by(m::Method)
    isdefined(m, :source) || return nothing
    code = (Base.uncompressed_ast(m)::Core.CodeInfo).code
    x = length(code) >= 2 ? code[end-1] : nothing
    x isa Expr && x.head === :call || return nothing
    function value(@nospecialize(f))
        f isa Core.SSAValue && (f = code[f.id])
        f isa GlobalRef && isdefinedglobal(f.mod, f.name) && (f = getglobal(f.mod, f.name))
        return f isa QuoteNode ? f.value : f
    end
    f = value(x.args[1])
    f === Core._apply_iterate && (f = value(x.args[3]))      # (a vararg passed on)
    if f == Core.SlotNumber(1) || f == Core.Argument(1)      # (a default argument's: it calls its own function at more arguments)
        n = Int(m.nargs)
        F = (Base.unwrap_unionall(m.sig)::DataType).parameters[1]
        for x in _methods_of_type(Base.rewrap_unionall(F, m.sig))
            (x.file === m.file && x.line == m.line && x.module === m.module && x.nargs > n) || continue
            ps = (Base.unwrap_unionall(x.sig)::DataType).parameters
            Base.rewrap_unionall(Tuple{ps[1:n]...}, x.sig) == m.sig && return x
        end
        return nothing
    end
    (f isa Function && count(==('#'), string(typeof(f).name.name)) >= 2) || return nothing      # (a name lowering made)
    ms = filter(x -> !_is_forwarder(x), collect(Method, methods(f)))
    return length(ms) == 1 ? ms[1] : nothing
end
_methods_of_type(@nospecialize(F)) =
    Method[(x::Core.MethodMatch).method for x in something(Base._methods_by_ftype(Tuple{F, Vararg{Any}}, -1, Base.get_world_counter()), Any[])]

# The result written on `m`'s definition and the types of its keywords, `NamedTuple{names, Tuple{types…}}`, in `m`'s variables; `nothing`
# where none is written, or it names a variable `m`'s arguments leave open
function _stated(m::Method)
    isdefined(m, :declared_result) && (rt = m.declared_result; rt isa Type || rt isa TypeVar) && return (rt, nothing)
    b = _defined_by(m)
    b === nothing && return nothing
    r = _stated(b)
    r === nothing && return nothing
    rt, kw = r
    ps = (Base.unwrap_unionall(b.sig)::DataType).parameters
    if ps[1] !== (Base.unwrap_unionall(m.sig)::DataType).parameters[1]      # (`#f#n(keywords…, f, arguments…)`)
        n = Int(b.nargs) - 1 - Int(m.nargs)
        names = Base.method_argnames(b)[2:1+n]
        rest = n > 0 && (P = Base.unwrap_unionall(ps[1+n]); P isa DataType && P.name === Base.unwrap_unionall(Base.Pairs).name)      # `k...`: any name
        kw = n == 0 || rest ? nothing : NamedTuple{(names...,), Tuple{ps[2:1+n]...}}
    end
    b.sig isa UnionAll || return (rt, kw)
    from, to = _vars_of(b.sig), _vars_of(m.sig)
    at = Any[(i = findfirst(w -> w.name === v.name, to); i === nothing ? v : to[i]) for v in from]
    in_ms(@nospecialize(t)) = GC.@preserve at ccall(:jl_instantiate_type_in_env, Any, (Any, Any, Ptr{Any}), t, b.sig, at)
    open(@nospecialize(t)) = any(v -> !any(w -> w === v, to), _free_vars(t))
    rt = in_ms(rt)
    open(rt) && return nothing
    kw === nothing || (kw = in_ms(kw); open(kw) && (kw = nothing))
    return (rt, kw)
end
function _vars_of(@nospecialize(sig))
    vs = TypeVar[]
    while sig isa UnionAll
        push!(vs, sig.var)
        sig = sig.body
    end
    return vs
end

# The implicit form (rule 5): in a module in a fully typed mode, a method of the module's own exported or `public`
# function written with its result declares its signature, where no declared signature contains it
function _implicit_declaration!(m::Method)
    _method_mode(m) == 0 && return nothing
    u = Base.unwrap_unionall(m.sig)
    (u isa DataType && !isempty(u.parameters)) || return nothing
    F = u.parameters[1]
    f = _callee_object(F)
    (f isa Union{Function,Type} && _callee_module(f) === m.module) || return nothing      # (a callable value has no name to be public by)
    f isa Type && !(Base.unwrap_unionall(f) isa DataType) && return nothing      # a union has no name to be public by
    nm = nameof(f)
    Base.ispublic(m.module, nm) || return nothing
    for e in _entries(f)
        m.sig <: (e::Core.SimpleVector)[1] && return nothing
    end
    r = _stated(m)
    r === nothing && return nothing
    rt, kw = r
    # rule 6 at the definition, a cheap rule (traits §14.2, §14.3): a declared type is built from concrete types, traits,
    # types with a contract and variables; in `@enforce_fully_typed` the method does not exist, in warn mode the module's
    # report names it
    bad = _signature_not_rule6(m.sig)
    (rt isa TypeVar || is_declared_type(rt)) || push!(bad, string("the result ", rt))
    if !isempty(bad)
        if _method_mode(m) == 2
            ccall(:jl_generating_output, Cint, ()) == 0 && Base.delete_method(m)
            throw(DeclarationError(string(_callform(m.sig), "::", rt, " at ", m.file, ":", m.line, " in `@enforce_fully_typed`: ",
                "its declared signature is not built from concrete types, traits, types with a contract and `where` ",
                "variables (rule 6): ", join(bad, "; "))))
        end
        return nothing
    end
    _check_nesting(f, m.sig, rt, kw)
    ccall(:jl_declare_signature, Cvoid, (Any, Any), f, Core.svec(m.sig, rt, kw, m.module, m.file, Int(m.line)))
    _note_declared!(f)
    return nothing
end

# At a module's end (compiler §10.1): the implicit declarations of the methods defined before their function was
# declared `public` or exported
function _end_implicit_declarations(mod::Module)
    _module_mode(mod) == 0 && return nothing
    for name in names(mod)
        isdefined(mod, name) || continue
        f = try getglobal(mod, name) catch; continue end
        (f isa Function && typeof(f).name.module === mod) || continue
        for m in methods(f)
            m = m::Method
            m.module === mod && _implicit_declaration!(m)
        end
    end
    return nothing
end

# --- the session's list of declared functions, the report, the hint -----------------------------------------------

# the functions declared in this session; an image's are found by a walk over the methods (`_declared_functions`)
const _DECLARED_HERE = IdDict{Any,Nothing}()
_note_declared!(@nospecialize(f)) = (_DECLARED_HERE[f] = nothing; nothing)

"""
Every function with declared signatures: those of this session, and those an image declared, by a walk of the methods.
The list a walk finds is kept while it holds: a declaration is made by `@declare` (this session's list grows) or comes
with an image's methods (a new world), so the walk runs again only in a new world or after a `@declare`. A member's
check at a set whose contract is the declared signatures that name it reads it at each first use (traits §10.4). The
list is shared: callers do not change it.
"""
function _declared_functions()
    w = Base.get_world_counter()
    lock(_DECLARED_FNS_LOCK)
    try
        c = _DECLARED_FNS[]
        if c !== nothing
            c = c::Tuple{UInt,Int,Vector{Any}}
            (c[1] == w && c[2] == length(_DECLARED_HERE)) && return c[3]
        end
        seen = IdDict{Any,Nothing}()
        for f in keys(_DECLARED_HERE)
            seen[f] = nothing
        end
        Base.visit(Core.methodtable) do m
            m isa Method || return
            u = Base.unwrap_unionall(m.sig)
            (u isa DataType && !isempty(u.parameters)) || return
            F = u.parameters[1]
            (_callee_object(F) !== nothing && _has_declared(F)) || return
            seen[_callee_object(F)] = nothing
        end
        out = collect(Any, keys(seen))
        _DECLARED_FNS[] = (w, length(_DECLARED_HERE), out)
        return out
    finally
        unlock(_DECLARED_FNS_LOCK)
    end
end
const _DECLARED_FNS = Ref{Any}(nothing)
const _DECLARED_FNS_LOCK = ReentrantLock()

"""
    DeclaredReport

What [`check_declared`](@ref) returns: the module, the count of its methods within every declared signature they
fall under, and the verdicts that are not (`faults`), each a `DeclaredVerdict`.
"""
struct DeclaredReport
    mod::Module
    within::Int
    faults::Vector{DeclaredVerdict}
end
function Base.show(io::IO, ::MIME"text/plain", r::DeclaredReport)
    print(io, "check_declared(", r.mod, "): ", r.within, " method", r.within == 1 ? "" : "s", " within their declared signatures, ",
          length(r.faults), " not")
    for v in r.faults
        print(io, "\n  - ", v.kind, ": ", _verdict_message(v))
    end
end

"""
    check_declared(M::Module) -> DeclaredReport

Every method `M` (and its submodules) defines of a declared function, against the declared signatures it falls under
(traits §6.8): within, wider, disjoint, outside every declared signature, or at a position only the function's owner
fills. For any module, a plain one too: what a plain package's author sees where the library is loaded while the
package is precompiled, and what the definition hook refuses or reports in a fully typed module.
"""
function check_declared(M::Module)
    within = 0
    faults = DeclaredVerdict[]
    # every method's cheap verdicts, then all results in one judgement (one package check where results name variables)
    ms = Method[]
    vbym = IdDict{Method,Vector{DeclaredVerdict}}()
    reqs = Tuple{Method,Core.SimpleVector,Any}[]
    for f in Any[_declared_functions()..., +, *]
        es = _entries(f)
        for m in methods(f)
            m = m::Method
            (m.module === M || _within_module(m.module, M)) || continue
            vs, rs = _declared_cheap(m, es)
            push!(ms, m); vbym[m] = vs
            for (e, s) in rs
                push!(reqs, (m, e, s))
            end
        end
    end
    for v in _runtime_site(_judge_results, reqs)::Vector{DeclaredVerdict}
        push!(vbym[v.method], v)
    end
    for m in ms
            # the declarations' own methods: those whose signature is an entry (the implicit form) are their declaration
            vs = vbym[m]
            bad = false
            for v in vs
                v.kind === :within && continue
                bad = true
                # once per definition: an erasing method's kept forms are one method as written
                any(u -> u.kind === v.kind && u.method.file === m.file && u.method.line == m.line &&
                         u.method.name === m.name && u.method.module === m.module, faults) || push!(faults, v)
            end
            bad || (within += 1)
    end
    return DeclaredReport(M, within, faults)
end
function _within_module(m::Module, M::Module)
    while true
        m === M && return true
        p = parentmodule(m)
        p === m && return false
        m = p
    end
end

"""
The hint where a declared result fails its check (traits §6.5, §11.4): Base's message names the call, the method and
the declaration; the hint gives the fix.
"""
function _declared_result_hint(io::IO, ex::TypeError)
    ex.func === :declared || return nothing
    T = ex.expected
    print(io, "\n  The method breaks the declaration: fully typed code took its result from the declared signature. ",
          "Return within ", T, T === Nothing ? " (end the method with `nothing`)" : "",
          ", or write the method's result; `check_declared(M)` lists the methods of a module that break a declaration.")
    return nothing
end

# --- Base's sets whose contract is the declared signatures that name them (traits §10.4) --------------------------

"""
Whether `X` is one of Base's sets whose contract is the declared signatures that name it (`Base.Equatable`,
`Base.BoolLike`): a set of Base's with no contract of the library's (traits §10.4).
"""
function _is_declared_set(@nospecialize(X))
    istrait(X) || return false
    b = Base.unwrap_unionall(X)
    return b isa DataType && b.name.module === Base && b.name !== Base.unwrap_unionall(Core.Callable).name &&
           contract(X) === nothing
end

# whether the type `T` names the set `X`'s TypeName at any depth (a `where` variable's bound included)
function _names_set(@nospecialize(T), tn::Core.TypeName)
    T isa TypeVar && return _names_set(T.ub, tn) || _names_set(T.lb, tn)
    T isa UnionAll && return _names_set(T.var, tn) || _names_set(T.body, tn)
    T isa Union && return _names_set(T.a, tn) || _names_set(T.b, tn)
    T isa DataType || return false
    T.name === tn && return true
    return any(p -> _names_set(p, tn), T.parameters)
end

# `T` with the set `X` (a `where` variable's bound, an argument's type) replaced by the member `M`
function _member_for_set(@nospecialize(T), tn::Core.TypeName, @nospecialize(M))
    T isa TypeVar && return T
    if T isa UnionAll
        v = T.var
        if v.ub === M || (v.ub isa DataType && (v.ub::DataType).name === tn)
            # a variable bounded by the set, or by a variable that is (read before it, at the member): at the member, the
            # member itself
            # (substituted without the bound's check: the member is not one yet)
            body = ccall(:jl_instantiate_type_in_env, Any, (Any, Any, Ptr{Any}), T.body, T, Ref{Any}(M))
            return _member_for_set(body, tn, M)
        end
        return UnionAll(v, _member_for_set(T.body, tn, M))
    end
    T isa DataType || return T
    T.name === tn && return M
    isempty(T.parameters) && return T
    return T.name.wrapper{Any[_member_for_set(p, tn, M) for p in T.parameters]...}
end

"""
    _implement_declared_set!(mod, X, member)

`@implement Base.Equatable T` (traits §10.4): `member` joins `X`, one of Base's sets whose contract is the declared
signatures that name it. Its owner or the set's declares it (as any membership, traits §12.2), checked by
`_declared_set_problems`; otherwise `ImplementError`, naming the method.
"""
function _implement_declared_set!(mod::Module, @nospecialize(X), @nospecialize(member))
    _check_membership_owner(mod, X, member)
    problems = _declared_set_problems(X, member)
    isempty(problems) || throw(ImplementError(X, member, problems))
    _declare_checked!(member, X, mod, nothing, :self)
    return nothing
end

"""
    _declared_set_problems(X, member) -> Vector{String}

The check of `member` at `X`, one of Base's sets whose contract is the declared signatures that name it (traits
§10.4), as a membership's check verifies a contract's results (traits §5.10): at each declared signature that names
`X`, the call at the member in each such position infers within the declared result (`==(::T, ::T)` a `Bool` for
`Equatable`). The problems found, each naming the method. The same check at a declaration (`@implement`), at a
family's member at its first use (Base's `Rational{S}` at `Equatable`) and at a member of a trait under `X`
(`IntegerLike <: Equatable`, traits §4.5). A family itself has nothing to check here: each of its members is checked
at its first use.
"""
function _declared_set_problems(@nospecialize(X), @nospecialize(member))
    tn = (Base.unwrap_unionall(X)::DataType).name
    problems = String[]
    world = Base.get_world_counter()
    for f in _declared_functions()
        for e in _entries(f)
            e = e::Core.SimpleVector
            _names_set(e[1], tn) || continue
            sig = _member_for_set(e[1], tn, member)
            sig isa DataType || continue          # a member that is a family: checked at its instances' first use
            args = Tuple{(sig::DataType).parameters[2:end]...}
            rt = Base.infer_return_type(f, args; world)
            declared = e[2] isa TypeVar ? Any : e[2]
            if !(rt <: declared)
                m = try which(f, args) catch; nothing end
                push!(problems, string("`", nameof(f), "` at ", args, " infers ", rt, ", outside ", declared,
                    ", the declared result of `", _written_decl(f, e[1], e[2]), "`",
                    m === nothing ? "" : string(" (", m.module, ", ", basename(string(m.file)), ":", m.line, ")")))
            end
        end
    end
    return problems
end

# The sets of Base's whose contract is the declared signatures that name them among the supertraits of the trait
# instance `inst` (traits §4.5): `Equatable` under `IntegerLike` and `FloatLike`. Each once, by its TypeName.
function _declared_supersets(@nospecialize(inst))
    out = Any[]
    for (c, env) in _contracts_of(inst)
        length(env) == length(c.params) || continue
        for s in c.supers
            D = try _eval_in(c, s, env, nothing) catch; nothing end
            D isa Type || continue
            _is_declared_set(D) || continue
            Db = bare(D)
            _in_by_identity(Db, out) || push!(out, Db)
        end
    end
    return out
end

# The method as written, where `m` is a kept form an erasing method is made at (traits §7.4): each argument at a kept
# form printed at its trait, and the form named ("where compiled for `f`", "where `f` is boxed or compiled")
function _written_of_form(m::Method)
    sig = Base.unwrap_unionall(m.sig)
    sig isa DataType || return _written_method(m)
    traits = Dict{Int,Any}(); forms = String[]
    for k in 2:length(sig.parameters)
        p = _upper(sig.parameters[k])
        u = p isa Union ? Base.uniontypes(p) : Any[p]
        X = nothing
        for q in u
            q = Base.unwrap_unionall(_upper(q))
            (q isa DataType && q.name in _KEPT_NAMES && !isempty(q.parameters)) || (X = nothing; break)
            a = q.parameters[1]
            X = a isa TypeVar ? a.ub : a       # (as written: `d::X` of `Dynamic{Y}` with `Y<:X`)
        end
        X === nothing && continue
        traits[k] = X
        push!(forms, string(length(u)))
    end
    isempty(traits) && return _written_method(m)
    parts = _runtime_site(Base.arg_decl_parts, m)
    decls = (parts[2]::Vector{Tuple{String,String}})[2:end]
    gen(n) = startswith(n, "var\"#") || startswith(n, "#")
    args = [(gen(d[1]) ? "" : d[1], haskey(traits, k + 1) ? string(traits[k + 1]) : d[2]) for (k, d) in enumerate(decls)]
    argname(k) = (k - 1 <= length(args) && !isempty(args[k - 1][1])) ? string("`", args[k - 1][1], "`") : string("argument ", k - 1)
    vars = String[]
    for v in parts[1]::Vector{Any}
        v isa TypeVar || continue
        any(X -> occursin(string(v.name), string(X)), values(traits)) || any(d -> occursin(string(v.name), d[2]), args) || continue
        push!(vars, string(v.name))
    end
    wh = isempty(vars) ? "" : " where " * (length(vars) == 1 ? vars[1] : "{" * join(vars, ", ") * "}")
    fs = [string(forms[i] == "1" ? "where compiled for " : "where ", argname(k), forms[i] == "1" ? "" : " is boxed or compiled")
          for (i, k) in enumerate(sort!(collect(keys(traits))))]
    return string(m.name, "(", _written_args(args), ")", wh, " (", join(fs, ", "), ")")
end
