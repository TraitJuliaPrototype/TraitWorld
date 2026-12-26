# Ownership and pirates (traits §12.1, §12.2; lowering §11).
#
# A package owns the functions and types it defines, traits included. Julia (Core, Base, the standard
# libraries) is one owner. A package extension counts as its parent. At the prompt, `Main` is one
# owner and each module defined directly under `Main` is an owner of its own. A membership is declared
# by the trait's owner or the type's owner; a pirate is a method of a function the definer does not
# own, for types it does not own.

"A membership or a method by a package that owns none of what it names (traits §11.3)."
struct OwnershipError <: Exception
    msg::String
end
Base.showerror(io::IO, e::OwnershipError) = print(io, "OwnershipError: ", e.msg)

const _STDLIBS = Ref{Union{Nothing,Set{Symbol}}}(nothing)
function _stdlib_names()
    s = _STDLIBS[]
    s === nothing || return s
    s = Set{Symbol}(Symbol.(readdir(Sys.STDLIB)))
    _STDLIBS[] = s
    return s
end

const _EXT_PARENTS = IdDict{Module,Module}()
const _EXT_TRIGGERS = IdDict{Module,Vector{String}}()
const _NOT_EXTENSIONS = Set{Module}()

# an extension's parent and triggers: from Base's record of primed extensions, or from its source file,
# which lies in the parent's `ext/` directory, whose Project.toml names it and its triggers
function _extension_parent(r::Module)
    p = get(_EXT_PARENTS, r, nothing)
    p === nothing || return p
    r in _NOT_EXTENSIONS && return nothing
    v = get(Base.EXT_PRIMED, Base.PkgId(r), nothing)       # extension => [parent, triggers...]
    if v !== nothing
        parent = get(Base.loaded_modules, first(v), nothing)
        if parent !== nothing
            _EXT_PARENTS[r] = parent
            _EXT_TRIGGERS[r] = String[q.name for q in v[2:end]]
            return parent
        end
    end
    o = get(Base.pkgorigins, Base.PkgId(r), nothing)
    if o !== nothing && o.path !== nothing && _note_extension!(r, o.path)
        return _EXT_PARENTS[r]
    end
    haskey(Base.loaded_modules, Base.PkgId(r)) && push!(_NOT_EXTENSIONS, r)
    return nothing
end

function _note_extension!(r::Module, f::AbstractString)
    d = dirname(f)
    basename(d) == "ext" || (d = dirname(d); basename(d) == "ext") || return false
    proj = joinpath(dirname(d), "Project.toml")
    isfile(proj) || return false
    toml = _runtime_site(Base.parsed_toml, proj)      # Base's TOML reader: values of any type (W-167)
    exts = get(toml, "extensions", nothing)
    exts isa AbstractDict || return false
    trig = get(exts, String(nameof(r)), nothing)
    trig === nothing && return false
    parent = nothing
    for (k, m) in Base.loaded_modules
        k.name == toml["name"] && (parent = m)
    end
    parent === nothing && return false
    _EXT_PARENTS[r] = parent
    # the triggers as strings, checked one by one: a TOML value is untyped, and a store built from it
    # needed `convert(Vector{String}, ::Any)`, which any package's new `print` method for its strings
    # invalidated, and with it the load hooks that reach this function (E-295)
    names = String[]
    if trig isa String
        push!(names, trig)
    elseif trig isa AbstractVector
        for t in trig
            t isa String && push!(names, t)
        end
    end
    _EXT_TRIGGERS[r] = names
    return true
end

"""
    owner(m::Module)

`:Julia` for Core, Base, the compiler and the standard libraries; otherwise the package's root module,
a package extension's parent's owner; a module defined directly under `Main` is its own owner, and
`Main` is the session's (traits §12.1).
"""
function owner(m::Module)
    r = Base.moduleroot(m)
    if r === Main && m !== Main
        while parentmodule(m) !== Main
            m = parentmodule(m)
        end
        return m
    end
    (r === Base || r === Core || r === Base.Compiler) && return :Julia
    nameof(r) in _stdlib_names() && return :Julia
    p = _extension_parent(r)
    return p === nothing ? r : owner(p)
end

"""
    @joint_owners P1 P2 …

At the top level of a package's own module: the packages named own its functions and types with it
(traits §12.1). Not symmetric, not transitive.
"""
macro joint_owners(names...)
    (!isempty(names) && all(n -> n isa Symbol, names)) ||
        error("@joint_owners: name the packages, as in `@joint_owners DiffEqBase OrdinaryDiffEqCore`")
    owner(__module__) === __module__ ||
        error("@joint_owners: only a package's own module declares its joint owners, not $(__module__)")
    return esc(:(const __tw_joint_owners__ = $(Tuple(names))))
end

_joint_names(@nospecialize(o)) =
    o isa Module && isdefined(o, :__tw_joint_owners__) ? getfield(o, :__tw_joint_owners__)::Tuple : ()

"Whether `definer` owns what the owner `o` owns: it is `o`, or a joint owner `o` names."
owns(@nospecialize(definer), @nospecialize(o)) =
    definer === o || (definer isa Module && nameof(definer) in _joint_names(o))

# a type value, `Type{S}` with `S` given, is owned as `S` is (traits §3.1): the package that defines a cell type declares
# its type value a member of a trait over type values (`@implement CellType Type{MyCell}`)
function _type_owner(@nospecialize(T))
    S = Base.unwrap_unionall(T)
    S isa DataType || return nothing
    if S.name === (Base.unwrap_unionall(Type)::DataType).name && length(S.parameters) == 1 && S.parameters[1] isa Type
        return _type_owner(S.parameters[1])
    end
    return owner(S.name.module)
end

# (`tuples` false: a tuple type is Julia's alone, whatever it holds, at an argument that a declaration counts)
function _owners!(acc::Base.IdSet{Any}, @nospecialize(T), tuples::Bool = true)
    if T isa Union
        _owners!(acc, T.a, tuples); _owners!(acc, T.b, tuples)
    elseif T isa UnionAll
        _owners!(acc, T.var.ub, tuples); _owners!(acc, T.body, tuples)
    elseif T isa Core.TypeofVararg
        isdefined(T, :T) && _owners!(acc, T.T, tuples)
    elseif T isa DataType
        push!(acc, owner(T.name.module))
        !tuples && T <: Tuple && return acc
        for p in T.parameters
            # a value as a type parameter belongs to its type's owner
            _owners!(acc, p isa Type || p isa TypeVar || p isa Core.TypeofVararg ? p : typeof(p), tuples)
        end
    elseif T isa TypeVar
        _owners!(acc, T.ub, tuples)  # a lower bound restricts nothing: `x::T where T >: Mine` applies to Any
    end
    return acc
end

"""
Who may define a method at a signature (traits §12.2; compiler §1.2): the owners of every function and type it names;
where the function's owner declared which arguments count (`@owner_only`), the function's owner and those of the types
at these arguments, a tuple type at one Julia's alone. Of an owner-only function, its owner alone.
"""
function sig_owners(@nospecialize(sig))
    F = _declared_ftype(sig)
    F === nothing && return _owners!(Base.IdSet{Any}(), sig)
    s = Base.IdSet{Any}()
    push!(s, owner(_owner_only_binding(F)[1]))
    for p in _counted_arguments(sig, F)
        _owners!(s, p, false)
    end
    return s
end

# The owner of the function of a signature where the function's owner declared which arguments count (or closed it to
# all others: by `@owner_only`, or by its module's `owner_only` option, a trait module's default, unless exported or
# public), else `nothing`. The compiler's answer, which inference reads (compiler §1.2).
function _owner_only_owner(@nospecialize(sig))
    F = _declared_ftype(sig)
    return F === nothing ? nothing : owner(_owner_only_binding(F)[1])
end
# the arguments of a signature that count by the declaration of its function `F`
function _counted_arguments(@nospecialize(sig), @nospecialize(F))
    mask = CC.owner_arguments(F)
    ps = (Base.unwrap_unionall(sig)::DataType).parameters
    k = _upper(ps[1]) === typeof(Core.kwcall) ? 3 : 1
    out = Any[]
    mask == 0 && return out
    for i in k+1:length(ps)
        p = ps[i]
        # (a tail stands at its place and every later one: it counts where all of these do)
        n = i - k
        tail = p isa Core.TypeofVararg
        (tail ? all(j -> CC.argument_counts(mask, j), n:max(n, 8)) : CC.argument_counts(mask, n)) && push!(out, p)
    end
    return out
end
# the module and the binding's name of such a function's type: of a constructor `Type{T}`, `T`'s (facts §3)
function _owner_only_binding(F::DataType)
    if F <: Type && F !== Union{}
        tn = (Base.unwrap_unionall(F.parameters[1])::DataType).name
        return tn.module, tn.name
    end
    return F.name.module, F.name.singletonname
end
# the type of the function of a signature where its owner declared which arguments count, else `nothing`
function _declared_ftype(@nospecialize(sig))
    b = Base.unwrap_unionall(sig)
    b isa DataType && b <: Tuple && !isempty(b.parameters) || return nothing
    F = b.parameters[1]
    F = _upper(F)
    if F === typeof(Core.kwcall) && length(b.parameters) >= 3
        F = _upper(b.parameters[3])
    end
    F isa Type || return nothing
    F = Base.unwrap_unionall(F)
    (F isa DataType && CC.owner_arguments(F) != -1) || return nothing
    return F
end

# What a message says of another owner's method where the function's owner declared whose methods it takes (traits §11.3,
# §12.2): the function, its owner, and who adds its methods, whatever other types they are for
function _owner_only_what(@nospecialize(sig))
    F = _declared_ftype(sig)::DataType
    mod, bname = _owner_only_binding(F)
    ctor = F <: Type
    name = ctor ? bname : isdefined(F, :instance) ? nameof(F.instance) : F.name.name
    o = _owner_name(owner(mod))
    mask = CC.owner_arguments(F)
    mask == 0 || return "a method of `$name` is its author's own only by a type at $(_counted_text(mask)), as $o declares" *
        (_names_tuple(sig, F) ? " (a tuple type there is Julia's, whatever it holds)" : "")
    # an operation is owner-only only where its module closes it (traits §12.2)
    X = !ctor && _declared_owner_only(mod, bname) ? _operation_of(F) : nothing
    X === nothing || return "`$name` is an operation of $X that $mod declares `@owner_only`: only $o adds methods to it, whatever types they are for"
    why = _declared_owner_only(mod, bname) ? "declared `@owner_only`" : "neither exported nor declared `public`"
    ctor && return "`$name` is a type of $mod ($why), so its constructor is owner-only: only $o adds constructor methods to it"
    return "`$name` is an owner-only function of $mod ($why): only $o adds methods to it, whatever types they are for"
end
# and who may declare the method: what the owner writes to let others extend the function, or what the definer
# writes instead
function _owner_only_fix(@nospecialize(sig), @nospecialize(definer))
    F = _declared_ftype(sig)::DataType
    if CC.owner_arguments(F) != 0
        s = F <: Type || !isdefined(F, :instance) ? nothing : F.instance
        s in (setindex!, setproperty!, push!, pushfirst!, insert!, append!) &&
            return "The owner of a value's type says how it is stored: a method of `convert` for the type it is stored as, " *
                "or store what the container holds. Otherwise define a function of your own"
        return "Otherwise define a function of your own"
    end
    mod, bname = _owner_only_binding(F)
    name = F <: Type ? bname : isdefined(F, :instance) ? nameof(F.instance) : F.name.name
    o = _owner_name(owner(mod))
    let_ = _declared_owner_only(mod, bname) ? "$mod does not declare it `@owner_only`" : "$mod declares it `public` or exports it"
    who = string(mod) == o ? "" : "$o "
    return "To let other modules add methods, $let_, or $(who)names $(_owner_name(definer)) a joint owner " *
        "(`@joint_owners`). Otherwise define a function of your own"
end
# the arguments that count, in words
function _counted_text(mask::Integer)
    ws = ("first", "second", "third", "fourth", "fifth", "sixth", "seventh")
    all(i -> CC.argument_counts(Cint(mask), i), 1:8) && return "one of its arguments"
    ns = String[ws[i] for i in 1:7 if CC.argument_counts(Cint(mask), i)]
    CC.argument_counts(Cint(mask), 8) && push!(ns, "eighth or a later")
    return "its " * join(ns, ", ", " or ") * " argument"
end
_names_tuple(@nospecialize(sig), @nospecialize(F)) =
    any(p -> (u = Base.unwrap_unionall(_upper(Base.unwrapva(p))); u isa DataType && u <: Tuple), _counted_arguments(sig, F))
function _owner_list(s::Base.IdSet{Any})
    names = String[]
    for o in s
        push!(names, _owner_name(o))
    end
    return join(sort!(names), ", ")
end
# What a message says of a classic pirate (traits §11.3, §12.2): the owners of the function and of the types it
# names, and who may declare the method
function _classic_pirate_text(@nospecialize(sig), @nospecialize(definer))
    u = Base.unwrap_unionall(sig)
    fo, to = Base.IdSet{Any}(), Base.IdSet{Any}()
    if u isa DataType && u <: Tuple && !isempty(u.parameters)
        _owners!(fo, u.parameters[1])
        for p in u.parameters[2:end]
            _owners!(to, p)
        end
    end
    return "$(_owner_name(definer)) owns neither the function (owned by $(_owner_list(fo))) nor a type in each of its " *
        "signatures (owned by $(_owner_list(to))). The function's owner or the owner of a type it is for defines it, or " *
        "names $(_owner_name(definer)) a joint owner (`@joint_owners`)"
end

"""
    @owner_only f g …
    @owner_only store!(place, _, _...)

At the top level of a function's own module: who else than its owner may define its methods (traits §12.2).
- A name alone: nobody. The functions named take methods from their owner only, exported or not. A type named makes its
  constructor owner-only (facts §3). A call of one is settled at any signature.
- With its arguments: the owner of a type at an argument written with a name, and nobody by one written `_`. So a call is
  settled where the named arguments are of known types, whatever stands at the others. `_...` and `rest...` say it of
  every later argument. A tuple type is Julia's, whatever it holds: a method at `Tuple{Mine}` is nobody's by it.
A method by anyone else is a pirate's, whatever types it names. A trait module's functions that it neither exports nor
declares `public` are owner-only by default, but for its traits' operations: a member's package adds an operation's
method for its own type. `@owner_only op` closes an operation.
"""
macro owner_only(names...)
    isempty(names) && error("@owner_only: name the module's functions or types, as in `@owner_only area perimeter`")
    return esc(Expr(:block, (_owner_declaration(n) for n in names)..., nothing))
end
function _owner_declaration(@nospecialize(n))
    f, mask = n, 0x00
    if n isa Expr && n.head === :call && n.args[1] isa Symbol
        f = n.args[1]
        as = n.args[2:end]
        length(as) <= 8 || error("@owner_only: at most eight arguments of `$f`, the last with `...` for every later one")
        for (i, a) in enumerate(as)
            tail = a isa Expr && a.head === :...
            tail && (i == length(as) || error("@owner_only: `...` stands at the last argument, not in `$n`"); a = a.args[1])
            a isa Symbol || error("@owner_only: an argument is a name, where a type there makes a method its owner's, or `_`; got `$a` in `$n`")
            a === :_ && continue
            mask |= tail ? 0xff << (i - 1) : 0x01 << (i - 1)
        end
    end
    f isa Symbol || error("@owner_only: name the module's functions or types, as in `@owner_only area perimeter`, or a function with its arguments, `@owner_only store!(place, _, _...)`; got `$n`")
    return :(ccall(:jl_set_owner_arguments, Cvoid, (Any, Any, UInt8), @__MODULE__, $(QuoteNode(f)), $(UInt8(mask))))
end

_may_be_empty(@nospecialize(v)) = !isdefined(v, :N) || v.N isa TypeVar || v.N == 0
# the members of an argument's type where it is a union: written so, a variable's bound at the end of its chain, a member
# that is itself such a variable, or a union under its own variables (`Union{Vector{T}, Set{T}} where T`)
function _union_arms!(out::Vector{Any}, @nospecialize(p))
    u = Base.unwrap_unionall(_upper(p))
    if u isa Union
        _union_arms!(out, u.a); _union_arms!(out, u.b)
    else
        push!(out, p)
    end
    return out
end
# Whether an argument at `p` makes each alternative of the signature the definer's: each member of the union it is names one
# of the definer's types, and the argument is there in every call (a `Vararg` tail may be empty)
function _owns_argument(@nospecialize(definer), @nospecialize(p), tuples::Bool = true)
    p isa Core.TypeofVararg && _may_be_empty(p) && return false
    for q in _union_arms!(Any[], p)
        _owns_any(definer, _owners!(Base.IdSet{Any}(), q, tuples)::Base.IdSet{Any}) || return false
    end
    return true
end

"""
    owned_method(m::Method) -> Bool

Whether `m` is no pirate (traits §12.2): in each alternative of its signature (each `Union` member
taken separately, each arity a `Vararg` tail admits), its package owns the function or one of the
types. A `Union` with an own type, or a lower-bounded type variable, is no way around it. Where the function's
owner declared which arguments count, a type at one of these (`@owner_only`): of an owner-only function, none.
"""
function owned_method(m::Method)
    definer = owner(m.module)
    F = _declared_ftype(m.sig)
    if F !== nothing
        owns(definer, owner(_owner_only_binding(F)[1])) && return true
        for p in _counted_arguments(m.sig, F)
            _owns_argument(definer, p, false) && return true
        end
        return false
    end
    # an alternative takes one member of the union at each argument, each on its own: every alternative has an own type
    # exactly where one argument has it in all its members
    u = Base.unwrap_unionall(m.sig)
    u isa DataType || return _owns_any(definer, sig_owners(m.sig)::Base.IdSet{Any})
    for p in u.parameters
        _owns_argument(definer, p) && return true
    end
    return false
end

# --- a tie broken by whoever loads both (traits §12.2) --------------------------------------------------------------------

# Whether every call that a method at `sig` takes is ambiguous without it, in the world `world`: two methods take all of
# `sig`, neither before the other, and each third method that comes before both, so that it wins somewhere in `sig`, comes
# before `sig` too and keeps those calls. A call that worked is then answered as before, and a call with no method is none of
# `sig`'s. `m`, where the method exists, is left out. A signature whose calls are tied by a different pair in each part is
# not decided: false.
function _only_ambiguous(@nospecialize(sig), m::Union{Method,Nothing}, world::UInt)
    ms = _matches(sig, world)
    ms isa Vector || return false
    all = Method[]
    for x in ms
        t = (x::Core.MethodMatch).method
        t === m || push!(all, t)
    end
    cover = Method[]
    for t in all
        sig <: t.sig && push!(cover, t)
    end
    for i in 2:length(cover), j in 1:i-1
        a, b = cover[i], cover[j]
        (_sig_before(a.sig, b.sig) || _sig_before(b.sig, a.sig)) && continue
        kept = true
        for t in all
            (t === a || t === b) && continue
            _sig_before(t.sig, a.sig) && _sig_before(t.sig, b.sig) && !_sig_before(t.sig, sig) && (kept = false; break)
        end
        kept && return true
    end
    return false
end

# Whether `m` breaks a tie and does nothing else: it takes only calls that were ambiguous before it, so it is no pirate,
# whoever defines it. A method of a function whose owner declared which arguments count is judged by the declaration alone:
# its calls are settled at open values too (facts §3), not only at the tie. `world`: the one before the method's definition, in every question: a tie that
# came later was none when the method took its calls.
# A method that its own package writes again takes what the one it replaces took: judged as that one was.
function _breaks_tie(m::Method, world::UInt)
    _owner_only_owner(m.sig) === nothing || return false
    while true
        old = ccall(:jl_gf_invoke_lookup, Any, (Any, Any, UInt), m.sig, nothing, world)
        (old isa Method && old !== m && _same_signature(old.sig, m.sig) &&
         _package_root(old.module) === _package_root(m.module)) || break
        m = old
        world = _world_before(old)
    end
    return _only_ambiguous(m.sig, m, world)
end
# the world before an installed method's definition; the present one for a method on its way in
_world_before(m::Method) = (w = m.primary_world; w == typemax(UInt) || w <= 1 ? Base.get_world_counter() : UInt(w) - 1)
# whether a method defined, or on its way in, is no pirate's
_no_pirate(m::Method, world::UInt = _world_before(m)) = _owned_or_julia(m) || _runtime_site(_breaks_tie, m, world)::Bool

# Two packages that each break one tie: the image loaded last replaces the other's method, at the same signature. Said at
# the load, before the image's methods are activated: neither owns the call, and no code need rest on it for its answer to
# change. Whether `m`, of an image not yet activated, does so to another package's method: that method, or `nothing`.
function _replaced_breaker(m::Method, world::UInt)
    old = ccall(:jl_gf_invoke_lookup, Any, (Any, Any, UInt), m.sig, nothing, world)
    (old isa Method && old !== m && _same_signature(old.sig, m.sig)) || return nothing
    _package_root(old.module) === _package_root(m.module) && return nothing
    return _owned_or_julia(m) ? nothing : old
end
# whether an argument's type is of the method's own module: its owner's method, quick, and enough for most
function _own_type_argument(m::Method, ps::Core.SimpleVector)
    for i in 2:length(ps)
        p = ps[i]
        p isa TypeVar && (p = getfield(p, :ub))
        while p isa UnionAll; p = getfield(p, :body); end
        p isa DataType && getfield(getfield(p, :name), :module) === m.module && return true
    end
    return false
end
# (`drop`: the image's methods left inactive, which replace nothing)
function _warn_replaced_breakers(rs::Vector{Tuple{Method,Method}}, drop::Vector{Any})
    rs = Tuple{Method,Method}[r for r in rs if !(r[2] in drop)]
    isempty(rs) && return nothing
    at(x) = string(_owner_name(_package_root(x.module)), " (", basename(string(x.file)), ":", x.line, ")")
    @warn "two packages define one method that the later does not own; the later's is in force (traits §12.2):\n  " *
        join([string(_callform(m.sig), " of ", at(m), " replaces that of ", at(old)) for (old, m) in rs], "\n  ") *
        "\n  Load only one of the two: which answers depends on the order of the loads."
    return nothing
end

# loops rather than `any` with a closure: a closure over an untyped value is compiled per the value's
# type where a run-time site reaches it, in every session (E-322)
function _owns_any(@nospecialize(definer), owners::Base.IdSet{Any})
    for o in owners
        owns(definer, o) && return true
    end
    return false
end

_owner_name(@nospecialize(o)) = o === :Julia ? "Julia" : string(o)

# A membership is declared by the trait's owner or the type's owner (traits §12.1), for every pair it makes, at the
# instances it names: the member in the set written and in each set that set joins, and, for a trait declared a member,
# each of its members by the entries in force in those sets; a pair other than the one written may hold already, by a
# declaration in the declarer's dependency closure. One in a package extension names each of its triggers.
# Returns whether the membership is a pirate's (traits §12.2): a pair made by neither owner. It behaves as a pirate's
# method: refused in a scope that declares `no_pirates`, followed elsewhere with a warning, and under strict mode refused
# where it would change code compiled by facts (`_declare_pirate!`).
function _check_membership_owner(mod::Module, @nospecialize(X), @nospecialize(member))
    definer = owner(mod)
    to = _type_owner(bare(X))
    mo = _type_owner(member)
    written = !(owns(definer, to) || owns(definer, mo))
    jp = written ? Tuple{Any,Any}[] : _pirate_joined_pairs(mod, X, member)
    if written || !isempty(jp)
        what = _pirate_membership_text(mod, X, member, jp)
        _log_pirate_pair(written ? "written" : "joined", what)
        _no_pirates(mod) && throw(OwnershipError(what * ": a pirate's membership, and the scope declares `no_pirates`. " *
            "The trait's owner or the type's owner declares it, a foreign pair in the trait owner's package extension"))
        STRICT[] || _warn_pirate_membership(what)
        return true
    end
    r = Base.moduleroot(mod)
    trig = _extension_parent(r) === nothing ? nothing : get(_EXT_TRIGGERS, r, nothing)
    if trig !== nothing
        named = Set{String}(string(nameof(Base.moduleroot(o))) for o in sig_owners(Tuple{bare(X), member}) if o isa Module)
        missing_ = [t for t in trig if !(t in named)]
        isempty(missing_) || throw(ImplementError(X, member,
            "a membership in the package extension $r names each of its triggers; it does not name $(join(missing_, ", "))"))
    end
    return false
end

# The pair log (a tool for counting what the rule on pairs refuses, traits §12.1): with `JULIA_TW_PAIR_LOG=<file>`, one
# line per pirate's membership declared, in a session or while an image is written: its kind (`written`: the pair
# written; `joined`: a pair beyond it, the member in a set the trait joins or a trait's member) and its text.
function _log_pirate_pair(kind::String, what::String)
    f = get(ENV, "JULIA_TW_PAIR_LOG", "")
    isempty(f) && return nothing
    _runtime_site() do
        open(f, "a") do io
            println(io, kind, "\t", replace(what, '\n' => ' '))
        end
    end
    return nothing
end

function _pirate_membership_text(mod::Module, @nospecialize(X), @nospecialize(member),
                                 jp::Union{Nothing,Vector{Tuple{Any,Any}}} = nothing)
    definer = owner(mod)
    owns(definer, _type_owner(bare(X))) || owns(definer, _type_owner(member)) ||
        return "@implement $(bare(X)) $member in $mod: $(_owner_name(definer)) owns neither the trait " *
            "(owned by $(_owner_name(_type_owner(bare(X))))) nor the type (owned by $(_owner_name(_type_owner(member))))"
    # the pair written is owned; a pair it makes beyond it is not (traits §12.1)
    parts = String[]
    for (M, S) in (jp === nothing ? _pirate_joined_pairs(mod, X, member) : jp)
        push!(parts, "$M a member of $S (owned by $(_owner_name(_type_owner(S)))), and $M is owned by " *
            "$(_owner_name(_type_owner(M)))")
    end
    return "@implement $(bare(X)) $member in $mod makes " * join(parts, "; ") * ": $(_owner_name(definer)) owns " *
        "neither side of " * (length(parts) == 1 ? "that pair" : "those pairs") * " (a declaration makes a pair for the " *
        "set written and for each set it joins, and a trait declared a member makes one for each of its members), " *
        "and none holds already by a package $(_owner_name(definer)) depends on"
end

# The rule on pairs (traits §12.1). A declaration `@implement X P` makes the pair written, (P, X), and these, at the
# instances it names: (P, Z) for each set instance Z that X is under; and for a trait P (traits §5.9), (Q, X) and (Q, Z)
# for each member Q under P by the entries in force (a type, a family, a closed abstract type, a subset), at the part of
# it under P. A pair other than the one written is a pirate's where the declarer owns neither side and the pair does not
# hold already by a declaration in the declarer's dependency closure (`_dep_closure`).

_entry_live(en::Core.MembershipEntry, w::UInt) = getfield(en, :min_world) <= w <= getfield(en, :max_world)

# The set instance an entry gives the types `T` of its member pattern: the pattern's variables bound by `T`, those `T`
# leaves free kept as existentials; `Union{}` where `T` is not under the pattern
function _instance_at(@nospecialize(T), @nospecialize(member), @nospecialize(inst))
    both = Base.rewrap_unionall(Tuple{Base.unwrap_unionall(member), inst}, member)
    r = typeintersect(Tuple{T, Any}, both)
    b = Base.unwrap_unionall(r)
    (b isa DataType && length(b.parameters) == 2) || return Union{}
    return Base.rewrap_unionall(b.parameters[2], r)
end

# The part of an entry's member pattern whose set instance is under the set instance `S`; `Union{}` where none is
function _member_at(@nospecialize(S), @nospecialize(member), @nospecialize(inst))
    both = Base.rewrap_unionall(Tuple{Base.unwrap_unionall(member), inst}, member)
    r = typeintersect(Tuple{Any, S}, both)
    b = Base.unwrap_unionall(r)
    (b isa DataType && length(b.parameters) == 2) || return Union{}
    return Base.rewrap_unionall(b.parameters[1], r)
end

function _in_types(v::Vector{Any}, @nospecialize(t))
    for x in v
        (x === t || ccall(:jl_types_equal, Cint, (Any, Any), x, t) != 0) && return true
    end
    return false
end

function _in_owners(v::Vector{Any}, @nospecialize(o))
    for x in v
        x === o && return true
    end
    return false
end

function _in_names(v::Vector{Core.TypeName}, t::Core.TypeName)
    for x in v
        x === t && return true
    end
    return false
end

# The type names whose entries can put `T` under a set: a set's own; a type value's `Type{S}` (traits §3.1), `S`'s; a
# type's or a family's own and its declared supertypes' (an entry at a closed abstract type covers its subtypes)
function _entry_homes(@nospecialize(T))
    out = Core.TypeName[]
    b = Base.unwrap_unionall(T)
    b isa DataType || return out
    if b.name === (Base.unwrap_unionall(Type)::DataType).name && length(b.parameters) == 1
        s = Base.unwrap_unionall(b.parameters[1])
        s isa DataType && push!(out, s.name)
        return out
    end
    d = b
    while true
        push!(out, d.name)
        istrait(d) && break
        d === Any && break
        d = supertype(d)
    end
    return out
end

# The set instances `T` is under, at the instance, by the entries in force in world `w` whose declarer's owner is in
# `closure` (`nothing`: every declarer), with `extra`'s pending entries (an image's, not yet in force: member, instance,
# member, instance, ...): `T`'s own entries, its declared supertypes', then each set's set-in-set entries
function _sets_over(@nospecialize(T), w::UInt, closure::Union{Nothing,Vector{Any}}, extra::Vector{Any})
    out = Any[]
    todo = Any[T]
    while !isempty(todo) && length(out) < 64
        S = pop!(todo)
        for tn in _entry_homes(S)
            list = getfield(tn, :memberships)::Core.SimpleVector
            for k in 1:length(list)
                en = list[k]::Core.MembershipEntry
                _entry_live(en, w) || continue
                closure === nothing || _in_owners(closure, owner(getfield(en, :declarer)::Module)) || continue
                m = getfield(en, :member)
                S <: m || continue
                Z = _instance_at(S, m, getfield(en, :instance))
                (Z === Union{} || _in_types(out, Z)) && continue
                push!(out, Z)
                push!(todo, Z)
            end
        end
        for k in 1:2:length(extra)-1
            m = extra[k]
            S <: m || continue
            Z = _instance_at(S, m, extra[k+1])
            (Z === Union{} || _in_types(out, Z)) && continue
            push!(out, Z)
            push!(todo, Z)
        end
    end
    return out
end

_is_kept_form(@nospecialize(P)) = (b = Base.unwrap_unionall(P); b isa DataType && b.name in _KEPT_NAMES)

# The members under the set instance `Y` by the entries in force in world `w` (with `extra`'s): the entries naming `Y`,
# at the part of their pattern under `Y`, and through each subset among them, the entries naming it. A set's kept forms
# are its own declaration (compiler §4.3) and are left out.
function _members_under(@nospecialize(Y), w::UInt, extra::Vector{Any})
    out = Any[]
    todo = Any[Y]
    seen = Any[]
    while !isempty(todo) && length(seen) < 64
        S = pop!(todo)
        _in_types(seen, S) && continue
        push!(seen, S)
        Sn = (Base.unwrap_unionall(S)::DataType).name
        list = ccall(:jl_set_entries_at, Any, (Any,), S)::Vector{Any}
        for k in 1:length(list)
            en = list[k]::Core.MembershipEntry
            _entry_live(en, w) || continue
            P = _member_at(S, getfield(en, :member), getfield(en, :instance))
            (P === Union{} || _is_kept_form(P) || _in_types(out, P)) && continue
            push!(out, P)
            istrait(P) && push!(todo, P)
        end
        for k in 1:2:length(extra)-1
            ib = Base.unwrap_unionall(extra[k+1])
            (ib isa DataType && ib.name === Sn) || continue
            P = _member_at(S, extra[k], extra[k+1])
            (P === Union{} || _is_kept_form(P) || _in_types(out, P)) && continue
            push!(out, P)
            istrait(P) && push!(todo, P)
        end
    end
    return out
end

# Whether the pair (M, Z) holds already by a declaration in `closure` (traits §12.1): Z is reached from M by entries
# whose declarers' owners are in the closure, in world `w`, with `extra`'s (the declarer's own image)
function _holds_by(@nospecialize(M), @nospecialize(Z), w::UInt, closure::Vector{Any}, extra::Vector{Any})
    Zb = Base.unwrap_unionall(Z)
    Zb isa DataType || return false
    for R in _sets_over(M, w, closure, extra)
        Rb = Base.unwrap_unionall(R)
        (Rb isa DataType && Rb.name === Zb.name) || continue
        R <: Z && return true
    end
    return false
end

# A package's dependencies, by its root module: its Project.toml's `deps` (an extension's: its parent and its triggers)
# as loaded; fixed once the package is, so kept, but not while an image is written (the store would go into the image)
const _PKG_DEPS = IdDict{Module,Vector{Any}}()
function _package_deps(r::Module)
    c = get(_PKG_DEPS, r, nothing)
    c === nothing || return c
    deps = _runtime_site(_read_package_deps, r)::Vector{Any}
    ccall(:jl_generating_output, Cint, ()) == 0 && (_PKG_DEPS[r] = deps)
    return deps
end
function _read_package_deps(r::Module)
    deps = Any[]
    id = Base.PkgId(r)
    v = get(Base.EXT_PRIMED, id, nothing)                  # extension => [parent, triggers...]
    if v !== nothing
        for q in v
            m = get(Base.loaded_modules, q, nothing)
            m === nothing || push!(deps, m)
        end
        return deps
    end
    d = pkgdir(r)
    d === nothing && return deps
    for f in ("JuliaProject.toml", "Project.toml")
        p = joinpath(d, f)
        isfile(p) || continue
        ds = get(Base.parsed_toml(p), "deps", nothing)
        if ds isa AbstractDict
            for (name, uuid) in ds
                (name isa String && uuid isa String) || continue
                m = get(Base.loaded_modules, Base.PkgId(Base.UUID(uuid), name), nothing)
                m === nothing || push!(deps, m)
            end
        end
        break
    end
    return deps
end

# The modules a module at the prompt imports or uses
function _bound_modules(m::Module)
    out = Any[]
    for u in ccall(:jl_module_usings, Any, (Any,), m)::Vector{Any}
        u isa Module && push!(out, u)
    end
    _runtime_site(_imported_modules!, out, m)
    return out
end
function _imported_modules!(out::Vector{Any}, m::Module)
    for n in names(m; all = true, imported = true)
        isdefined(m, n) || continue
        v = getglobal(m, n)
        v isa Module && v !== m && push!(out, v)
    end
    return out
end

"""
The owners whose declarations a pair may hold already by (traits §12.1): Julia, the declarer's owner, and what the
declarer depends on, transitively. A package's dependencies are its Project.toml's (an extension's: its parent and its
triggers); a module at the prompt's, the modules it imports or uses. The same at the package's precompile and at each
load, whatever else is loaded.
"""
function _dep_closure(mod::Module)
    out = Any[:Julia]
    _deps_into!(out, mod, Module[])
    return out
end
function _deps_into!(out::Vector{Any}, mod::Module, seen::Vector{Module})
    r = Base.moduleroot(mod)
    key = r === Main ? owner(mod) : r
    key isa Module || return out
    for x in seen
        x === key && return out
    end
    push!(seen, key)
    o = owner(mod)
    _in_owners(out, o) || push!(out, o)
    o === :Julia && return out
    if r === Main
        for v in _bound_modules(key::Module)
            _deps_into!(out, v::Module, seen)
        end
    else
        for v in _package_deps(r)
            _deps_into!(out, v::Module, seen)
        end
    end
    return out
end

# The pairs (member, set) a declaration of `member` in `X` by `mod` makes beyond the one written, that `mod`'s owner owns
# neither side of and that do not hold already by its dependency closure (traits §12.1). The sets and a trait's members
# are taken in the latest world (with `extra`, an image's pending entries); a pair's holding is asked in the world
# `before` (the world before a membership's method began, asked after it), or in the latest, asked before it.
function _pirate_joined_pairs(mod::Module, @nospecialize(X), @nospecialize(member), before::UInt = typemax(UInt),
                              extra::Vector{Any} = Any[])
    definer = owner(mod)
    wa = Base.get_world_counter()
    wb = before == typemax(UInt) ? wa : before
    out = Tuple{Any,Any}[]
    sets = Any[X]
    append!(sets, _sets_over(X, wa, nothing, extra))
    members = Any[member]
    istrait(member) && append!(members, _members_under(member, wa, extra))
    closure = nothing
    for i in 1:length(members)
        M = members[i]
        owns(definer, _type_owner(M)) && continue
        for k in 1:length(sets)
            (i == 1 && k == 1) && continue                 # the pair written
            Z = sets[k]
            owns(definer, _type_owner(Z)) && continue
            closure === nothing && (closure = _dep_closure(mod))
            _holds_by(M, Z, wb, closure::Vector{Any}, extra) && continue
            push!(out, (M, Z))
        end
    end
    return out
end

function _warn_pirate_membership(what::String)
    _runtime_site() do
        @warn what * ": a pirate's membership. It is followed; code that relied on its absence is compiled again. " *
            "The trait's owner or the type's owner declares it, a foreign pair in the trait owner's package extension" maxlog = 1 _id = Symbol(what)
    end
    return nothing
end

# An operation that is an existing function may be served by methods in a block only for types the
# declaring package owns (traits §12.1)
function _check_block_owner(mod::Module, @nospecialize(f), @nospecialize(member))
    definer = owner(mod)
    owns(definer, owner(parentmodule(f))) && return nothing
    owns(definer, _type_owner(member)) && return nothing
    throw(OwnershipError("@implement in $mod: a method of $(parentmodule(f)).$(nameof(f)) for $member, " *
        "neither of which $(_owner_name(definer)) owns; declare the type's existing methods instead: " *
        "@implement X $member without a block"))
end

# a scope that declares `no_pirates` (bit 2 of the module's trait options) refuses a pirate
_no_pirates(m::Module) = (ccall(:jl_get_module_trait_options, Cint, (Any,), m) & 2) != 0

function _check_pirate(m::Method)
    _no_pirates(m.module) || return nothing
    _no_pirate(m, Base.get_world_counter()) && return nothing
    definer = owner(m.module)
    head = "$(_callform(m.sig)) in $(m.module) is a pirate, and the scope declares `no_pirates`: "
    _owner_only_owner(m.sig) === nothing &&
        throw(OwnershipError(head * _classic_pirate_text(m.sig, definer)))
    throw(OwnershipError(head * _owner_only_what(m.sig) * ". " * _owner_only_fix(m.sig, definer)))
end

# A trait's operation is not owner-only by the default (traits §12.2): a member's package adds its method for its own
# type, exported or not; a module closes an operation with `@owner_only`. Where the trait is declared, each operation
# whose function is its owner's gets the binding's flag that Julia's compiler and the library's ownership read as open
# (`jl_set_open_operation`, compiler §1.2: `Compiler.is_owner_only`): from the declaration on, in the module's body,
# at the prompt, and in a module whose end has passed. The flag is no `public` declaration: `Base.ispublic` stays as
# the module writes it, and the module may still export the operation.
function _open_operations!(m::Module, @nospecialize(X))
    c = contract(X)
    (c === nothing || c.mod !== m) && return nothing
    for op in c.operations
        F = typeof(op.f)
        (F isa DataType && F <: Function && isdefined(F.name, :singletonname)) || continue
        fm = F.name.module
        owns(owner(m), owner(fm)) || continue
        ccall(:jl_set_open_operation, Cvoid, (Any, Any), fm, F.name.singletonname)
    end
    return nothing
end
# whether the function `M.name` is declared `@owner_only` (the binding's flag, compiler §1.2)
_declared_owner_only(M::Module, name::Symbol) = ccall(:jl_binding_owner_arguments, Cint, (Any, Any), M, name) == 0
# the trait of its module that declares the function of type `F` an operation, or nothing
function _operation_of(F::DataType)
    M = F.name.module
    for n in names(M; all = true)
        isdefined(M, n) || continue
        X = try getglobal(M, n) catch; continue end
        (X isa Type && istrait(Base.unwrap_unionall(X))) || continue
        c = contract(X)
        c === nothing && continue
        for op in c.operations
            typeof(op.f) === F && return bare(c.trait)
        end
    end
    return nothing
end
