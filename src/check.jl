# The checks of a membership (traits §5.10; lowering §3, step 3): completeness, results,
# fields, parameters and supertraits, by plain inference at the member.

"How a member serves a trait: by a forwarding field, or by its own methods and the defaults."
struct How
    by::Union{Nothing,Symbol}
end

"""
    check_member(X, S; stated = nothing, how = How(nothing)) -> (instance, receiver, problems)

Check the type `S` against the contract of the trait `X` (and its supertraits'). `stated` is
the trait instance the declaration wrote, `X{p…}`, or the bare `X`. Returns the trait's
instance at `S`, the receiver kind (`:self`, `:field`, `:none`) and the problems found.
"""
function check_member(@nospecialize(X), @nospecialize(S); @nospecialize(stated = X), how::How = How(nothing))
    problems = String[]
    c = contract(X)
    if c === nothing
        # one of Base's sets whose contract is the declared signatures that name it (traits §10.4): its member checked
        # as its declaration checks it, a family's member at its first use too (§5.10). (Base's functions inferred at
        # the member: code outside the library's class, behind a run-time site)
        _is_declared_set(X) && return (stated, :self, _runtime_site(_declared_set_problems, X, S)::Vector{String})
        return (stated, :self, String["$X has no contract: it is not a trait"])
    end
    env = _params_at(c, S, stated, how, problems)
    inst = _instance(c, env, stated)
    served_own = _check_contract!(problems, c, env, S, inst, how)
    _check_concrete!(problems, c, env, S, how)
    _check_iteratorsize!(problems, c, S, how)
    _check_iterstate!(problems, c, S, how)
    # the supertraits' contracts, at the parameters the subtrait gives them (traits §4.5)
    if inst isa DataType
        for (sc, senv) in _contracts_of(inst)
            sc === c && continue
            sinst = _instance(sc, senv, bare(sc.trait))
            served_own |= _check_contract!(problems, sc, senv, S, sinst, how)
            _agree!(problems, sc, sinst, S, how)
            _check_concrete!(problems, sc, senv, S, how)
            _check_iteratorsize!(problems, sc, S, how)
            _check_iterstate!(problems, sc, S, how)
        end
        # a supertrait of Base's whose contract is the declared signatures that name it (`Equatable` under
        # `IntegerLike`): checked at the member as its own membership is (§4.5)
        for D in _declared_supersets(inst)
            append!(problems, _runtime_site(_declared_set_problems, D, S)::Vector{String})
        end
    end
    receiver = how.by !== nothing ? :field : served_own ? :self : :none
    return (inst, receiver, problems)
end

# **A type under one of Julia's abstract containers is held to what the library states of every such type**, at the end of its module in a
# fully typed mode: `struct Vec{T} <: AbstractVector{T}` says that a `Vec` is read as any vector is, and code at a field `v::AbstractVector{T}`
# rests on the family's membership alone (`@implement Indexable{T} AbstractVector{T}`). As a member's, each operation has a method within the
# stated result; and one that can only raise there (`length` where `size` has no method) is none. A family is asked at a stand-in for each variable.
function _check_container(@nospecialize(T), M::Module)
    S = isconcretetype(T) ? T : _open_type(T)
    (S isa DataType && isconcretetype(S)) || return nothing
    problems = Tuple{Any,Vector{String}}[]
    A = supertype(S)
    while A !== Any
        if Base.moduleroot(A.name.module) in (Base, Core) && (!isempty(A.parameters) || A === AbstractString)
            for en in getfield(A.name, :memberships, :acquire)
                getfield(en, :max_world, :acquire) == typemax(UInt64) || continue
                X = getfield(en, :set).wrapper
                (contract(X) === nothing || !(S <: X)) && continue
                r = _member_instance_at(S, X)
                r === nothing && continue
                _, _, ps = check_member(bare(X), S; stated = r.inst, how = r.how)
                for (c, env) in _contracts_of(r.inst), op in c.operations
                    tt = op.hasdefault ? nothing : _call_types(c, op, env, S)
                    (tt === nothing || _serving_method(op, tt) === nothing) && continue
                    Base.infer_return_type(op.f, tt) === Union{} && push!(ps, "$(op.name) at $S can only raise: a method it calls is missing")
                end
                isempty(ps) || push!(problems, (r.inst, unique!(ps)))
            end
        end
        A = supertype(A)
    end
    isempty(problems) && return nothing
    X, ps = problems[1]
    # (in the type's own variables, `Vec{T}`)
    names = Pair{String,String}[]
    w = T
    for p in S.parameters
        w isa UnionAll || break
        p isa Type && push!(names, string(p) => string(w.var.name))
        w = w.body
    end
    named(s) = replace(s, names...)
    A = named(string(supertype(S)))
    needs = S <: AbstractArray ? "`size(v)` and `getindex(v, i::Int)`" : S <: AbstractDict ? "`iterate`, `length`, `haskey`, `getindex` and `get`" :
            S <: AbstractSet ? "`iterate`, `length` and `in`" : "`ncodeunits`, `codeunit`, `isvalid` and `iterate`"
    err = ImplementError(bare(X), T, vcat(named.(ps), "`$(S.name.name) <: $A`, and code at any `$A` reads it by `$(named(string(X)))`: define what is missing (such a type's own are $needs), or give it another supertype"))
    _module_mode(M) == 2 && throw(err)
    @warn sprint(showerror, err)
    return nothing
end

# What a contract asks of one function's methods at a member beside their results, which the bounds check reads (`held!` in
# bounds.jl: a method defined after the membership): one method serves each call the contract states, each equation that
# reads the function gives the parameter the membership states, and what stands beside the contract agrees with it
function function_problems(@nospecialize(X), @nospecialize(S), @nospecialize(ft))
    problems = String[]
    for (c, env) in _contracts_of(X)
        for op in c.operations
            (Core.Typeof(op.f) === ft && !op.hasdefault) || continue
            tt = _call_types(c, op, env, S)
            tt === nothing || _serving_method(op, tt) !== nothing || push!(problems, "no one method serves $(_declared(op, c)) at $S$(_near(op, S))")
        end
        for (p, ex) in c.equations
            _calls(ex, c.mod, ft) || continue
            v = try _eval_in(c, ex, env, S) catch; nothing end
            v == env[p] || push!(problems, "the parameter $p is $(env[p]), and its equation $p = $ex gives $v")
        end
        ft === Core.Typeof(Base.IteratorSize) && _check_iteratorsize!(problems, c, S)
        (ft === typeof(iterate) || (isdefined(@__MODULE__, :BaseTraits) && ft === typeof(getglobal(@__MODULE__, :BaseTraits).iterstate))) && _check_iterstate!(problems, c, S)
    end
    return problems
end
_calls(@nospecialize(ex), mod::Module, @nospecialize(ft)) = ex isa Expr ? any(x -> _calls(x, mod, ft), ex.args) :
    ex isa GlobalRef ? isdefined(ex.mod, ex.name) && Core.Typeof(getglobal(ex.mod, ex.name)) === ft :
    ex isa Symbol ? isdefined(mod, ex) && Core.Typeof(getglobal(mod, ex)) === ft : Core.Typeof(ex) === ft

# The iteration state, an associated type that is no parameter of `Iterable` (traits §10.6): the member's `iterstate`,
# where its owner declares one, is compared with what `iterate(c)` infers at the member, and `iterate(c, s)` at a state of
# that type stays within it. A type known when the check runs, read through a run-time site (W-167)
function _check_iterstate!(problems, c::Contract, @nospecialize(S), how::How = How(nothing))
    isdefined(@__MODULE__, :BaseTraits) || return
    _runtime_site(_check_iterstate_at!, problems, c, S, how)
    return
end
function _check_iterstate_at!(problems, c::Contract, @nospecialize(S), how::How)
    B = getglobal(@__MODULE__, :BaseTraits)
    Base.unwrap_unionall(c.trait).name === Base.unwrap_unionall(B.Iterable).name || return
    R = _receiver_type(S, how)
    (R isa DataType && !Base.has_free_typevars(R)) || return
    st = B.iterstate(R)
    st isa Type || return
    states(rt) = Any[fieldtype(t, 2) for t in Base.uniontypes(rt) if t isa DataType && t <: Tuple && length(t.parameters) == 2]
    r1 = try Base.infer_return_type(iterate, (R,)) catch; Any end
    if st === Any       # (none declared: what `iterate(c)` hands on, where it is known)
        k = findfirst(x -> isconcretetype(x) && !hasmethod(iterate, Tuple{R, x}), states(r1))
        k === nothing || push!(problems, string("`iterate(c)` returns a state of type ", states(r1)[k], ", and no `iterate(c, s)` takes it"))
        return
    end
    for x in states(r1)
        x <: st || (push!(problems, string("`iterstate(", R, ")` is ", st, ", and `iterate(c)` returns a state of type ", x,
                                           ": declare `iterstate` as the state `iterate` returns")); return)
    end
    hasmethod(iterate, Tuple{R, st}) || (push!(problems, string("`iterate(c, s)` takes no state of `iterstate(", R, ") = ", st, "`")); return)
    r2 = try Base.infer_return_type(iterate, (R, st)) catch; Any end
    for x in states(r2)
        x <: st || (push!(problems, string("`iterate(c, s::", st, ")` returns a state of type ", x, ", outside `iterstate(", R, ")`")); return)
    end
    return
end

# Base's trait function read beside a membership (traits §10.6), as C++ reads a category's tag beside its concept: a member
# of `HasTLength` promises a finite length in constant time, so one whose `IteratorSize` is `SizeUnknown` or `IsInfinite`
# is refused
function _check_iteratorsize!(problems, c::Contract, @nospecialize(S), how::How = How(nothing))
    Base.unwrap_unionall(c.trait).name === Base.unwrap_unionall(Base.HasTLength).name || return
    R = _receiver_type(S, how)
    (R isa DataType && !Base.has_free_typevars(R)) || return
    sz = try _runtime_site(Base.IteratorSize, R) catch; return end   # a type known when the check runs: a run-time site (W-167)
    (sz isa Base.SizeUnknown || sz isa Base.IsInfinite) || return
    push!(problems, string("`Base.IteratorSize(", R, ")` is `", typeof(sz), "()`, and a member of `HasTLength` has a finite ",
                           "length in constant time: define `Base.IteratorSize` for the type, or leave out the membership"))
    return
end

# A trait's concrete parts (traits §14): each named parameter, and Self, concrete at a member; a
# pattern's members are checked at their first use. Self is the receiver type: the forwarding
# field's where the member forwards (traits §4.4)
function _check_concrete!(problems, c::Contract, env, @nospecialize(S), how::How = How(nothing))
    isempty(c.concrete) && return
    (S isa DataType && !Base.has_free_typevars(S)) || return
    for (n, level) in c.concrete
        v = n === :Self ? _receiver_type(S, how) : get(env, n, nothing)
        v === nothing && continue
        is_concrete_part(v) && continue
        tag = level === :enforce ? "@enforce_concrete_only" : "@warn_on_abstract"
        msg = "$(n === :Self ? "Self" : "the parameter $n") is $v, which is not concrete ($tag $n in $(bare(c.trait)))"
        if level === :enforce
            push!(problems, msg)
        else
            key = (c.trait, n, S)
            key in _CONCRETE_WARNED || (push!(_CONCRETE_WARNED, key); _runtime_site(() -> @warn "$S as a member of $(bare(c.trait)): $msg"))
        end
    end
end

# the instance of the trait named `tn` among S's declared supertypes, or nothing
function _declared_instance(S::DataType, tn::Core.TypeName)
    t = S
    while t !== Any
        t.name === tn && return t
        t = supertype(t)
    end
    return nothing
end

# the receiver type: the member, or its forwarding field's type (traits §4.4)
_receiver_type(@nospecialize(S), how::How) =
    how.by === nothing ? S : (S isa DataType && hasfield(S, how.by) ? fieldtype(S, how.by) : Any)

# The parameters' values at S: stated, from the declared fields' stored types, from the
# equations at Self; then their bounds (traits §3.2).
function _params_at(c::Contract, @nospecialize(S), @nospecialize(stated), how::How, problems)
    env = Dict{Symbol,Any}()
    source = Dict{Symbol,String}()
    # the declared supertype (`struct S <: X{Int}`): the parameters come from the definition (traits §5.2)
    decl = S isa DataType ? _declared_instance(S, Base.unwrap_unionall(c.trait).name) : nothing
    if decl !== nothing
        for i in 1:length(c.params)              # by index (W-170)
            p = c.params[i]
            v = decl.parameters[i]
            v isa TypeVar && continue
            env[p] = v
            source[p] = "declared, $(S.name.name) <: $decl"
        end
    end
    sdt = Base.unwrap_unionall(stated)
    # (a stated instance that leaves a parameter open, `HasTLength{L} where L`: the parameters it states, the rest from
    # the fields and equations)
    if sdt isa DataType && sdt.name === Base.unwrap_unionall(c.trait).name
        for i in 1:length(c.params)              # by index (W-170)
            p = c.params[i]
            v = sdt.parameters[i]
            v isa TypeVar && continue
            if haskey(env, p) && !(env[p] == v)
                push!(problems, "the parameter $p is $(env[p]) ($(source[p])) and $v (stated)")
            else
                env[p] = v
                haskey(source, p) || (source[p] = "stated")
            end
        end
    end
    if S isa DataType
        for f in c.fields
            any(p -> _mentions(f.type, p) && !haskey(env, p), c.params) || continue
            f.name in c.inputs && continue           # a property named by an input: stated
            hasfield(S, f.name) || continue          # reported by the field check
            stored = fieldtype(S, f.name)
            tvs = Dict{Symbol,TypeVar}(p => TypeVar(p) for p in c.params if _mentions(f.type, p))
            pat = try
                e = copy(env)
                for (p, t) in tvs
                    _setenv!(e, p, t)
                end
                _eval_in(c, f.type, e, _receiver_type(S, how))
            catch
                continue
            end
            order = collect(values(tvs))
            if pat isa TypeVar
                # the field's type is the parameter itself: `u::U` gives U = the stored type
                vals = Any[stored]
                order = TypeVar[pat]
            else
                wrapped = foldr((tv, acc) -> UnionAll(tv, acc), order; init = pat)
                stored <: wrapped || continue           # reported by the field check
                env_ = ccall(:jl_type_intersection_with_env, Any, (Any, Any), stored, wrapped)::Core.SimpleVector
                vals = env_[2]
                length(vals) == length(order) || continue
            end
            for (k, tv) in enumerate(order)
                v = vals[k]
                v isa TypeVar && continue
                p = tv.name
                if haskey(env, p) && !(env[p] == v)
                    push!(problems, "the parameter $p is $(env[p]) ($(source[p])) and $v (the field $(f.name)::$(stored))")
                else
                    env[p] = v
                    source[p] = "the field $(f.name)"
                end
            end
        end
    end
    self = _receiver_type(S, how)
    for (p, ex) in c.equations
        v = try
            _eval_in(c, ex, env, self)
        catch err
            push!(problems, "the equation $p = $ex fails at $self: $(sprint(showerror, err))")
            continue
        end
        if haskey(env, p) && !(env[p] == v)
            push!(problems, "the parameter $p is $(env[p]) ($(source[p])) but its equation $p = $ex gives $v")
        else
            env[p] = v
            source[p] = "the equation"
        end
    end
    for i in 1:length(c.params)              # by index (W-170)
        p = c.params[i]
        if !haskey(env, p)
            push!(problems, "the parameter $p is not determined: no field or equation defines it; state it, @implement $(bare(c.trait)){…} $S")
            continue
        end
        b = c.bounds[i]
        b === nothing && continue
        bt = try _eval_in(c, b, env, self) catch; continue end
        env[p] isa Type && bt isa Type && !(env[p] <: bt) &&
            push!(problems, "the parameter $p = $(env[p]) is not within its bound $b")
    end
    return env
end

function _instance(c::Contract, env, @nospecialize(stated))
    length(env) == length(c.params) || return stated
    isempty(c.params) && return c.trait
    return bare(c.trait){Any[env[p] for p in c.params]...}
end

# Completeness, results and fields of one contract at S. Returns whether S serves an
# operation by its own method.
function _check_contract!(problems, c::Contract, env, @nospecialize(S), @nospecialize(inst), how::How)
    own = false
    R = _receiver_type(S, how)
    complete_env = length(env) == length(c.params)
    if how.by !== nothing
        # forwarding: the field's type is a member by its own methods or the defaults; no chain
        if !(S isa DataType && hasfield(S, how.by))
            push!(problems, "$S has no field $(how.by) to forward $(bare(c.trait)) to")
        elseif !(R <: inst)
            push!(problems, "the field $(how.by)::$R is not a member of $inst: forwarding needs a member, by its own methods or the defaults")
        elseif !(_fwd_method(R, bare(c.trait)) === nothing)
            push!(problems, "the field $(how.by)::$R forwards $(bare(c.trait)) itself: forwarding does not chain")
        end
        for f in c.fields
            f.name === how.by && !f.isconst &&
                push!(problems, "the forwarding field $(how.by) is also a writable declared field")
        end
    elseif complete_env
        for op in c.operations
            tt = _call_types(c, op, env, R)
            tt === nothing && (push!(problems, "the declared signature of $(op.name) cannot be evaluated at $S"); continue)
            m = _serving_method(op, tt)
            if m === nothing
                op.hasdefault && continue        # a default serves the operation at S
                push!(problems, "no method serves $(_declared(op, c)) at $S$(_near(op, R))")
                continue
            end
            own = true
            declared = try _eval_in(c, op.result, env, R) catch; nothing end
            declared isa Type || continue
            # at a further argument declared abstract (an iteration state, say), inference says little:
            # the method's existence is checked, and each call through the trait asserts the result (§7.9)
            _open_further(op, tt) && continue
            # the check instance of the call (traits §5.10): the serving method's own instance, kept with its edges
            cki = _runtime_site(_check_instance, Tuple{Core.Typeof(op.f), tt.parameters...}, Base.get_world_counter())
            rt = !(cki isa Core.CodeInstance) ? Base.infer_return_type(op.f, tt) :
                 length(cki.edges) == 3 ? cki.rettype : Union{}
            # a function barrier in code compiled by facts types its callee's result `Any` (open issue 157): where the
            # plain frame is within the declared result, its verdict holds, and the call is listed (a tension, GT-35)
            if !(rt <: declared)
                prt = Base.infer_return_type(op.f, tt)
                if prt <: declared
                    _PLAIN_FALLBACK[Tuple{Core.Typeof(op.f), tt.parameters...}] = prt
                    rt = prt
                end
            end
            # a result of the member's own type where the declared result holds the instance being declared (`IntegerLike`'s
            # `a + n::Int` returning the member): the check holds under the membership it checks, which makes the member's
            # type a member there (FT-T2)
            (!(rt <: declared) && rt <: S && rt !== Union{} && (try inst <: declared catch; false end)) && (rt = declared)
            # the declared result as written, and what it is at S where that differs (`T` = `Float64`)
            dstr = string(op.result) == string(declared) ? "$declared" : "$(op.result) = $declared"
            rt <: declared ||
                push!(problems, "$(op.name)'s method at $S infers its result as $rt, " *
                                (declared <: rt ? "wider than" : "outside") * " the declared $dstr")
        end
    end
    complete_env && S isa DataType && _check_fields!(problems, c, env, S)
    return own
end

# The records a passed check leaves (traits §5.10, §5.11; lowering §3, step 7): for each operation of
# the contract and its supertraits', a checked result where a method serves it and its result is
# inferred (not at an abstract further argument), a fixed call where a default serves it. No inference:
# the same at `@implement`, at a first use, and for a membership an image activated, whose check passed
# when the image was built. A forwarding member's calls are its forwarders' (`_fwd_sigs`).
function _records_at(@nospecialize(X), @nospecialize(S), @nospecialize(stated), how::How)
    defaults, results = Any[], Any[]
    c = contract(bare(X))
    (c === nothing || how.by !== nothing) && return defaults, results
    env = _params_at(c, S, stated, how, String[])
    inst = _instance(c, env, stated)
    _records_walk!(defaults, results, c, env, S, how)
    if inst isa DataType
        for (sc, senv) in _contracts_of(inst)
            sc === c && continue
            _records_walk!(defaults, results, sc, senv, S, how)
        end
    end
    return defaults, results
end

function _records_walk!(defaults, results, c::Contract, env, @nospecialize(S), how::How)
    length(env) == length(c.params) || return nothing
    R = _receiver_type(S, how)
    for op in c.operations
        tt = _call_types(c, op, env, R)
        tt === nothing && continue
        sig = Tuple{Core.Typeof(op.f), tt.parameters...}
        if _serving_method(op, tt) === nothing
            op.hasdefault && push!(defaults, (c.trait, op.f, sig))
            continue
        end
        declared = try _eval_in(c, op.result, env, R) catch; nothing end
        declared isa Type || continue
        _open_further(op, tt) && continue
        push!(results, (c, op, sig, env, R))
    end
    return nothing
end

function _where_env(c::Contract, op::OperationDecl, env, @nospecialize(R))
    env2 = Dict{Symbol,Any}(env)
    for w in op.wherevars
        if w isa Symbol
            _setenv!(env2, w, Any)
        elseif Meta.isexpr(w, :<:) && w.args[1] isa Symbol
            env2[w.args[1]] = _eval_in(c, w.args[2], env2, R)
        end
    end
    return env2
end

# The call's argument types: the receiver at R, the others as declared.
function _call_types(c::Contract, op::OperationDecl, env, @nospecialize(R))
    ts = Any[]
    for (i, (_, ty)) in enumerate(op.args)
        if i == op.receiver
            # (an operation at the type, `zero(t::Type{Self})`: the receiver's type, traits §10.6)
            push!(ts, ty == :(Type{Self}) ? Type{R} : R)
        else
            t = ty === nothing ? Any : try
                # the operation's own `where` variables at their bounds: a variable the trait's parameters
                # do not fix is checked at its widest (`get(d, k, default::D) where {D}`)
                env2 = isempty(op.wherevars) ? env : _where_env(c, op, env, R)
                _eval_in(c, ty, env2, R)
            catch
                return nothing
            end
            t = _upper(t)
            t isa Type || return nothing
            push!(ts, (op.vararg && i == length(op.args)) ? Vararg{t} : t)
        end
    end
    return Tuple{ts...}
end

# The method that serves the operation at the call types (traits §5.10): for an operation without a default,
# the method dispatch selects, a method that takes any receiver included (`mul!(C, A, B)`): no method at the trait
# hides it (traits §4.1). For one with a default, a method more specific than the default; one that takes any
# receiver is less specific, and the default serves. At a further argument declared abstract (an iteration
# state), a method that meets the declared signature serves: the member's own state is narrower.
function _serving_method(op::OperationDecl, @nospecialize(tt))
    open = _open_further(op, tt)
    m = _first_serving(Tuple{Core.Typeof(op.f), tt.parameters...}, Base.get_world_counter(), !open)
    m !== nothing && op.hasdefault && _untyped_receiver(m, op) && return nothing
    return m
end
# whether an argument other than the receiver is declared abstract (a loop: a closure over `tt` would be
# compiled per call type, E-322)
function _open_further(op::OperationDecl, @nospecialize(tt))
    ps = tt.parameters::Core.SimpleVector
    for i in 1:length(ps)
        i != op.receiver && !isconcretetype(ps[i]) && return true
    end
    return false
end
# whether a serving method's argument at the receiver's position is untyped (`Any`)
function _untyped_receiver(m::Method, op::OperationDecl)
    sig = Base.unwrap_unionall(m.sig)
    (sig isa DataType && op.receiver + 1 <= length(sig.parameters)) || return false
    p = sig.parameters[op.receiver + 1]
    return _upper(Base.unwrapva(p)) === Any
end
function _first_serving(@nospecialize(T), world::UInt, covers::Bool = true)
    ms = Base._methods_by_ftype(T, -1, world)
    ms isa Vector || return nothing
    for match in ms
        m = (match::Core.MethodMatch).method
        _is_trait_method(m) && continue
        (match.fully_covers || !covers) || continue
        return m
    end
    return nothing
end

# A kept form's forwarding method: marked by the definition that makes it, or a joint method that does the same, `-(a::Dynamic{<:All{X, Y}},
# b::Float64) = unwrap(a) - b`: what a reader writes where two traits state one operation (traits §6.3) forwards to the member as each of the
# two does. A joint method that does anything else is a method like any other
_is_kept_forwarding(m::Method) = !isdefined(m, :generator) && (_has_meta(Base.uncompressed_ast(m), :kept_forwarding) || _is_joint_forwarding(m))
function _is_joint_forwarding(m::Method)
    ps = (Base.unwrap_unionall(m.sig)::DataType).parameters
    f = ps[1]
    (f isa DataType && isdefined(f, :instance) && !m.isva) || return false
    joints = 0
    for i in 2:length(ps)
        _is_joint(ps[i]) && (joints += 1)
    end
    joints == 0 && return false
    code = (Base.uncompressed_ast(m)::Core.CodeInfo).code
    ret = code[end]
    c = ret isa Core.ReturnNode && isdefined(ret, :val) ? _code_at(code, ret.val) : nothing
    (c isa Expr && c.head === :call && length(c.args) == length(ps) && _code_value(code, c.args[1]) === f.instance) || return false
    for i in 2:length(ps)
        x = _code_at(code, c.args[i])
        if _is_joint(ps[i])
            x isa Expr && x.head === :call && length(x.args) == 2 && _code_value(code, x.args[1]) === unwrap || return false
            x = x.args[2]
        end
        x === Core.SlotNumber(i) || x === Core.Argument(i) || return false
    end
    # (nothing else runs)
    calls = 0
    for x in code
        if x isa Expr
            x.head === :call ? (calls += 1) : x.head === :meta || return false
        else
            x isa GlobalRef || x isa Core.ReturnNode || x === nothing || return false
        end
    end
    return calls == 1 + joints
end
# a kept form at an intersection of traits, `Dynamic{<:All{X, Y}}`
function _is_joint(@nospecialize(p))
    u = Base.unwrap_unionall(p)
    (u isa DataType && (u.name === _KEPT_NAMES[1] || u.name === _KEPT_NAMES[2])) || return false
    v = u.parameters[1]
    return v isa TypeVar && _is_meet(v.ub)
end
# the statement that makes a value of lowered code, and the constant that it is
_code_at(code::Vector{Any}, @nospecialize(x)) = (while x isa Core.SSAValue; x = code[x.id]; end; x)
function _code_value(code::Vector{Any}, @nospecialize(x))
    y = _code_at(code, x)
    return y isa GlobalRef ? (isconst(y.mod, y.name) ? getglobal(y.mod, y.name) : nothing) : y
end

# a trait's own method: a default's method at the trait, which calls _fwd on its receiver, and a kept form's
# forwarding method (lowering §2); no other method is either
const _IS_TRAIT_METHOD = IdDict{Method,Bool}()
function _is_trait_method(m::Method)
    v = get(_IS_TRAIT_METHOD, m, nothing)
    v === nothing || return v::Bool
    r = false
    for s in _code_refs(m)              # a loop here, not `any` over a `Vector{Any}` in Base's code (W-167)
        if s isa GlobalRef && s.mod === TraitWorld && s.name === :_fwd
            r = true
            break
        end
    end
    r = r || _is_kept_forwarding(m)
    _IS_TRAIT_METHOD[m] = r
    return r
end
function _code_refs(m::Method)
    isdefined(m, :generator) && return Any[]      # a generated method has no lowered code of its own
    src = Base.uncompressed_ast(m)
    out = Any[]
    for st in src.code
        st isa GlobalRef && push!(out, st)
        st isa Expr && _collect_refs!(out, st)
    end
    return out
end
_collect_refs!(out, ex::Expr) = (for a in ex.args; a isa GlobalRef ? push!(out, a) : a isa Expr && _collect_refs!(out, a); end; out)

function _declared(op::OperationDecl, c::Contract)
    parts = String[]
    for (n, ty) in op.args
        push!(parts, ty === nothing ? string(n) : string(n, "::", ty)::String)
    end
    return string(op.name, "(", join(parts, ", "), ")::", op.result)::String
end

function _near(op::OperationDecl, @nospecialize(R))
    ms = Method[]
    for m in methods(op.f)
        _is_trait_method(m) && continue
        ps = (Base.unwrap_unionall(m.sig)::DataType).parameters
        op.receiver + 1 <= length(ps) || continue
        p = ps[op.receiver + 1]
        p isa Type && !Base.has_free_typevars(p) && typeintersect(R, p) !== Union{} && push!(ms, m)
    end
    isempty(ms) && return ""
    strs = String[]
    for m in ms
        push!(strs, _runtime_site(string, m)::String)     # Base prints the method: the user's types (W-167)
    end
    return "; its methods there: " * join(strs, "; ")
end

# Declared fields (traits §4.3): present, typed, writable where declared so.
function _check_fields!(problems, c::Contract, env, S::DataType)
    for f in c.fields
        declared = try _eval_in(c, f.type, env, S) catch; nothing end
        declared isa Type || continue
        # a field named by an input is the property at the input's value (`HasProperty{:ps, R}`: `x.ps`)
        name = f.name in c.inputs ? get(env, f.name, nothing) : f.name
        name isa Symbol || continue
        if _has_own_getproperty(S)
            rt = Base.infer_return_type(_getprop_at(name), (S,))
            rt <: declared || push!(problems, "getproperty(::$S, :$(name)) infers $rt, not the declared $(f.type) = $declared")
            continue
        end
        if !hasfield(S, name)
            push!(problems, "the field $(name)::$(f.type) is missing: $S stores $(join(fieldnames(S), ", "))")
            continue
        end
        stored = fieldtype(S, name)
        if f.isconst
            stored <: declared || push!(problems, "the field $(name) is stored as $stored, not as the declared $declared")
        else
            ismutabletype(S) || (push!(problems, "the field $(name) is writable through the trait, but $S is immutable: declare it @const"); continue)
            isconst(S, name) && (push!(problems, "the field $(name) is const in $S, but writable through the trait: declare it @const"); continue)
            stored == declared || push!(problems, "the writable field $(name) is stored as $stored; the trait declares $declared")
        end
    end
end

"`getproperty` at the constant name `n`, as a call `x.n` infers it"
struct _GetPropAt{n} end
(::_GetPropAt{n})(x) where {n} = getproperty(x, n)
_getprop_at(name::Symbol) = _GetPropAt{name}()
_has_own_getproperty(@nospecialize(S)) = which(getproperty, Tuple{S, Symbol}).module !== Base

# A member that joins a supertrait by a membership of its own serves it the same way (traits §4.5).
function _agree!(problems, sc::Contract, @nospecialize(sinst), @nospecialize(S), how::How)
    S isa DataType || return
    S <: sinst || return
    theirs = _fwd_method(S, bare(sc.trait))
    mine = how.by
    theirfield = theirs === nothing ? nothing : _fwd_field(theirs)
    theirfield === mine ||
        push!(problems, "$S is a member of $(bare(sc.trait)) already, served $(theirfield === nothing ? "by its own methods" : "by the field $theirfield"), not $(mine === nothing ? "by its own methods" : "by the field $mine")")
end

# the method of _fwd for (S, X) other than the fallback and Dynamic's, or nothing
function _fwd_method(@nospecialize(S), @nospecialize(Xb))
    m = which(_fwd, Tuple{S, Type{Xb}})
    return m.sig === Tuple{typeof(_fwd), Any, Type} ? nothing : m
end
_fwd_field(m::Method) = get(_FWD_FIELDS, m, nothing)
const _FWD_FIELDS = IdDict{Method,Symbol}()
