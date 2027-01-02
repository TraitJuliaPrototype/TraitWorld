# What is known of a call of Julia's function at an open value (part of the bounds check, bounds.jl). Julia's code is no contract, so it is not read
# there. The ownership of Base's functions (compiler §1.2; traits §12.2) and the rows Base declares at its own containers say much; the rest is said here,
# once for each function: what a call is, where Base's own method is the only one that may take it.
# - Taking a tuple apart, and Base's default for a field: no package has a method there, so the call is the builtin it is.
# - Storing in a container: a function whose owner declared that the value does not count (`setindex!(x, v, i...)`: `x` alone)
#   takes any value, and converts it to what the container holds. So a value outside the row's place is asked as that conversion.
# - A row that states where it calls the code it is given: the code is read there.
# - A method of the module's own for its own type (`push!(b::RingBuffer{T}, x)`): the module's call, as one of its own functions is.
# - A constructor of Julia's states its result by its name (`made_of`, where its type's parameters are what it holds).
# - A call that is another call (`x > y`, `oftype(x, y)`), and one made of further calls on parts or items (`v == w`, `sum(f, v)`, `sort(v)`):
#   those are asked (`passes_on`, `by_shape`, `by_parts`, `by_items`), each as any call at an open value is.
# A call that none of these says is refused at its line (`unstated!`).

# whether a call of Julia's function runs the module's own methods alone: each argument that counts for whose a method is (compiler §1.2) is of
# a known type, and every method that may take the call for some type under the bound is the module's
function own_there(st::State, @nospecialize(atype))
    ps = (Base.unwrap_unionall(atype)::DataType).parameters
    mask = CC.owner_arguments(ps[1])
    for i in 2:length(ps)
        CC.argument_counts(mask, i - 1) || continue
        t = Base.unwrapva(ps[i])
        CC.isType(t) && t.parameters[1] isa DataType && (t = t.parameters[1])
        (isconcretetype(t) || t <: Tuple) && !isstandin(st, t) && !is_box_type(t) || return false
    end
    return all_own(st, matches(under_bound(st, atype)[3]))
end
all_own(st::State, ms) = ms isa Vector && !isempty(ms) && all(mm -> within((mm::Core.MethodMatch).method.module, st.root), ms)
# (a tuple of any length, all of one type: the rest of a call's arguments, `x::T...`)
long_tuple(@nospecialize(t)) = t isa DataType && t.name === Tuple.name && !Base.has_free_typevars(t) && length(t.parameters) == 1 && Base.isvarargtype(t.parameters[1])
# whether a type is a tuple whose length and elements the call knows, each a type or a stand-in
known_tuple(@nospecialize(t)) = t isa DataType && t.name === Tuple.name && !Base.has_free_typevars(t) && !any(p -> p isa Core.TypeofVararg, t.parameters)
is_index(@nospecialize(a)) = !(a isa Core.TypeofVararg) && (t = widenconst(a); t !== Union{} && t <: Integer)
# the default method of a function at `sig`, where it is all that may take the call for some type under the bound
function only_default(st::State, @nospecialize(atype), m::Method)
    ms = matches(under_bound(st, atype)[3])
    return ms isa Vector && length(ms) == 1 && (ms[1]::Core.MethodMatch).method === m
end
isa_name(@nospecialize(t), @nospecialize(w)) = t isa DataType && t.name === (Base.unwrap_unionall(w)::DataType).name
# whether every method that may take the call for some type under the bound is Julia's
julias_alone(st::State, @nospecialize(atype)) = (ms = matches(under_bound(st, atype)[3]); ms isa Vector && !isempty(ms) && all(mm -> is_julias((mm::Core.MethodMatch).method.module), ms))
const DEFAULTS = Dict{Tuple{Any,Any},Method}()
default_method(@nospecialize(f), @nospecialize(sig)) = get!(() -> Base.which(f, sig), DEFAULTS, (f, sig))

function settled_by_owner(interp::BoundsInterp, st::State, sv, @nospecialize(kft), @nospecialize(fm), @nospecialize(atype), arginfo::CC.ArgInfo,
                          si::CC.StmtInfo, max_methods::Int)
    argtypes = arginfo.argtypes
    n = nargs(argtypes)
    r = n >= 2 ? as_builtin(interp, st, sv, kft, atype, argtypes, n) : nothing
    if r !== nothing
        mark!(st, sv, :builtin)
        row!(st, sv, :builtin, atype)
        r === Union{} && fault!(st, sv, :nomethod, fm, Msg("a call that raises at every type under the bound: ", atype))
        return done(r)
    end
    # the write of a field, by Base's default: the value converted to the field's type, which is the call's result
    if kft === typeof(setproperty!) && n == 4 && !isstandin(st, widenconst(argtypes[2])) && !is_box(argtypes[2]) &&
       only_default(st, atype, default_method(setproperty!, Tuple{Any, Symbol, Any}))
        T = named_field(argtypes[2:4])
        S = widenconst(argtypes[2])
        (T === nothing || !ismutabletype(S) || Base.isconst(S, argtypes[3].val)) && return nothing
        mark!(st, sv, :builtin)
        row!(st, sv, :builtin, atype)
        ask_below(st, widenconst(argtypes[4]), T) && return done(argtypes[4])
        return converted_to(interp, st, sv, T, argtypes[4], si, max_methods)
    end
    # (a constructor states its result by its name: a type of Julia's called makes one of it, of values it converts. A function given to one goes where its type says)
    if kft isa DataType && kft.name === Type.body.name && (X = kft.parameters[1]; X isa DataType && isconcretetype(X) && is_julias(X.name.module))
        unsaid, st.unsaid = st.unsaid, false
        r = unsaid ? nothing : by_items(interp, st, sv, kft, atype, argtypes, max_methods)
        r === nothing || return r
        given = first_given(st, kft, argtypes)
        C = held_by(st, X, argtypes[2:end])
        (given === nothing || names(X, given) || X === Task) && C !== nothing || return nothing
        mark!(st, sv, :declared)
        row!(st, sv, :declared, atype)
        settles!(interp, st, sv, fm, atype)
        # (a task calls its code with no argument; what the code returns is in no type of the task)
        q = X === Task && given !== nothing ? Any[argtypes[2:2]] : Any[Any[Const(convert), Const(E), V] for (E, V) in C if !ask_below(st, V, E)]
        isempty(q) && return done(X)
        return in_turn(rs -> length(rs) < length(q) ? q[length(rs)+1] : X, interp, st, sv, argtypes, atype, max_methods)
    end
    r = made_of(st, kft, atype, argtypes)
    if r !== nothing && julias_alone(st, atype)
        mark!(st, sv, :builtin)
        row!(st, sv, :builtin, atype)
        return done(r)
    end
    # a wrapper of a callable value of the module's own, and `x^2`: the call it is
    f = passes_on(st, kft, atype, argtypes)
    if f !== nothing
        mark!(st, sv, :builtin)
        row!(st, sv, :builtin, atype)
        # (a test of a variable says of it what the test it is does)
        fargs = f[1] isa Const && f[1].val === (===) && arginfo.fargs isa Vector{Any} ? Any[nothing, arginfo.fargs[2], nothing] : nothing
        return CC.abstract_call(interp, CC.ArgInfo(fargs, f), CC.StmtInfo(true, false), sv, max_methods)
    end
    r = by_steps(interp, st, sv, kft, atype, argtypes, max_methods)
    r === nothing || return r
    st.sv = sv
    # (a value the row's place takes as it is needs none of this: the declaration answers it)
    by_declaration(interp, st, sv, atype, argtypes) === nothing || return nothing
    stored = stored_values(st, kft, argtypes)
    stored === nothing && return nothing
    args = copy(argtypes)
    foreach(x -> args[x[1]+1] = x[2], stored)
    at = CC.argtypes_to_type(args)
    d = by_declaration(interp, st, sv, at, args)
    if d === nothing && !holds_standin(st, at)
        # (a container of known items: each value converted, then the build's question at the types that are stored)
        mark!(st, sv, :builtin)
        row!(st, sv, :builtin, atype)
        q = Any[stored, args, argtypes]
        return in_turn(rs -> length(rs) < length(q[1]) ? Any[Const(convert), Const(q[1][length(rs)+1][2]), q[3][q[1][length(rs)+1][1]+1]] :
                             length(rs) == length(q[1]) ? q[2] : rs[end], interp, st, sv, argtypes, atype, max_methods)
    end
    d === nothing && return nothing
    mark!(st, sv, :declared)
    row!(st, sv, :declared, atype)
    ask_declared!(st, kft, at)
    ask_owner!(st, sv, fm, at)
    settles!(interp, st, sv, fm, at)
    call = done(d)
    for (i, T) in stored
        c = converted_to(interp, st, sv, T, argtypes[i+1], si, max_methods)
        call = CC.Future{CC.CallMeta}((_, interp, sv) -> done(d)[], c, interp, sv)
    end
    return call
end
converted_to(interp::BoundsInterp, st::State, sv, @nospecialize(T), @nospecialize(a), si::CC.StmtInfo, max_methods::Int) =
    CC.abstract_call_gf_by_type(interp, convert, CC.ArgInfo(nothing, Any[Const(convert), Const(T), a]), si, Tuple{typeof(convert), Type{T}, widenconst(a)}, sv, max_methods)

# a tuple is Julia's whatever it holds, and a `Pair` where Base's method is the only one: read as the builtin it is
function as_builtin(interp::BoundsInterp, st::State, sv, @nospecialize(kft), @nospecialize(atype), argtypes::Vector{Any}, n::Int)
    t = widenconst(argtypes[2])
    # (a call's keywords without those the callee takes, which Julia writes in a method with keywords)
    if kft === typeof(Base.structdiff) && n == 3 && (N = nt_names(t)) !== nothing && (K = nt_types(t)) isa DataType && CC.isType(widenconst(argtypes[3])) &&
       (M = nt_names(widenconst(argtypes[3]).parameters[1])) !== nothing
        ks = Int[k for k in eachindex(N) if !(N[k] in M)]
        return NamedTuple{Tuple(Symbol[N[k] for k in ks]), Tuple{Any[K.parameters[k] for k in ks]...}}
    end
    kft === typeof(isempty) && n == 2 && (N = nt_names(t)) !== nothing && return Const(isempty(N))
    # (two of them joined, the second's where both have a name)
    if kft === typeof(merge) && n == 3 && (N = nt_names(t)) !== nothing && (K = nt_types(t)) isa DataType && (u = widenconst(argtypes[3]); M = nt_names(u)) !== nothing && (L = nt_types(u)) isa DataType
        at(k) = (i = findfirst(==(k), M); i === nothing ? K.parameters[findfirst(==(k), N)] : L.parameters[i])
        ks = Base.merge_names(N, M)
        return NamedTuple{ks, Tuple{Any[at(k) for k in ks]...}}
    end
    # (the value a `Ref` made by `Ref(x)` holds)
    kft === typeof(getindex) && n == 2 && isa_name(Base.unwrap_unionall(t), Base.RefValue) && only_default(st, atype, default_method(getindex, Tuple{Base.RefValue{Int}})) &&
        return CC.builtin_tfunction(interp, getfield, Any[argtypes[2], Const(:x)], sv)
    pair = isa_name(Base.unwrap_unionall(t), Pair)
    (pair || t isa DataType && t.name === Tuple.name && !Base.has_free_typevars(t)) || return nothing
    if kft === typeof(getindex) && n == 3 && is_index(argtypes[3])
        pair && !only_default(st, atype, default_method(getindex, Tuple{Pair, Int})) && return nothing
        return CC.builtin_tfunction(interp, getfield, argtypes[2:3], sv)
    elseif kft === typeof(Base.indexed_iterate) && 3 <= n <= 4 && is_index(argtypes[3])
        pair && !only_default(st, atype, default_method(Base.indexed_iterate, n == 4 ? Tuple{Pair, Int, Int} : Tuple{Pair, Int})) && return nothing
        x = CC.builtin_tfunction(interp, getfield, argtypes[2:3], sv)
        return x === Union{} ? Union{} : CC.tuple_tfunc(CC.typeinf_lattice(interp), Any[x, Int])
    end
    pair && return nothing
    kft === Type{Base.IteratorSize} && n == 2 && return Base.HasLength
    # (its places, as an array's)
    n == 2 && (kft === typeof(eachindex) || kft === typeof(keys)) && return Base.OneTo{Int}
    n == 2 && !known_tuple(t) && (kft === typeof(firstindex) || kft === typeof(lastindex)) && return Int
    # (a tuple of any length; of its items where all are of one type)
    if !known_tuple(t)
        kft === typeof(length) && n == 2 && return Int
        kft === typeof(isempty) && n == 2 && return Bool
        kft === typeof(first) && n == 2 && return CC.builtin_tfunction(interp, getfield, Any[argtypes[2], Const(1)], sv)
        long_tuple(t) || return nothing
        x = Base.unwrapva(t.parameters[1])
        return kft === typeof(iterate) && n <= 3 ? Union{Nothing, Tuple{x, Int}} : kft === typeof(last) && n == 2 ? x : nothing
    end
    k = length(t.parameters)
    n == 2 && (kft === typeof(length) || kft === typeof(lastindex)) && return Const(k)
    n == 2 && kft === typeof(firstindex) && return Const(1)
    kft === typeof(isempty) && n == 2 && return Const(k == 0)
    kft === typeof(reverse) && n == 2 && return Tuple{reverse(Any[t.parameters...])...}
    if kft === typeof(iterate) && n <= 3 && (n == 2 || is_index(argtypes[3]))
        i = n == 2 ? 1 : argtypes[3] isa Const ? argtypes[3].val : nothing
        i === nothing || return 1 <= i <= k ? Tuple{t.parameters[i], Int} : Nothing
        return k == 0 ? Nothing : Union{Nothing, Any[Tuple{p, Int} for p in t.parameters]...}
    elseif (kft === typeof(first) || kft === typeof(last)) && n == 2
        return k == 0 ? Union{} : t.parameters[kft === typeof(first) ? 1 : k]
    end
    return nothing
end

# **What Base makes of values it is given:** a struct whose type parameters are the types of what it holds. The code it is given
# stands in that type, and is asked where the struct goes. A value of the type `T` a variable stands for may be of a type below it (`T` is
# `Any`, of a `Vector{Any}`'s item), so the parameter is one below `T` there. A type given as a value is kept as `Type{X}`: not stated.
exact(st::State, @nospecialize(t)) = known_tuple(t) ? all(p -> exact(st, p), t.parameters) : isconcretetype(t) && !isstandin(st, t) && !(t <: Type)
# the type `X{ts...}` of a value made of values of these types
function of_types(st::State, @nospecialize(X), ts::Vector{Any})
    vs = TypeVar[]
    ps = Any[exact(st, t) ? t : (push!(vs, TypeVar(:E, t)); vs[end]) for t in ts]
    return foldr((v, T) -> UnionAll(v, T), vs; init = X{ps...})
end
# (a tuple with a value of one of several types: each)
function tuples_of(@nospecialize(T))
    out = Any[Any[]]
    for p in T.parameters
        us = Base.uniontypes(p)
        length(out) * length(us) > 4 && return Any[T]
        out = Any[Any[t; u] for t in out for u in us]
    end
    return Any[Tuple{t...} for t in out]
end
# what a container of Julia's, called with these values, converts: `(the type it holds, the value's)`; `nothing`: not known (a container given to it, `by_items`)
function held_by(st::State, X::DataType, args::Vector{Any})
    ts = Any[widenconst(Base.unwrapva(a)) for a in args]
    of(Es, Vs) = Tuple{Any,Any}[(E, open_vars(V)) for (E, V) in zip(Es, Vs)]
    (isa_name(X, Pair) || isa_name(X, Base.RefValue)) && return length(ts) == length(X.parameters) ? of(X.parameters, ts) : of((), ())
    if isa_name(X, Array)
        length(ts) == 1 && ts[1] !== Union{} && ts[1] <: AbstractArray || return of(X.parameters, Any[t for t in ts[1:min(end, 1)] if t <: Union{Nothing, Missing}])
        S = isstandin(st, ts[1]) ? get(st.bound, ts[1], Any) : ts[1]
        Vs = Base.unwrap_unionall(S) isa DataType ? held(S, AbstractArray) : Any[]
        return isempty(Vs) ? nothing : of(X.parameters[1:1], Vs)
    elseif isa_name(X, Dict) || isa_name(X, IdDict)
        ps = Any[Base.unwrap_unionall(t) for t in ts]
        return all(p -> isa_name(p, Pair), ps) ? reduce(vcat, Any[of(X.parameters, p.parameters) for p in ps]; init = of((), ())) : nothing
    elseif isa_name(X, Set)
        return isempty(ts) ? of((), ()) : nothing
    elseif X.name === Tuple.name && length(ts) == 1
        t = ts[1]
        return known_tuple(t) ? of(X.parameters, t.parameters) : isa_name(t, Array) ? Tuple{Any,Any}[(E, t.parameters[1]) for E in X.parameters] : nothing
    end
    return of((), ())
end
const FIX2 = Any[typeof(f) for f in (isequal, ==, !=, <, <=, >, >=, in, ∉, startswith, endswith)]
function made_of(st::State, @nospecialize(kft), @nospecialize(atype), argtypes::Vector{Any})
    # (`X[a, b]`: Base's method at any type gives a `Vector{X}`, of items that are each an `X`)
    if kft === typeof(getindex) && length(argtypes) >= 2 && !(argtypes[2] isa Core.TypeofVararg) && widenconst(argtypes[2]) <: Type && (X = target_of(argtypes[2])) !== Any && !Base.has_free_typevars(X)
        return all(a -> ask_below(st, widenconst(Base.unwrapva(a)), X), argtypes[3:end]) ? Vector{X} : nothing
    end
    # (`[x]`: of what the one item is)
    if kft === typeof(Base.vect) && length(argtypes) == 2 && !(argtypes[2] isa Core.TypeofVararg) && (T = widenconst(argtypes[2]); T !== Any && !(T <: Type) && !exact(st, T))
        return Vector{E} where {E <: T}
    end
    ts = Any[]
    for i in 2:length(argtypes)
        argtypes[i] isa Core.TypeofVararg && return nothing
        t = widenconst(argtypes[i])
        # (a pair of any values, `k => string(v)`: its parameters are their types)
        (kft === Type{Pair} && !(t isa Union || t <: Type)) || (isconcretetype(t) || known_tuple(t) || long_tuple(t)) && !(t <: Type) || return nothing
        push!(ts, t)
    end
    n = length(ts)
    isempty(ts) && return nothing
    if kft === typeof(fill) || CC.isType(kft) && (X = kft.parameters[1]; X isa UnionAll && X.body isa DataType && X <: Array && !(X.body.parameters[1] isa TypeVar)) && ts[1] === UndefInitializer
        # (an array of so many dimensions, given one by one or as a tuple: of one value, or `Array{X}(undef, size(a))`)
        N = n == 2 && ts[2] isa DataType && ts[2] <: Tuple{Vararg{Int}} && known_tuple(ts[2]) ? length(ts[2].parameters) : all(t -> t === Int, ts[2:end]) ? n - 1 : return nothing
        return kft === typeof(fill) ? of_types(st, Array{E, N} where {E}, ts[1:1]) : X{N}
    end
    n == 1 && kft === typeof(Iterators.reverse) && return of_types(st, Iterators.Reverse, ts)
    if n == 1 && kft === typeof(skipmissing)
        # (an array of `Option`s: what they hold; of any type that may be one: not known)
        O = isa_name(ts[1], Array) ? ts[1].parameters[1] : nothing
        isa_name(O, Base.Option) && return Base.SkipMissing{Base._PlainCells{O.parameters[1], ts[1].parameters[2], ts[1]}}
        return only_default(st, atype, default_method(skipmissing, Tuple{Any})) ? of_types(st, Base.SkipMissing, ts) : nothing
    end
    n == 2 && kft in (typeof(Iterators.take), typeof(Iterators.drop)) && ts[2] === Int && return of_types(st, kft === typeof(Iterators.take) ? Iterators.Take : Iterators.Drop, ts[1:1])
    n == 1 && any(f -> f === kft, FIX2) && return of_types(st, Base.Fix2{kft}, ts)
    if CC.isType(kft)
        X = kft.parameters[1]
        n == 1 && isa_name(Base.unwrap_unionall(X), NamedTuple) && (N = nt_names(X)) !== nothing && known_tuple(ts[1]) && length(ts[1].parameters) == length(N) && nt_types(X) === Tuple &&
            return Union{Any[NamedTuple{N, T} for T in tuples_of(ts[1])]...}
        n == 2 && X === Pair && return of_types(st, Pair, ts)
        n == 1 && X === Ref && return of_types(st, Base.RefValue, ts)
        n == 1 && X === Some && return of_types(st, Some, ts)
        n == 1 && isa_name(X, Ref) && ask_below(st, ts[1], X.parameters[1]) && return Base.RefValue{X.parameters[1]}
        n == 2 && X isa DataType && X.name === (Base.unwrap_unionall(Pair)::DataType).name && isconcretetype(X) && ask_below(st, ts[1], X.parameters[1]) && ask_below(st, ts[2], X.parameters[2]) && return X
        n == 2 && X === Base.Generator && return of_types(st, Base.Generator, Any[ts[2], ts[1]])
        n == 2 && X === Iterators.Filter && return of_types(st, Iterators.Filter, ts)
        n == 1 && X === Iterators.Flatten && return of_types(st, Iterators.Flatten, ts)
        # (the box of a member)
        n == 1 && is_box_type(X) && !Base.has_free_typevars(X) && isempty(TW._signatures_of(X.parameters[1])) && ask_below(st, ts[1], X.parameters[1]) && !is_box_type(ts[1]) && return X
        return nothing
    end
    n == 1 && kft === typeof(enumerate) && return of_types(st, Iterators.Enumerate, ts)
    kft === typeof(zip) && all(t -> exact(st, t), ts) && return Iterators.Zip{Tuple{ts...}}
    n == 1 && kft === typeof(Iterators.flatten) && return of_types(st, Iterators.Flatten, ts)
    kft === typeof(Iterators.product) && all(t -> exact(st, t), ts) && return Iterators.ProductIterator{Tuple{ts...}}
    n == 2 && kft === typeof(Iterators.filter) && return of_types(st, Iterators.Filter, ts)
    kft === typeof(Base.vect) && all(t -> t === ts[1], ts) && return exact(st, ts[1]) ? Vector{ts[1]} : Vector{E} where {E <: ts[1]}
    return nothing
end
# the call a call of Julia's is: of a wrapper's function, of what `isequal(x)` made, of a question of a value's type (`eltype(x)`), of a conversion, of `^` at a literal power (a number of the machine's excepted)
const OF_TYPE = Any[typeof(eltype), typeof(ndims), typeof(keytype), typeof(valtype)]
function passes_on(st::State, @nospecialize(kft), @nospecialize(atype), argtypes::Vector{Any})
    if nargs(argtypes) == 2 && any(f -> f === kft, OF_TYPE) && !(argtypes[2] isa Core.TypeofVararg)
        T = widenconst(argtypes[2])
        return exact(st, T) && julias_alone(st, atype) ? Any[Const(kft.instance), Const(T)] : nothing
    end
    # (`oftype(x, y)` is `convert(typeof(x), y)`, and `convert(T, n)` of a number to a number type with Base's method alone is `T(n)`)
    if kft === typeof(oftype) && nargs(argtypes) == 3 && !(argtypes[3] isa Core.TypeofVararg) && only_default(st, atype, default_method(oftype, Tuple{Any, Any}))
        T = widenconst(argtypes[2])
        return isconcretetype(T) && !isstandin(st, T) && !(T <: Type) ? Any[Const(convert), Const(T), argtypes[3]] : nothing
    end
    if kft === typeof(convert) && nargs(argtypes) == 3 && (T = target_of(argtypes[2]); T isa DataType && T <: Number && isconcretetype(T) && !isstandin(st, T)) &&
       (S = widenconst(argtypes[3]); S <: Number && isconcretetype(S) && S !== T) && only_default(st, atype, default_method(convert, Tuple{Type{BigFloat}, Int}))
        return Any[Const(T), argtypes[3]]
    end
    n = nargs(argtypes)
    if n == 3 && (kft === typeof(>) || kft === typeof(>=)) && only_default(st, atype, default_method(kft.instance, Tuple{Any, Any}))
        return Any[Const(kft === typeof(>) ? (<) : (<=)), argtypes[3], argtypes[2]]
    end
    n == 4 && kft === typeof(ifelse) && return Any[Const(Core.ifelse), argtypes[2:end]...]
    n == 2 && (kft === typeof(isnothing) || kft === typeof(ismissing)) && return Any[Const(===), argtypes[2], Const(kft === typeof(isnothing) ? nothing : missing)]
    kft isa DataType && kft.name === COMPILED && isconcretetype(kft) && !isempty(argtypes[2:end]) && return Any[kft.parameters[1]; argtypes[2:end]]
    kft <: Base.Fix2 && is_fix2(kft) && nargs(argtypes) == 2 && return item_call(kft, argtypes[2])
    if kft === typeof(Base.literal_pow) && nargs(argtypes) == 4 && widenconst(argtypes[2]) === typeof(^) && !(widenconst(argtypes[3]) <: Base.HWNumber)
        P = widenconst(argtypes[4])
        P isa DataType && P <: Val && isconcretetype(P) && P.parameters[1] isa Int && return Any[Const(^), argtypes[3], Const(P.parameters[1])]
    end
    return nothing
end

# **What Base does with the items of a container** (a comprehension, `sum(f, v)`, `map`, `for (i, x) in enumerate(v)`): the items are asked
# of the container (`iterate`, where it is none of Julia's own), the code is read at one item, and what it returns there is what the
# result is of. Each is a few lines of Julia's that say so, and no declaration can: the code's result is in no type of the call.
# What this cannot say (an item's type not known, a result of several types) is asked as without it.
code_at(@nospecialize(F)) = F isa DataType && isdefined(F, :instance) ? Const(F.instance) : F
const Zip, Enumerate = Iterators.Zip, Iterators.Enumerate
# Julia's own lazy containers, each of the containers it is made of
const LAZY = IdDict{Any,Any}(Zip => J -> J.parameters[1].parameters, Iterators.ProductIterator => J -> J.parameters[1].parameters, Iterators.Filter => J -> J.parameters[2:2],
    (W => (J -> J.parameters[1:1]) for W in (Enumerate, Base.Generator, Iterators.Flatten, Base.SkipMissing, Iterators.Reverse, Iterators.Take, Iterators.Drop))...)
lazy(@nospecialize(J)) = (for (W, parts) in LAZY; isa_name(J, W) && return (W, Any[parts(J)...]); end; nothing)
is_range(@nospecialize(J)) = J in (UnitRange{Int}, Base.OneTo{Int}, StepRange{Int,Int})
# The item and the state of a container, `(item, state)`: of Julia's own by what they are, its lazy ones taken apart, a comprehension's by its code at an item, any other's by its
# `iterate`. `ask(call...)` is a call's result, or, where it is not asked yet, the call (a `Vector{Any}`), which is handed up. `nothing`: not known
function items_of(ask, @nospecialize(J))
    isa_name(J, Array) && return (J.parameters[1], Int)
    long_tuple(J) && return (Base.unwrapva(J.parameters[1]), Int)
    is_range(J) && return (Int, Int)
    isa_name(J, Base._PlainCells) && return (Union{Missing, J.parameters[1]}, Any)
    J isa DataType && isconcretetype(J) || return nothing
    L = lazy(J)
    if L === nothing
        R = ask(Const(iterate), J)
        R isa Vector{Any} && return R
        R = CC.typesubtract(R, Nothing, 0)
        return R isa DataType && R <: Tuple && length(R.parameters) == 2 && !Base.isvarargtype(R.parameters[2]) ? (R.parameters[1], R.parameters[2]) : nothing
    end
    W, parts = L
    W === Iterators.Reverse && !(isa_name(parts[1], Array) || is_range(parts[1]) || parts[1] <: Tuple) && return nothing
    xs, ss = Any[], Any[]
    for K in parts
        x = items_of(ask, K)
        x isa Tuple || return x
        x[1] === Union{} && return (Union{}, Int)        # (no item: no code is run)
        push!(xs, x[1]); push!(ss, x[2])
    end
    W === Zip && return (Tuple{xs...}, Tuple{ss...})
    W === Iterators.ProductIterator && return (Tuple{xs...}, Any)
    X, S = xs[1], ss[1]
    W === Enumerate && return (Tuple{Int, X}, Tuple{Int, S})
    W === Base.SkipMissing && return (CC.typesubtract(X, Missing, 0), S)
    W === Iterators.Reverse && return (X, isa_name(parts[1], Array) ? Tuple{StepRange{Int,Int}, Int} : Any)
    W === Iterators.Take && return (X, Tuple{Int, S})
    W === Iterators.Drop && return (X, S)
    if W === Iterators.Flatten
        y = items_of(ask, X)
        return y isa Tuple ? (y[1], Any) : y
    end
    f = code_at(J.parameters[W === Base.Generator ? 2 : 1])
    isconcretetype(widenconst(f)) || is_fix2(widenconst(f)) || return nothing
    R = ask(item_call(f, X)...)
    R isa Vector{Any} && return R
    W === Base.Generator && return R === Union{} ? nothing : (R, S)
    return R === Bool ? (X, S) : nothing
end
# How many items there are, as Julia's `IteratorSize` says: `:length`, `:unknown`, or the number of dimensions; `nothing`: not known. Of a container of anybody's it is asked (`ask`, as above)
function size_of(@nospecialize(J), ask = nothing)
    isa_name(J, Array) && return J.parameters[2]
    is_range(J) && return 1
    J isa DataType && J <: AbstractArray && is_julias(J.name.module) && return ndims(J)
    isa_name(J, Iterators.PartitionIterator) && isa_name(J.parameters[1], Array) && return :length
    (J isa DataType && J.name === Tuple.name || any(W -> isa_name(J, W), (Dict, Set, Base.KeySet, Base.ValueIterator))) && return :length
    L = lazy(J)
    if L === nothing
        R = ask === nothing ? nothing : ask(Const(Base.IteratorSize), J)
        return R isa Vector{Any} ? R : R === Base.HasLength ? :length : R === Base.SizeUnknown ? :unknown : isa_name(R, Base.HasShape) && isconcretetype(R) ? R.parameters[1] : nothing
    end
    W, parts = L
    W in (Iterators.Filter, Base.SkipMissing) && return :unknown
    if W === Iterators.Flatten      # (of tuples it may be known)
        X = isa_name(parts[1], Array) ? parts[1].parameters[1:1] : known_tuple(parts[1]) ? parts[1].parameters : nothing
        return isa_name(parts[1], Base.Generator) || X !== nothing && all(x -> isa_name(x, Array), X) ? :unknown : nothing
    end
    ss = Any[]
    for K in parts
        N = size_of(K, ask)
        N === nothing || N isa Vector{Any} ? (return N) : push!(ss, N)
    end
    isempty(ss) && return nothing
    W === Iterators.ProductIterator && return :unknown in ss ? :unknown : sum(s -> s === :length ? 1 : s, ss)
    W in (Iterators.Take, Iterators.Drop) && return ss[1] === :unknown ? :unknown : :length
    return foldr((a, b) -> a === b ? a : :unknown in (a, b) || !(:length in (a, b)) ? :unknown : :length, ss)
end
# (Julia's own, whose item type is the item's: no code is run for it)
made_by_code(@nospecialize(J)) = (L = lazy(J); L !== nothing && (L[1] === Base.Generator || any(made_by_code, L[2])))
of_long(@nospecialize(J)) = long_tuple(J) || (L = lazy(J); L !== nothing && any(of_long, L[2]))
# the code at an item (what `isequal(x)` made: the call it is)
is_fix2(@nospecialize(F)) = isa_name(Base.unwrap_unionall(F), Base.Fix2) && isconcretetype(fieldtype(F, :f))
item_call(@nospecialize(f), @nospecialize(X)) = (F = widenconst(f); is_fix2(F) ? Any[code_at(fieldtype(F, :f)), X, fieldtype(F, :x)] : Any[f, X])
# the type of a place in a container: of an array's item
place_in(@nospecialize(J)) = isa_name(J, Array) && J.parameters[2] !== 1 ? CartesianIndex{J.parameters[2]} : Int
code_type(@nospecialize(f)) = f === nothing ? nothing : widenconst(f)
# The array of what the code `F` gives at items of type `X`, each an `R`: its item type is one below `R`. With no item it is what Julia infers of
# the code, `Union{}` too, at a member where the code always raises. (The limit, 1105: where a variable stands for an abstract type,
# `Vector{Any}`, Julia joins the items' types, and the join may be above `R`.)
function collected(st::State, @nospecialize(F), @nospecialize(X), @nospecialize(R), dims, max_methods::Int)
    R <: Type && return nothing
    exact(st, R) || return Array{E, dims} where {E <: R}
    F === nothing && return Array{R, dims}
    rt = widenconst(julia_rt(st, first(generalized(st, Tuple{F, X})), max_methods))
    return rt === R ? Union{Array{Union{}, dims}, Array{R, dims}} : Array{E, dims} where {E <: R}
end
const SMALL = Union{Bool, Int8, Int16, Int32, UInt8, UInt16, UInt32}
# what each function does with the items: `:fold` with the operation it names, `:left` and `:reduce` with one it is given, `:order` by `isless`
const BY_ITEMS = IdDict{Any,Symbol}(Type{Dict} => :dict, Type{Set} => :set, typeof(only) => :item, typeof(first) => :item, typeof(cumsum) => :scan, typeof(accumulate) => :scan, typeof(iterate) => :iterate, typeof(collect) => :collect, typeof(map) => :map, typeof(foreach) => :foreach, typeof(any) => :test, typeof(all) => :test,
    typeof(count) => :count, typeof(filter) => :filter, typeof(findfirst) => :first, typeof(findlast) => :first, typeof(findall) => :findall, typeof(join) => :join,
    typeof(sum) => :fold, typeof(prod) => :fold, typeof(maximum) => :fold, typeof(minimum) => :fold, typeof(foldl) => :left, typeof(mapfoldl) => :left, typeof(reduce) => :reduce, typeof(mapreduce) => :reduce,
    typeof(ntuple) => :ntuple, typeof(filter!) => :filter, typeof(extrema) => :order, typeof(findmax) => :order, typeof(findmin) => :order,
    typeof(sort) => :order, typeof(sort!) => :order, typeof(issorted) => :order, typeof(sortperm) => :order, typeof(partialsort) => :order, typeof(argmax) => :order, typeof(argmin) => :order,
    typeof(searchsortedfirst) => :order, typeof(searchsortedlast) => :order, typeof(searchsorted) => :order,
    typeof(unique) => :each, typeof(unique!) => :each, typeof(allunique) => :each, typeof(allequal) => :each)
const ORDERED = Any[typeof(f) for f in (sort, sort!, sortperm, issorted, partialsort, searchsortedfirst, searchsortedlast, searchsorted)]
const FOLDS = IdDict{Any,Any}(typeof(sum) => +, typeof(prod) => *, typeof(maximum) => isless, typeof(minimum) => isless)
function by_items(interp::BoundsInterp, st::State, sv, @nospecialize(kft), @nospecialize(atype), argtypes::Vector{Any}, max_methods::Int)
    what, into = get(BY_ITEMS, kft, nothing), nothing
    # (`Set{T}(c)`, `Dict{K,V}(c)`: each item converted to what the container holds)
    if CC.isType(kft) && (X = kft.parameters[1]; isconcretetype(X) && any(W -> isa_name(X, W), (Dict, IdDict, Set)))
        what, into = isa_name(X, Set) ? :set : :dict, Any[X.parameters...]
    end
    # (`append!(v, c)`: as well)
    kept = CC.isType(kft) ? kft.parameters[1] : nothing
    if kft in (typeof(append!), typeof(prepend!), typeof(union!)) && length(argtypes) == 3 && !any(a -> a isa Core.TypeofVararg, argtypes) && (kept = widenconst(argtypes[2]); isa_name(kept, Array) || isa_name(kept, Set))
        what, into, argtypes = :set, Any[kept.parameters[1]], argtypes[[1, 3]]
    end
    (what === nothing || any(a -> a isa Core.TypeofVararg, argtypes)) && return nothing
    # the keywords, each of its type: a fold's `init`, an order's `by`, `lt` and `rev`
    given = k -> nothing
    args = argtypes[2:end]
    if widenconst(argtypes[1]) === typeof(Core.kwcall)
        N, K = nt_names(widenconst(argtypes[2])), nt_types(widenconst(argtypes[2]))
        (N isa Tuple && K isa DataType && length(K.parameters) == length(N)) || return nothing
        all(k -> what in (:fold, :left, :reduce) ? k === :init : kft in ORDERED && k in (:by, :lt, :rev), N) || return nothing
        given = k -> (i = findfirst(==(k), N); i === nothing ? nothing : K.parameters[i])
        given(:rev) in (nothing, Bool) || return nothing
        args = argtypes[4:end]
    end
    ts = Any[widenconst(a) for a in args]
    n = length(ts)
    # the container, the code run at each item, the operation that joins two results; `J2`: a second container, for `map(f, v, w)`
    J, J2, f, op, out = nothing, nothing, nothing, get(FOLDS, kft, nothing), nothing
    place = kft in (typeof(argmax), typeof(argmin), typeof(findmax), typeof(findmin))
    if what in (:iterate, :collect, :dict, :set, :item)
        # (`collect(T, c)`, a comprehension `T[… for x in c if …]`: each item converted to a `T`)
        what === :collect && n == 2 && ts[1] <: Type && (ts[1] === Type{Any} || target_of(args[1]) !== Any) && (into = Any[target_of(args[1])]; popfirst!(ts))
        length(ts) == 1 || what === :iterate && n == 2 || return nothing
        J = ts[1]
    elseif what === :join
        # (the items, after the stream there may be)
        i = n >= 1 && ts[1] <: IO ? 2 : 1
        i <= n && (isa_name(ts[i], Base.Generator) || by_declaration(interp, st, sv, atype, argtypes) === nothing) || return nothing
        J, out = ts[i], i == 2 ? Nothing : all(t -> t in (String, Char), ts[2:end]) ? String : AbstractString
    elseif what === :scan
        n == 1 + (kft === typeof(accumulate)) || return nothing
        op, J = n == 2 ? args[1] : (+), ts[n]
        isa_name(J, Array) && J.parameters[2] === 1 || return nothing
    elseif what in (:left, :reduce)
        m = kft in (typeof(mapfoldl), typeof(mapreduce))
        n == 2 + m || n == 4 && kft === typeof(mapreduce) && isa_name(ts[3], Array) && isa_name(ts[4], Array) || return nothing
        m && (f = args[1])
        op, J = args[1+m], ts[2+m]
        n == 4 && (J2 = ts[4])
    elseif kft in (typeof(partialsort), typeof(searchsortedfirst), typeof(searchsortedlast), typeof(searchsorted))
        n == 2 && (kft !== typeof(partialsort) || ts[2] <: Integer) || return nothing
        J, out = ts[1], kft === typeof(partialsort) ? nothing : ts[2]
    elseif what === :ntuple
        # (the code at each number, as many as a number written, or `Val`, says)
        N = n != 2 ? nothing : args[2] isa Const && args[2].val isa Int ? args[2].val : ts[2] === Int ? -1 : isa_name(ts[2], Val) && isconcretetype(ts[2]) ? ts[2].parameters[1] : nothing
        N isa Int && isconcretetype(ts[1]) && julias_alone(st, atype) || return nothing
        mark!(st, sv, :builtin)
        row!(st, sv, :builtin, atype)
        q = Any[args[1], N]
        return in_turn(rs -> isempty(rs) ? Any[q[1], Int] : rs[1] === Union{} ? nothing : 0 <= q[2] <= 32 ? NTuple{q[2], rs[1]} : Tuple{Vararg{rs[1]}}, interp, st, sv, argtypes, atype, max_methods)
    elseif n == 2 && (what !== :order || place || kft === typeof(extrema))
        f, J = args[1], ts[2]
    elseif n == 1 && what in (:fold, :test, :count, :order)
        J = ts[1]
    elseif n == 3 && what in (:map, :foreach)
        f, J, J2 = args[1], ts[2], ts[3]
        isa_name(J, Array) && isa_name(J2, Array) && J.parameters[2] === J2.parameters[2] || return nothing
    else
        return nothing
    end
    if what === :order
        # (the place of the greatest: in an array of any dimensions, and a dictionary's key)
        (f === nothing || kft in (typeof(findmax), typeof(findmin))) && !(isa_name(J, Array) && (place || kft === typeof(extrema) || J.parameters[2] === 1) || f === nothing && place && isa_name(J, Dict)) && return nothing
        n == 2 && (f !== nothing || out !== nothing) && given(:by) !== nothing && return nothing
        given(:by) === nothing || (f = code_at(given(:by)))
    end
    f === nothing || isconcretetype(widenconst(f)) || is_fix2(widenconst(f)) || return nothing
    if what === :map && (known_tuple(J) || long_tuple(J))
        julias_alone(st, atype) || return nothing
        mark!(st, sv, :builtin)
        row!(st, sv, :builtin, atype)
        ps, q = Any[Base.unwrapva(p) for p in J.parameters], Any[f]
        us = unique(ps)
        long_tuple(J) && return in_turn(rs -> isempty(rs) ? Any[q[1], us[1]] : Tuple{Vararg{rs[1]}}, interp, st, sv, argtypes, atype, max_methods)
        return in_turn(rs -> length(rs) < length(us) ? Any[q[1], us[length(rs)+1]] : Tuple{Any[rs[findfirst(==(p), us)] for p in ps]...}, interp, st, sv, argtypes, atype, max_methods)
    end
    J isa DataType && (isconcretetype(J) || long_tuple(J)) || return nothing
    whole = J
    if isa_name(J, Base.Generator)
        f === nothing || return nothing
        J, f = J.parameters[1], code_at(J.parameters[2])
        isconcretetype(widenconst(f)) || is_fix2(widenconst(f)) || return nothing
    end
    # (a container's own `iterate`, and Base's rows at its own; a pair given to `Dict{K,V}` is no container)
    what === :iterate && f === nothing && lazy(J) === nothing && !is_range(J) && return nothing
    isa_name(J, Pair) && return nothing
    what === :map && !isa_name(J, Array) && return nothing
    what in (:filter, :first, :findall) && !(isa_name(whole, Array) && (kft !== typeof(filter!) || whole.parameters[2] === 1) || what === :filter && (isa_name(whole, Dict) || isa_name(whole, Set))) && return nothing
    what === :each && !(f !== nothing && (isa_name(J, Array) || kft in (typeof(allunique), typeof(allequal)))) && return nothing
    what === :collect && f === nothing && into === nothing && lazy(J) === nothing && return nothing
    J2 === nothing || (J = Zip{Tuple{J, J2}})
    # (what Base makes of a tuple of no value is of no item's type)
    long = into === nothing && of_long(J)
    long && (what === :dict || what === :collect && f === nothing) && return nothing
    # (where Base's row states the result, another package's method is held to it)
    julias_alone(st, atype) || by_declaration(interp, st, sv, atype, argtypes) !== nothing || return nothing
    q = Any[J, f, whole, long, into]
    # the calls, one after the other, each from the results so far (`rs`): the next call (its arguments), or the result's type; `nothing`: not known
    function step(rs::Vector{Any})
        local J, f, whole, long, into = q
        k = 0
        ask(call...) = (k += 1; k <= length(rs) ? rs[k] : Any[call...])
        dims = nothing
        if what in (:collect, :map)
            dims = size_of(J, ask)
            (dims === nothing || dims isa Vector{Any}) && return dims
            dims isa Symbol && (dims = 1)
        end
        made = into === nothing ? nothing : what === :collect ? Array{into[1], dims} : kept
        x = items_of(ask, J)
        x isa Tuple || return x
        X, S = x
        # (an array of no item: the code is not run)
        X === Union{} && return made !== nothing ? made : what in (:iterate, :foreach) ? Nothing : what in (:collect, :map) && f !== nothing ? Array{Union{}, dims} : what === :test ? Bool : what === :count ? Int : nothing
        R = X
        if f !== nothing
            R = J2 === nothing ? ask(item_call(f, X)...) : ask(f, X.parameters...)
            R isa Vector{Any} && return R
            R === Union{} && return nothing
        end
        # (each converted to what the container made holds, where it is none yet)
        if made !== nothing
            P = Base.unwrap_unionall(R)
            what === :dict && !(P isa DataType && (isa_name(P, Pair) || known_tuple(P)) && length(P.parameters) == 2) && return nothing
            for (E, V) in zip(into, what === :dict ? Any[open_vars(p) for p in P.parameters] : Any[R])
                ask_below(st, V, E) && continue
                c = ask(Const(convert), Const(E), V)
                c isa Vector{Any} && return c
                c === Union{} && return nothing
            end
            return made
        end
        what === :iterate && return Union{Nothing, Tuple{R, S}}
        what === :foreach && return Nothing
        what === :join && return out === String && !(R in (String, SubString{String}, Char) || R <: Base.HWNumber) ? AbstractString : out
        what === :test && return R === Bool ? Bool : ask_below(st, R, Base.BoolLike) ? Base.BoolLike : nothing
        what === :item && return R
        what === :set && return !long && !made_by_code(J) && exact(st, R) || f === nothing && isa_name(J, Array) ? Set{R} : Set{E} where {E <: R}
        if what === :dict
            P = Base.unwrap_unionall(R)
            P isa DataType && (isa_name(P, Pair) || known_tuple(P)) && length(P.parameters) == 2 || return nothing
            # (code makes each pair: a key and a value of a type below)
            return f === nothing && P === R ? Dict{P.parameters...} : of_types(st, Dict, Any[open_vars(p) for p in P.parameters])
        end
        what === :collect && f === nothing && made_by_code(J) && return Array{E, dims} where {E <: R}
        what in (:collect, :map) && return collected(st, code_type(f), X, R, dims, max_methods)
        if what in (:count, :filter, :first, :findall)
            ask_below(st, R, Base.BoolLike) && R !== Bool && R !== Missing && fault!(st, sv, :undeclared, widenconst(argtypes[1]), Msg("the test that ", CallText(atype), " is given returns `Bool` or `missing`; `==` returns a `Bool` at a type bounded by `Base.Equatable`, `isequal` at any"))
            return R !== Bool ? nothing : what === :count ? Int : what === :first ? Union{Nothing, place_in(whole)} : what === :findall ? Vector{place_in(whole)} : isa_name(whole, Array) ? Vector{X} : whole
        end
        what === :each && return kft === typeof(unique) ? Vector{X} : kft === typeof(unique!) ? whole : Bool
        # (a dictionary's greatest value, and its key)
        key = place_in(J)
        place && f === nothing && isa_name(J, Dict) && ((key, X) = J.parameters; R = X)
        # (an item of several types, or a tuple that holds one, is asked as it is: Base's row states the result, and not what the items owe)
        all(U -> isconcretetype(U) || known_tuple(U), Base.uniontypes(R)) && !(R <: Type) || return nothing
        if what === :order || op === isless
            lt = given(:lt)
            # (a place searched for a value: the item is compared with it)
            x, y = out === nothing ? (R, R) : kft === typeof(searchsortedlast) ? (out, R) : (R, out)
            r = ask(lt === nothing ? Const(isless) : code_at(lt), x, y)
            r isa Vector{Any} && return r
            r === Bool || return nothing
            what === :fold && return given(:init) in (nothing, R) ? R : nothing
            kft === typeof(extrema) && return f === nothing ? Tuple{X, X} : Tuple{R, R}
            kft in (typeof(findmax), typeof(findmin)) && return Tuple{f === nothing ? X : R, key}
            kft === typeof(searchsorted) && return UnitRange{Int}
            return kft in (typeof(sort), typeof(sort!)) ? whole : kft === typeof(issorted) ? Bool : kft === typeof(sortperm) ? Vector{Int} : kft === typeof(partialsort) || f !== nothing && n == 2 ? X : f === nothing && n == 1 ? key : Int
        end
        # (a sum of numbers of a known type: as Julia adds them, small integers to an `Int`)
        A = given(:init)
        if kft in (typeof(sum), typeof(prod)) && isconcretetype(R) && !isstandin(st, R)
            o = Const(kft === typeof(sum) ? Base.add_sum : Base.mul_prod)
            w = A === nothing ? ask(o, R, R) : A
            w isa Vector{Any} && return w
            r = w === R ? w : ask(o, w, R)
            return r isa Vector{Any} ? r : r === w && w !== Union{} ? w : nothing
        end
        A === nothing && (A = R)
        o = op isa Function ? Const(op) : op
        if what !== :left
            r = ask(o, R, R)
            r isa Vector{Any} && return r
            r === R || return nothing
            # (small integers sum to an `Int`)
            if kft in (typeof(sum), typeof(prod), typeof(cumsum)) && (B = isstandin(st, R) ? get(st.bound, R, Any) : R; any(S -> S <: B, Base.uniontypes(SMALL)))
                w = kft === typeof(cumsum) ? "accumulate(+, …)" : kft === typeof(sum) ? "foldl(+, …)" : "foldl(*, …)"
                fault!(st, sv, :undeclared, widenconst(argtypes[1]), Msg("nothing states what ", CallText(atype), " returns: small integers give an `Int`; write `", w, "`, which keeps the type, or bound the type by `FloatLike`"))
                return nothing
            end
            what === :scan && return whole
            A === R && return R
        end
        r = ask(o, A, R)
        return r isa Vector{Any} ? r : r === A ? A : nothing
    end
    mark!(st, sv, :builtin)
    row!(st, sv, :builtin, atype)
    return in_turn(step, interp, st, sv, argtypes, atype, max_methods)
end
# **Two values compared part by part:** `x != y` is `!(x == y)`, `x ∉ c` is `!(x in c)`; two arrays, or two tuples of one length, are equal where their items are
function by_parts(interp::BoundsInterp, st::State, sv, @nospecialize(kft), @nospecialize(atype), argtypes::Vector{Any}, max_methods::Int)
    any(a -> a isa Core.TypeofVararg, argtypes) && return nothing
    a, b = length(argtypes) >= 3 ? (widenconst(argtypes[2]), widenconst(argtypes[3])) : (nothing, nothing)
    # (the greater of two values of one type, by `isless`, `cmp` too, and `clamp`, by `<`; Base's rows state the result, whoever has the method)
    if length(argtypes) == 3 && kft in (typeof(max), typeof(min), typeof(minmax), typeof(cmp)) || length(argtypes) == 4 && kft === typeof(clamp) && widenconst(argtypes[4]) === a
        a === b && isconcretetype(a) && !(a <: Type) || return nothing
        mark!(st, sv, :builtin)
        row!(st, sv, :builtin, atype)
        q = Any[Const(kft === typeof(clamp) ? (<) : isless), a, a, kft === typeof(cmp) ? Int : kft === typeof(minmax) ? Tuple{a, a} : a]
        return in_turn(rs -> isempty(rs) ? q[1:3] : rs[1] === Bool ? q[4] : nothing, interp, st, sv, argtypes, atype, max_methods)
    end
    # (`something(x, y)`: the first that is not `nothing`, where no `Some`, whose value is taken, is a value under the bound)
    if kft === typeof(something)
        none, any_ = default_method(something, Tuple{Nothing, Int}), default_method(something, Tuple{Int, Int})
        R = Union{}
        for x in argtypes[2:end]
            ms = matches(under_bound(st, Tuple{kft, widenconst(x)})[3])
            ms isa Vector && !isempty(ms) && all(mm -> (mm::Core.MethodMatch).method in (none, any_), ms) || return nothing
            R = Union{R, CC.typesubtract(widenconst(x), Nothing, 0)}
            any(mm -> mm.method === none, ms) || break
        end
        mark!(st, sv, :builtin)
        row!(st, sv, :builtin, atype)
        return done(R)
    end
    # (a message is handed to the logger, by what `@info` writes: nobody reads what that answers)
    if kft === typeof(Base.CoreLogging.handle_message_nothrow) || kft === typeof(Base.CoreLogging.logging_error)
        mark!(st, sv, :builtin)
        row!(st, sv, :builtin, atype)
        return done(Any)
    end
    # (`coalesce(x, y)`: the first that is not `missing`, or the last. What an `Option` holds is taken, by Base's rows; two values of one type give one of it, an `Option` too)
    if kft === typeof(coalesce) && length(argtypes) >= 2
        defaults, y = (default_method(coalesce, Tuple{Missing, Int}), default_method(coalesce, Tuple{Int, Int})), widenconst(argtypes[end])
        us = Any[CC.typesubtract(widenconst(x), Missing, 0) for x in argtypes[2:end-1]]
        all(us) do U
            (U === Union{} || U === y) && return true
            ms = matches(under_bound(st, Tuple{kft, U, Any})[3])
            return ms isa Vector && all(mm -> (mm::Core.MethodMatch).method in defaults, ms)
        end || return nothing
        mark!(st, sv, :builtin)
        row!(st, sv, :builtin, atype)
        return done(Union{us..., y})
    end
    # (`sprint(f, args...)` calls `f(io, args...)`)
    if kft === typeof(sprint) && length(argtypes) >= 2 && first_given(st, kft, argtypes) !== nothing
        mark!(st, sv, :builtin)
        row!(st, sv, :builtin, atype)
        q = Any[argtypes[2], IOBuffer, argtypes[3:end]...]
        return in_turn(rs -> isempty(rs) ? q : String, interp, st, sv, argtypes, atype, max_methods)
    end
    # (`zeros(T, n)` is filled with `zero(T)`, `ones(T, n)` with `one(T)`)
    if kft in (typeof(zeros), typeof(ones)) && length(argtypes) >= 3
        R, T = by_declaration(interp, st, sv, atype, argtypes), target_of(argtypes[2])
        (R === nothing || T === Any) && return nothing
        mark!(st, sv, :builtin)
        row!(st, sv, :builtin, atype)
        q = Any[Const(kft === typeof(zeros) ? zero : one), argtypes[2], T, R]
        return in_turn(rs -> isempty(rs) ? q[1:2] : ask_below(st, rs[1], q[3]) ? q[4] : nothing, interp, st, sv, argtypes, atype, max_methods)
    end
    # (vectors side by side: a comprehension over their items)
    if kft === typeof(hcat) && isa_name(a, Array) && all(x -> widenconst(x) === a, argtypes[2:end]) && a.parameters[2] === 1 && exact(st, a) && julias_alone(st, atype)
        mark!(st, sv, :builtin)
        row!(st, sv, :builtin, atype)
        return done(Matrix{a.parameters[1]})
    end
    # (the greatest of several, two at a time)
    if kft in (typeof(max), typeof(min)) && length(argtypes) > 3 && julias_alone(st, atype)
        mark!(st, sv, :builtin)
        row!(st, sv, :builtin, atype)
        q = Any[Const(kft.instance), argtypes[2:end]]
        return in_turn(rs -> length(rs) == length(q[2]) - 1 ? rs[end] : Any[q[1], isempty(rs) ? q[2][1] : rs[end], q[2][length(rs)+2]], interp, st, sv, argtypes, atype, max_methods)
    end
    length(argtypes) == 3 || return nothing
    q = Any[Const(==), nothing]
    if kft in (typeof(!=), typeof(∉), typeof(∋), typeof(∌))
        only_default(st, atype, default_method(kft.instance, Tuple{Any, Any})) || return nothing
        kft === typeof(!=) || (q[1] = Const(in))
        ps = Any[kft in (typeof(∋), typeof(∌)) ? (argtypes[3], argtypes[2]) : (argtypes[2], argtypes[3])]
    elseif kft === typeof(==)
        ps = isa_name(a, Array) && isa_name(b, Array) ? Any[(a.parameters[1], b.parameters[1])] :
             known_tuple(a) && known_tuple(b) && length(a.parameters) == length(b.parameters) ? Any[zip(a.parameters, b.parameters)...] : return nothing
        julias_alone(st, atype) || return nothing
    elseif kft === typeof(in)
        # (an item of a tuple: each is compared)
        known_tuple(b) && julias_alone(st, atype) || return nothing
        ps = Any[(a, p) for p in b.parameters]
    elseif kft === typeof(isless)
        # (vectors, tuples and pairs are ordered by their items' order)
        A, B = Base.unwrap_unionall(a), Base.unwrap_unionall(b)
        two = W -> isa_name(A, W) && isa_name(B, W)
        two(Array) && A.parameters[2] === B.parameters[2] === 1 || two(Pair) || known_tuple(a) && known_tuple(b) || return nothing
        ps = Any[(open_vars(p), open_vars(q)) for (p, q) in zip(A.parameters, B.parameters) if p isa Union{Type, TypeVar}]
        q[1] = Const(isless)
        julias_alone(st, atype) || return nothing
    elseif kft === typeof(convert)
        # (a tuple to a tuple type of as many, a pair to a pair type: item by item)
        T, B = target_of(argtypes[2]), Base.unwrap_unionall(b)
        (known_tuple(T) && known_tuple(b) && length(T.parameters) == length(b.parameters) || isa_name(T, Pair) && isconcretetype(T) && isa_name(B, Pair)) && julias_alone(st, atype) || return nothing
        mark!(st, sv, :builtin)
        row!(st, sv, :builtin, atype)
        q = Any[T, Any[(S, open_vars(x)) for (S, x) in zip(T.parameters, B.parameters) if !ask_below(st, open_vars(x), S)]]
        return in_turn(rs -> length(rs) < length(q[2]) ? Any[Const(convert), Const(q[2][length(rs)+1][1]), q[2][length(rs)+1][2]] : q[1], interp, st, sv, argtypes, atype, max_methods)
    else
        return nothing
    end
    mark!(st, sv, :builtin)
    row!(st, sv, :builtin, atype)
    q[2] = ps
    return in_turn(rs -> length(rs) < length(q[2]) ? Any[q[1], q[2][length(rs)+1]...] : all(==(Bool), rs) ? Bool : all(r -> ask_below(st, r, Base.BoolLike), rs) ? Base.BoolLike : nothing,
                   interp, st, sv, argtypes, atype, max_methods)
end
# what a call of Julia's is by the calls it makes of its arguments; `st.unsaid`: asked, and they did not say
function by_steps(interp::BoundsInterp, st::State, sv, @nospecialize(kft), @nospecialize(atype), argtypes::Vector{Any}, max_methods::Int)
    st.unsaid && (st.unsaid = false; return nothing)
    for by in (by_shape, by_parts, by_items)
        r = by(interp, st, sv, kft, atype, argtypes, max_methods)
        r === nothing || return r
    end
    return nothing
end
callee_of(@nospecialize(F)) = CC.isType(F) ? F.parameters[1] : F.instance
# calls asked one after the other (as in `box_call`), each from the results so far; where `step` does not know, the call itself, unsaid
# (compiled once: a step holds types in a list, not as its own parameters)
function in_turn(@nospecialize(step), interp::BoundsInterp, st::State, sv, argtypes::Vector{Any}, @nospecialize(atype), max_methods::Int)
    st.marking = false
    out = CC.Future{CC.CallMeta}()
    asked = CC.Future{CC.CallMeta}[]
    q = Any[argtypes, atype, false, step]
    n = length(frame_notes(st, sv).faults)
    ask(interp, sv) = while true
        if !isempty(asked)
            isready(asked[end]) || return false
            q[3] && (out[] = asked[end][]; return true)
            st.sv = sv
            es = Any[]
            CC.add_edges!(es, asked[end][].info)
            isempty(es) || link!(st, sv, es)
        end
        r = q[4](Any[widenconst(c[].rt) for c in asked])
        if r isa Vector{Any}
            push!(asked, CC.abstract_call(interp, CC.ArgInfo(nothing, r), CC.StmtInfo(true, false), sv, max_methods)::CC.Future)
        elseif r === nothing && length(frame_notes(st, sv).faults) > n
            out[] = CC.CallMeta(Any, Any, CC.Effects(), CC.NoCallInfo())         # (one of the calls said why)
            return true
        elseif r === nothing
            q[3] = st.unsaid = true
            push!(asked, CC.abstract_call_gf_by_type(interp, callee_of(widenconst(q[1][1])), CC.ArgInfo(nothing, q[1]), CC.StmtInfo(true, false), q[2], sv, max_methods)::CC.Future)
            st.unsaid = false
        else
            out[] = CC.CallMeta(r, Any, CC.Effects(), CC.NoCallInfo())
            return true
        end
    end
    ask(interp, sv) || push!(sv.tasks, ask)
    return out
end
# **What Base makes of a container's own `size` and `iterate`** (`lastindex(v)`, `eachindex(v)`, `isempty(c)`, the array a typed comprehension fills), where
# the container's author left Base's method the only one: `size` or `iterate` is asked of the container, and the answer is of what it returns. The
# axes of an array with Base's `axes` count from one.
function by_shape(interp::BoundsInterp, st::State, sv, @nospecialize(kft), @nospecialize(atype), argtypes::Vector{Any}, max_methods::Int)
    any(a -> a isa Core.TypeofVararg, argtypes) && return nothing
    n = length(argtypes) - 1
    alone(f, ts...) = julias_alone(st, Tuple{Core.Typeof(f), ts...})
    said(R) = (mark!(st, sv, :builtin); row!(st, sv, :builtin, atype); done(R))
    n in (1, 3) || return nothing
    filled = kft === typeof(Base._array_for)
    c = argtypes[filled ? 3 : 2]
    J = widenconst(c)
    filled == (n == 3) || return nothing
    # (of Julia's lazy containers, by what they are made of)
    if (filled || kft === Type{Base.IteratorSize}) && lazy(J) !== nothing
        julias_alone(st, atype) && alone(Base.IteratorSize, Type{J}) || return nothing
        q = Any[J, filled ? target_of(argtypes[2]) : nothing, widenconst(argtypes[end])]
        filled && q[2] === Any && widenconst(argtypes[2]) !== Type{Any} && return nothing
        mark!(st, sv, :builtin)
        row!(st, sv, :builtin, atype)
        return in_turn(interp, st, sv, argtypes, atype, max_methods) do rs
            k = 0
            N = size_of(q[1], (call...) -> (k += 1; k <= length(rs) ? rs[k] : Any[call...]))
            (N === nothing || N isa Vector{Any}) && return N
            Z = N === :length ? Base.HasLength : N === :unknown ? Base.SizeUnknown : Base.HasShape{N}
            return q[2] === nothing ? Z : q[3] === Z ? Array{q[2], N isa Int ? N : 1} : nothing
        end
    end
    if kft === Type{Base.IteratorSize}
        exact(st, J) && alone(Base.IteratorSize, J) && alone(Base.IteratorSize, Type{J}) || return nothing
        return J <: AbstractArray ? said(Base.HasShape{ndims(J)}) : J <: Union{AbstractDict, AbstractSet} || only_default(st, Tuple{kft, Type{J}}, default_method(Base.IteratorSize, Tuple{Type{Nothing}})) ? said(Base.HasLength) : nothing
    elseif kft === typeof(string)
        # (a string is its own `string`; any other value of a type of no method of its own is printed)
        return exact(st, J) && !(J <: AbstractString) && only_default(st, atype, default_method(string, Tuple{Int, Int})) ? said(String) : nothing
    elseif kft === typeof(isempty)
        isa_name(J, Base.SkipMissing) && return said(Bool)
        only_default(st, atype, default_method(isempty, Tuple{Any})) || return nothing
        q = Any[Const(iterate), c]
        step = rs -> isempty(rs) ? q : Nothing <: rs[1] ? Bool : nothing
    elseif filled || any(f -> f === kft, OF_SIZE)
        exact(st, J) && J <: AbstractArray && !(J <: Array) && (filled || ndims(J) == 1) && !is_julias(J.name.module) || return nothing
        alone(axes, J) && alone(eachindex, J) && alone(eachindex, IndexLinear, J) && julias_alone(st, atype) || return nothing
        filled && !(widenconst(argtypes[4]) === Base.HasShape{ndims(J)}) && return nothing
        T = filled ? target_of(argtypes[2]) : Int
        R = filled ? Array{T, ndims(J)} : kft === typeof(eachindex) ? Base.OneTo{Int} : kft === typeof(axes) ? Tuple{Base.OneTo{Int}} : Int
        filled && T === Any && widenconst(argtypes[2]) !== Type{Any} && return nothing
        q = Any[Const(size), c, NTuple{ndims(J), Int}, R]
        step = rs -> isempty(rs) ? q[1:2] : rs[1] === q[3] ? q[4] : nothing
    else
        return nothing
    end
    mark!(st, sv, :builtin)
    row!(st, sv, :builtin, atype)
    return in_turn(step, interp, st, sv, argtypes, atype, max_methods)
end
const OF_SIZE = Any[typeof(firstindex), typeof(lastindex), typeof(eachindex), typeof(axes)]
# The values a call stores: for a row of the function's (its declared signature) whose container the call names, each argument that
# does not count and stands where the row has a variable the container fixes: `(its place, the type it is converted to)`, for those
# that are none yet. `nothing` where no row applies.
function stored_values(st::State, @nospecialize(kft), argtypes::Vector{Any})
    mask = CC.owner_arguments(kft)
    (mask == -1 || mask & 0xff == 0xff) && return nothing
    tn = CC.declared_typename(kft)
    (tn === nothing || !isdefined(tn, :declared)) && return nothing
    n = nargs(argtypes) - 1
    for e in tn.declared::Core.SimpleVector
        e[3] === nothing || continue
        vs = TypeVar[]
        t = e[1]
        while t isa UnionAll; push!(vs, t.var); t = t.body; end
        ps = (t::DataType).parameters
        tail = ps[end] isa Core.TypeofVararg
        (n == length(ps) - 1 || (tail && n >= length(ps) - 2)) || continue
        place(i) = (p = ps[min(i + 1, length(ps))]; p isa Core.TypeofVararg ? Base.unwrapva(p) : p)
        stores = Int[i for i in 1:n if !CC.argument_counts(mask, i) && place(i) isa TypeVar && any(v -> v === place(i), vs)]
        isempty(stores) && continue
        G = Tuple{Any[i in stores ? Any : widenconst(argtypes[i+1]) for i in 1:n]...}
        S = Tuple{Any[i in stores ? Any : place(i) for i in 1:n]...}
        named = TypeVar[]
        for v in Iterators.reverse(vs)
            X = UnionAll(v, S)
            X isa UnionAll && X.var === v && (pushfirst!(named, v); S = X)
        end
        G <: S || continue
        env = (ccall(:jl_type_intersection_with_env, Any, (Any, Any), G, S)::Core.SimpleVector)[2]::Core.SimpleVector
        out = Tuple{Int,Any}[]
        for i in stores
            j = findfirst(v -> v === place(i), named)
            T = j === nothing ? nothing : env[j]
            (T isa Type && !Base.has_free_typevars(T)) || (empty!(out); break)
            ask_below(st, widenconst(argtypes[i+1]), T) || push!(out, (i, T))
        end
        isempty(out) || return out
    end
    return nothing
end

# the code a call gives a declared function, where a declared signature that takes the call states each place it goes to
function stated_by_row(st::State, @nospecialize(kft), @nospecialize(atype), argtypes::Vector{Any})
    tn = CC.declared_typename(kft)
    (tn === nothing || !isdefined(tn, :declared) || nargs(argtypes) < 2 || !any(a -> is_code(st, a), argtypes[2:end])) && return nothing
    for e in tn.declared::Core.SimpleVector
        (e[3] === nothing && atype <: e[1]) || continue
        any(p -> names_callable(p), (Base.unwrap_unionall(e[1])::DataType).parameters) || continue
        code = stated_at(st, e[1], argtypes[2:end])
        (code === nothing || isempty(code)) && continue
        return each_given(code)
    end
    return nothing
end
# whether the only code a call gives a declared function is a type at a place the row writes `Type{T}` (`parse(Type{T}, s)`, `zeros(Type{T}, n)`):
# what the result is of. The type's constructors and methods are its owner's, each read at its declared types.
function made_by_row(st::State, @nospecialize(kft), @nospecialize(atype), argtypes::Vector{Any})
    tn = CC.declared_typename(kft)
    (tn === nothing || !isdefined(tn, :declared) || any(a -> a isa Core.TypeofVararg, argtypes)) && return false
    for e in tn.declared::Core.SimpleVector
        (e[3] === nothing && atype <: e[1]) || continue
        ps = (Base.unwrap_unionall(e[1])::DataType).parameters
        all(2:length(argtypes)) do i
            isempty(given_code(st, widenconst(argtypes[i]))) && return true
            p = Base.unwrapva(ps[min(i, length(ps))])
            return p isa DataType && p.name === Type.body.name && p.parameters[1] isa TypeVar && widenconst(argtypes[i]) <: Type
        end && return true
    end
    return false
end
# **A container of values of a type below a known one** (`Vector{E} where E <: T`: `[x, x]` at `x::T`, whose item type is `x`'s own; what is made of one,
# `zip(w, 1:2)`) given to a function that states nothing of it: the call is asked at the bound, `Vector{T}`, and what its answer holds is held at a
# type below. (Not where the call stores.)
function at_bounds(interp::BoundsInterp, st::State, sv, @nospecialize(kft), argtypes::Vector{Any}, max_methods::Int)
    kft isa DataType && isdefined(kft, :instance) && endswith(String(nameof(kft.instance)), "!") && nargs(argtypes) > 2 && return nothing
    args, below = copy(argtypes), Pair{Any,Any}[]
    for i in 2:length(args)
        args[i] isa Core.TypeofVararg && return nothing
        T = at_widest(widenconst(args[i]), below)
        T === nothing && return nothing
        T === widenconst(args[i]) || (args[i] = T)
    end
    isempty(below) && return nothing
    call = CC.abstract_call(interp, CC.ArgInfo(nothing, args), CC.StmtInfo(true, false), sv, max_methods)
    return CC.Future{CC.CallMeta}((c, _, _) -> CC.CallMeta(held_below(widenconst(c.rt), below), c.exct, c.effects, c.info), call, interp, sv)
end
# the type with each variable at its bound, those put in `below` (each with the bound as it was); `nothing`: a bound that is no type of a value
function at_widest(@nospecialize(T), below::Vector{Pair{Any,Any}})
    while T isa UnionAll && Base.unwrap_unionall(T) isa DataType
        v = T.var
        U = v.lb === Union{} ? at_widest(v.ub, below) : nothing
        (U !== nothing && (isconcretetype(U) || long_tuple(U))) || return nothing
        push!(below, U => v.ub)
        T = T{U}
    end
    (T isa DataType && T <: Tuple && any(p -> p isa UnionAll, T.parameters)) || return T
    ps = Any[at_widest(p, below) for p in T.parameters]
    return nothing in ps ? nothing : Tuple{ps...}
end
function held_below(@nospecialize(R), below::Vector{Pair{Any,Any}})
    R isa Union && return Union{held_below(R.a, below), held_below(R.b, below)}
    i = findfirst(x -> x.first === R, below)
    i === nothing || return below[i].second
    R isa DataType && any(x -> names(R, x.first), below) || return R
    known_tuple(R) && return Tuple{Any[held_below(p, below) for p in R.parameters]...}
    vs = TypeVar[]
    ps = Any[p isa Type && any(x -> names(p, x.first), below) ? (push!(vs, TypeVar(:E, held_below(p, below))); vs[end]) : p for p in R.parameters]
    return foldr((v, T) -> UnionAll(v, T), vs; init = R.name.wrapper{ps...})
end
# **A call at a value of one of a few types** (the array a comprehension gives, `Vector{Union{}}` with no item; `x::Union{T, Nothing}`), each asked
# as a call of its own.
function at_each(interp::BoundsInterp, st::State, sv, argtypes::Vector{Any}, @nospecialize(atype), max_methods::Int)
    quiet_union(argtypes) && return nothing
    ss = _splits_of(CC.argtypes_to_type(Any[widenconst(a) isa Union ? a : Nothing for a in argtypes]))
    ss isa Vector || return nothing
    q = Any[ss, argtypes]
    at(s) = Any[widenconst(a) isa Union ? (s::DataType).parameters[i] : a for (i, a) in enumerate(q[2])]
    return in_turn(rs -> length(rs) < length(q[1]) ? at(q[1][length(rs)+1]) : Union{rs...}, interp, st, sv, argtypes, atype, max_methods)
end
