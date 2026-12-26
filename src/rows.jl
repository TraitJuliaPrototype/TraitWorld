# What the ownership of Base's functions (compiler §1.2; traits §12.2) and the rows Base declares at its own containers settle of a
# call at an open value, without reading Julia's code (part of the bounds check, bounds.jl).
# - Taking a tuple apart, and Base's default for a field: no package has a method there, so the call is the builtin it is.
# - Storing in a container: a function whose owner declared that the value does not count (`setindex!(x, v, i...)`: `x` alone)
#   takes any value, and converts it to what the container holds. So a value outside the row's place is asked as that conversion.
# - A row that states where it calls the code it is given: the code is read there.

# whether a type is a tuple whose length and elements the call knows, each a type or a stand-in
known_tuple(@nospecialize(t)) = t isa DataType && t.name === Tuple.name && !Base.has_free_typevars(t) && !any(p -> p isa Core.TypeofVararg, t.parameters)
is_index(@nospecialize(a)) = !(a isa Core.TypeofVararg) && (t = widenconst(a); t !== Union{} && t <: Integer)
# the default method of a function at `sig`, where it is all that may take the call for some type under the bound
function only_default(st::State, @nospecialize(atype), m::Method)
    ms = matches(under_bound(st, atype)[3])
    return ms isa Vector && length(ms) == 1 && (ms[1]::Core.MethodMatch).method === m
end
const DEFAULTS = Dict{Tuple{Any,Any},Method}()
default_method(@nospecialize(f), @nospecialize(sig)) = get!(() -> Base.which(f, sig), DEFAULTS, (f, sig))

function settled_by_owner(interp::BoundsInterp, st::State, sv, @nospecialize(kft), @nospecialize(fm), @nospecialize(atype), argtypes::Vector{Any},
                          si::CC.StmtInfo, max_methods::Int)
    n = nargs(argtypes)
    n >= 2 || return nothing
    r = as_builtin(interp, st, sv, kft, atype, argtypes, n)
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
    # a type of Julia's called at no open value (`Vector{T}(undef, n)`): one of it is made, as Julia's own inference says at the bound
    if kft isa DataType && kft.name === Type.body.name && (X = kft.parameters[1]; X isa DataType && isconcretetype(X)) && !any(a -> holds(st, a), argtypes[2:end])
        gen = generalized(st, atype)[1]
        rt = widenconst(julia_rt(st, gen, max_methods))
        rt !== Union{} && ask_below(st, rt, first(generalize(st, X))) && is_julias(X.name.module) || return nothing
        mark!(st, sv, :builtin)
        row!(st, sv, :builtin, atype)
        settles!(interp, st, sv, fm, atype)
        return done(X)
    end
    st.sv = sv
    # (a value the row's place takes as it is needs none of this: the declaration answers it)
    by_declaration(interp, st, sv, atype, argtypes) === nothing || return nothing
    stored = stored_values(st, kft, argtypes)
    stored === nothing && return nothing
    args = copy(argtypes)
    foreach(x -> args[x[1]+1] = x[2], stored)
    at = CC.argtypes_to_type(args)
    d = by_declaration(interp, st, sv, at, args)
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
    pair = t isa DataType && t.name === (Base.unwrap_unionall(Pair)::DataType).name && !isstandin(st, t)
    (known_tuple(t) || pair) || return nothing
    if kft === typeof(getindex) && n == 3 && is_index(argtypes[3])
        pair && !only_default(st, atype, default_method(getindex, Tuple{Pair, Int})) && return nothing
        return CC.builtin_tfunction(interp, getfield, argtypes[2:3], sv)
    elseif kft === typeof(Base.indexed_iterate) && 3 <= n <= 4 && is_index(argtypes[3])
        pair && !only_default(st, atype, default_method(Base.indexed_iterate, n == 4 ? Tuple{Pair, Int, Int} : Tuple{Pair, Int})) && return nothing
        x = CC.builtin_tfunction(interp, getfield, argtypes[2:3], sv)
        return x === Union{} ? Union{} : CC.tuple_tfunc(CC.typeinf_lattice(interp), Any[x, Int])
    end
    pair && return nothing
    k = length(t.parameters)
    kft === typeof(length) && n == 2 && return Const(k)
    kft === typeof(isempty) && n == 2 && return Const(k == 0)
    if kft === typeof(iterate) && n <= 3 && (n == 2 || is_index(argtypes[3]))
        i = n == 2 ? 1 : argtypes[3] isa Const ? argtypes[3].val : nothing
        i === nothing || return 1 <= i <= k ? Tuple{t.parameters[i], Int} : Nothing
        return k == 0 ? Nothing : Union{Nothing, Any[Tuple{p, Int} for p in t.parameters]...}
    elseif (kft === typeof(first) || kft === typeof(last)) && n == 2
        return k == 0 ? Union{} : t.parameters[kft === typeof(first) ? 1 : k]
    end
    return nothing
end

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
