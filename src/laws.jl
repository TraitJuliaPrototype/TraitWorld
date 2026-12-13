# The laws' test (traits §10.6, "Laws"): a trait's laws are contract text, which a membership's check cannot verify (an
# equivalence, `length`'s count, the repeat clause, a write that reads back, a lossless conversion). The library tests them
# over sample values; a gate runs the test over Base's members (gate `n102_laws`). A law broken is the member's fault with a
# bounded effect: trait code relies on no law for memory safety. The test runs at a sample's own type, a tool's code
# (outside the hooks' paths, W-167).

"""
    LawFailure

A law of a trait that a sample value breaks (traits §10.6): the trait, the sample, the law and what was seen.
"""
struct LawFailure
    trait::Any
    sample::Any
    law::String
    seen::String
end
Base.show(io::IO, f::LawFailure) =
    print(io, "LawFailure(", f.trait, ", a ", typeof(f.sample), ": ", f.law, "; ", f.seen, ")")

# the items of one pass, each with the state that `iterate` returned for it
function _one_pass(x)
    items = Any[]
    states = Any[]
    y = iterate(x)
    n = 0
    while y !== nothing
        push!(items, y[1]); push!(states, y[2])
        n += 1
        n > 100_000 && break                     # a sample is small; an endless member stops here
        y = iterate(x, y[2])
    end
    return items, states
end
_same_items(a::Vector{Any}, b::Vector{Any}) = length(a) == length(b) && all(i -> isequal(a[i], b[i]), eachindex(a))
_param(@nospecialize(X), i::Int) = (u = Base.unwrap_unionall(X); u isa DataType && length(u.parameters) >= i ? u.parameters[i] : nothing)
# (the parameters of the iteration traits are defined by their equations, which always hold, traits §3.2: the item type
# `eltype(Self)`, the state's `iterstate(Self)`)
# the laws, by trait: each returns the failures of one sample
function _laws_iterable(@nospecialize(X), x, out)
    T = eltype(typeof(x))
    S = iterstate(typeof(x))
    items, states = _one_pass(x)
    for (k, it) in enumerate(items)
        (T isa Type && !(it isa T)) && (push!(out, LawFailure(X, x, "each item is a T", string("item ", k, " is a ", typeof(it), ", T = ", T))); break)
    end
    for (k, st) in enumerate(states)
        (S isa Type && !(st isa S)) && (push!(out, LawFailure(X, x, "each state is an S = iterstate(Self)", string("state ", k, " is a ", typeof(st), ", S = ", S))); break)
    end
    # Base's trait functions, at their declared results (traits §10.6)
    sz = Base.IteratorSize(typeof(x))
    sz isa Union{Base.HasLength, Base.HasShape, Base.IsInfinite, Base.SizeUnknown} ||
        push!(out, LawFailure(X, x, "IteratorSize is one of its declared values", string(sz)))
    et = Base.IteratorEltype(typeof(x))
    et isa Union{Base.HasEltype, Base.EltypeUnknown} ||
        push!(out, LawFailure(X, x, "IteratorEltype is one of its declared values", string(et)))
    if et isa Base.HasEltype
        E = eltype(x)
        any(it -> !(it isa E), items) && push!(out, LawFailure(X, x, "where IteratorEltype is HasEltype, each item is an eltype", string("eltype ", E)))
    end
    return out
end
function _laws_reiterable(@nospecialize(X), x, out)
    a, _ = _one_pass(x)
    b, _ = _one_pass(x)
    _same_items(a, b) || push!(out, LawFailure(X, x, "iteration repeats and leaves the collection unchanged",
                                              string("a first pass of ", length(a), " items, a second of ", length(b))))
    return out
end
function _laws_hastlength(@nospecialize(X), x, out)
    sz = Base.IteratorSize(typeof(x))
    (sz isa Base.SizeUnknown || sz isa Base.IsInfinite) &&
        push!(out, LawFailure(X, x, "a member of HasTLength has a finite length: IteratorSize is neither SizeUnknown nor IsInfinite", string(sz)))
    n = length(x)
    L = lengthtype(typeof(x))
    n isa L || push!(out, LawFailure(X, x, "length(c) is an L = lengthtype(Self)", string(typeof(n), ", L = ", L)))
    if x isa Iterable
        items, _ = _one_pass(x)
        n == length(items) || push!(out, LawFailure(X, x, "length(c) counts the items", string("length ", n, ", items ", length(items))))
    end
    return out
end
function _laws_indexable(@nospecialize(X), x, out)
    T = eltype(typeof(x))
    f = firstindex(x)
    for i in f:f+length(x)-1
        v = try x[i] catch err; push!(out, LawFailure(X, x, "each position firstindex(c) to firstindex(c)+length(c)-1 reads", string(i, ": ", typeof(err)))); break end
        (T isa Type && !(v isa T)) && (push!(out, LawFailure(X, x, "c[i] is a T", string(i, ": a ", typeof(v)))); break)
    end
    return out
end
function _laws_mutableindexable(@nospecialize(X), x, out)
    f = firstindex(x)
    n = length(x)
    for i in f:f+n-1
        v = x[i]
        x[i] = v                                  # its own item: the sample is unchanged
        isequal(x[i], v) || (push!(out, LawFailure(X, x, "a write reads back", string(i))); break)
        length(x) == n || (push!(out, LawFailure(X, x, "a write keeps the length", string(i))); break)
    end
    return out
end
function _laws_resizable(@nospecialize(X), x, out)
    c = try copy(x) catch; return out end         # on a copy: the sample is unchanged
    c isa Resizable || return out
    items, _ = c isa Iterable ? _one_pass(c) : (Any[], Any[])
    isempty(items) && return out
    n = length(c)
    push!(c, items[1])
    (length(c) == n + 1 && isequal(c[lastindex(c)], items[1])) ||
        push!(out, LawFailure(X, x, "push!(c, x) adds x at the end", string("length ", length(c), " after ", n)))
    resize!(c, n)
    after, _ = _one_pass(c)
    (length(c) == n && _same_items(after, items)) ||
        push!(out, LawFailure(X, x, "resize!(c, n) for n ≤ length(c) keeps the first n", string("length ", length(c))))
    return out
end
function _laws_keyed(@nospecialize(X), x, out)
    x isa Iterable || return out
    items, _ = _one_pass(x)
    sentinel = Ref(:none)
    for p in items
        p isa Pair || continue
        k, v = p.first, p.second
        haskey(x, k) || (push!(out, LawFailure(X, x, "haskey(d, k) for each key it iterates", string(k))); break)
        isequal(x[k], v) || (push!(out, LawFailure(X, x, "d[k] is the value it iterates with k", string(k))); break)
        isequal(get(x, k, sentinel), v) || (push!(out, LawFailure(X, x, "get(d, k, default) is the value where haskey(d, k)", string(k))); break)
    end
    return out
end
function _laws_convertsto(@nospecialize(X), x, out)
    T = _param(X, 1)
    T isa Type || return out
    r = try
        convert(T, x)
    catch err
        return out                                # it may raise
    end
    r isa T || return push!(out, LawFailure(X, x, "convert(T, x) returns a T or raises", string("a ", typeof(r))))
    # lossless where it returns, under `isequal` (Hashable's equivalence): the value converted back is the same, so
    # `NaN32` widens lawfully and `-0.0` to `0` is a loss
    same = try isequal(convert(typeof(x), r), x) catch; false end
    same || push!(out, LawFailure(X, x, "convert(T, x) is lossless where it returns", string(x, " became ", r)))
    # the identity: a value of the type converts to itself
    typeof(x) === T && !(r === x || isequal(r, x)) && push!(out, LawFailure(X, x, "convert(T, x::T) is x", string(r)))
    return out
end

const _LAWS = Any[(Iterable, _laws_iterable), (Reiterable, _laws_reiterable), (HasTLength, _laws_hastlength),
                  (Indexable, _laws_indexable), (MutableIndexable, _laws_mutableindexable), (Resizable, _laws_resizable),
                  (Keyed, _laws_keyed)]

"""
    check_laws(X, samples) -> Vector{LawFailure}

The laws of the trait `X` and of its supertraits over sample values (traits §10.6), each sample a member of `X`: the
items' and states' types and Base's trait functions (`Iterable`); repetition (`Reiterable`); `length`'s count and type, and
a finite `IteratorSize` (`HasTLength`); each position read (`Indexable`); a write that reads back (`MutableIndexable`);
`push!` and `resize!` on a copy (`Resizable`); each iterated pair read back by key (`Keyed`); for `ConvertsTo{T}`, a `T`
or a raise, lossless under `isequal` where it returns, and the identity. A sample that is no member of `X` is a failure. Empty where every
law holds over the samples.
"""
function check_laws(@nospecialize(X), samples)
    out = LawFailure[]
    for x in samples
        if !(x isa X)
            push!(out, LawFailure(X, x, "the sample is a member", string(typeof(x), " is no member of ", X)))
            continue
        end
        if Base.unwrap_unionall(X) isa DataType && Base.unwrap_unionall(X).name === Base.unwrap_unionall(ConvertsTo).name
            _laws_convertsto(X, x, out)
            continue
        end
        for (Y, law) in _LAWS
            (X <: Y || Base.unwrap_unionall(X).name === Base.unwrap_unionall(Y).name) && x isa Y || continue
            try
                law(X, x, out)
            catch err
                push!(out, LawFailure(X, x, string("the laws of ", Y, " run"), sprint(showerror, err)))
            end
        end
    end
    return out
end
