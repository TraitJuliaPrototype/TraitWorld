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

# --- the numeric hierarchy, the order, the bound (traits §10.6) ---------------------------------------------------------
# A comparison the laws can read: a `Bool`, else `nothing` (a symbolic member's `==` is an expression: its laws are
# identities of expressions, which values do not test, so they are skipped). Two values are the same where `isequal`
# says so, or `==` (`-0.0 + 0.0` is `0.0`, which `==` equates with `-0.0`; `NaN` is the same as itself by `isequal`).
_bool(r) = r isa Bool ? r : nothing
function _same(a, b)
    i = try _bool(isequal(a, b)) catch; nothing end
    i === true && return true
    e = try _bool(a == b) catch; nothing end
    (i === nothing && e === nothing) && return nothing
    return e === true
end
_raises(f) = try f(); false catch; true end
# the identities (`zero`, `one`) are laws where a value equals itself: an IEEE `NaN` does not (a complex number with a
# `NaN` part multiplies to `NaN` parts)
_reflexive(a) = (try _bool(a == a) catch; nothing end) !== false
# whether a member's arithmetic is exact, so that associativity and distributivity are laws for it (traits §10.6): the
# integers (modulo 2^n where `+` wraps), `Rational` of them, `Complex` of exact members. A float's is not.
_exact_arithmetic(@nospecialize(T)) = T <: IntegerLike || T <: Rational || (T <: Complex && _exact_arithmetic(real(T)))
_law!(out, X, x, ok, law, seen) = (ok === false && push!(out, LawFailure(X, x, law, seen)); out)

function _laws_additive(@nospecialize(X), a, out)
    z = zero(a)
    typeof(z) === typeof(a) || return push!(out, LawFailure(X, a, "zero(a) is of a's type", string(typeof(z))))
    s = a + z
    typeof(s) === typeof(a) || return push!(out, LawFailure(X, a, "a + b is of a's type (the contract is same-type)", string(typeof(s))))
    zt = try zero(typeof(a)) catch; nothing end
    zt === nothing || _law!(out, X, a, _same(zt, z), "zero(T) == zero(a) at the member's type", string(zt))
    _reflexive(a) || return out
    _law!(out, X, a, _same(s, a), "zero(a) is the identity of +: a + zero(a) == a", string(s))
    _law!(out, X, a, _same(a - z, a), "a - zero(a) == a", string(a - z))
    m = try -a catch; return out end                      # (an overflow may raise)
    _law!(out, X, a, _same(m, z - a), "-a == zero(a) - a", string(m))
end
# what an operation says must be what the member's others say (traits §10.6): `f()` against `g()`, of one type where
# `same`; nothing where the second raises (an `Int` that is no value of the member's)
function _agrees!(out, @nospecialize(X), a, law::String, f, g, same::Bool = true)
    r = try g() catch; return out end
    v = try f() catch err; return push!(out, LawFailure(X, a, law, string("raises ", typeof(err)))) end
    _law!(out, X, a, _same(v, r) !== false && (!same || typeof(v) === typeof(a)), law, string(v, " and ", r))
end
_laws_bound_type(@nospecialize(X), a, out) = (_agrees!(out, X, a, "typemin(T) == typemin(a)", () -> typemin(typeof(a)), () -> typemin(a));
                                              _agrees!(out, X, a, "typemax(T) == typemax(a)", () -> typemax(typeof(a)), () -> typemax(a)))
function _laws_beside_int(@nospecialize(X), a, out)
    for n in (0, 1, 3)
        b = try oftype(a, n) catch; continue end
        for (f, name) in ((<, "<"), (<=, "<="), (==, "=="))
            _agrees!(out, X, a, string("a ", name, " n == (a ", name, " oftype(a, n))"), () -> f(a, n), () -> f(a, b), false)
            _agrees!(out, X, a, string("n ", name, " a == (oftype(a, n) ", name, " a)"), () -> f(n, a), () -> f(b, a), false)
        end
        # (`isequal` of two types is `==` in Base: a key found as an `Int` must hash as it)
        (try isequal(a, n) catch; false end) === true && _law!(out, X, a, hash(a) == hash(n), "isequal(a, n) implies hash(a) == hash(n)", string("with n = ", n))
        # an integer's result beside an `Int` need not be the member's (`Int8(127) + 1` is 128): its mirror agrees
        fl = a isa FloatLike
        for (f, name) in ((+, "+"), (*, "*"), (-, "-"))
            fl && _agrees!(out, X, a, string("a ", name, " n == a ", name, " oftype(a, n)"), () -> f(a, n), () -> f(a, b))
            fl && _agrees!(out, X, a, string("n ", name, " a == oftype(a, n) ", name, " a"), () -> f(n, a), () -> f(b, a))
            fl || f === (-) || _agrees!(out, X, a, string("n ", name, " a == a ", name, " n"), () -> f(n, a), () -> f(a, n), false)
        end
    end
    _agrees!(out, X, a, "iszero(a) == (a == zero(a))", () -> iszero(a), () -> a == zero(a), false)
    return out
end
function _laws_additive2(@nospecialize(X), a, b, out)
    p = try a + b catch; return out end                   # (an overflow may raise: the laws hold where it returns)
    q = try b + a catch; return out end
    _law!(out, X, a, _same(p, q), "+ is commutative", string(a, " + ", b))
    if _exact_arithmetic(typeof(a))
        r = try (a + b) - b catch; return out end         # (an overflow may raise: the law holds where it returns)
        _law!(out, X, a, _same(r, a), "(a + b) - b == a, where + is exact", string("with b = ", b, ": ", r))
    end
    return out
end
function _laws_additive3(@nospecialize(X), a, b, c, out)
    _exact_arithmetic(typeof(a)) || return out
    l = try (a + b) + c catch; return out end
    r = try a + (b + c) catch; return out end
    _law!(out, X, a, _same(l, r), "+ is associative, where it is exact", string("with ", b, ", ", c))
end
function _laws_arithmetic(@nospecialize(X), a, out)
    o = one(a)
    typeof(o) === typeof(a) || return push!(out, LawFailure(X, a, "one(a) is of a's type", string(typeof(o))))
    _agrees!(out, X, a, "one(T) == one(a) at the member's type", () -> one(typeof(a)), () -> o)
    _reflexive(a) && _law!(out, X, a, _same(a * o, a), "one(a) is the identity of *: a * one(a) == a", string(a * o))
    z0 = try oftype(a, 0) catch; nothing end
    z0 === nothing || _law!(out, X, a, _same(z0, zero(a)), "oftype(a, 0) == zero(a)", string(z0))
    o1 = try oftype(a, 1) catch; nothing end
    o1 === nothing || _law!(out, X, a, _same(o1, o), "oftype(a, 1) == one(a)", string(o1))
    return out
end
function _laws_arithmetic2(@nospecialize(X), a, b, out)
    p = try a * b catch; return out end
    q = try b * a catch; return out end
    _law!(out, X, a, _same(p, q), "* is commutative", string(a, " * ", b))
end
function _laws_arithmetic3(@nospecialize(X), a, b, c, out)
    _exact_arithmetic(typeof(a)) || return out
    l = try (a * b) * c catch; return out end
    r = try a * (b * c) catch; return out end
    _law!(out, X, a, _same(l, r), "* is associative, where it is exact", string("with ", b, ", ", c))
    l = try a * (b + c) catch; return out end
    r = try a * b + a * c catch; return out end
    _law!(out, X, a, _same(l, r), "* distributes over +, where it is exact", string("with ", b, ", ", c))
end
function _laws_ordered2(@nospecialize(X), a, b, out)
    n = count((isless(a, b), isless(b, a), isequal(a, b)))
    n == 1 || push!(out, LawFailure(X, a, "exactly one of isless(a, b), isless(b, a), isequal(a, b) holds", string("with b = ", b, ": ", n)))
    return out
end
function _laws_ordered3(@nospecialize(X), a, b, c, out)
    (isless(a, b) && isless(b, c) && !isless(a, c)) &&
        push!(out, LawFailure(X, a, "isless is transitive", string(a, " < ", b, " < ", c)))
    return out
end
function _laws_bounded(@nospecialize(X), a, out)
    lo, hi = typemin(a), typemax(a)
    (typeof(lo) === typeof(a) && typeof(hi) === typeof(a)) ||
        return push!(out, LawFailure(X, a, "typemin(a) and typemax(a) are of a's type", string(typeof(lo), ", ", typeof(hi))))
    _laws_bound_type(X, a, out)
    (isless(a, lo) || isless(hi, a)) && push!(out, LawFailure(X, a, "typemin(a) <= a <= typemax(a)", string(lo, ", ", hi)))
    return out
end
function _laws_floatlike(@nospecialize(X), a, out)
    _law!(out, X, a, isnan(a) == !(a == a), "isnan(a) == !(a == a)", string(isnan(a)))
    e = eps(a)
    typeof(e) === typeof(a) || return push!(out, LawFailure(X, a, "eps(a) is of a's type", string(typeof(e))))
    # (finite by the contract's operations: equal to itself, and neither infinity, `typemax(a)` or `zero(a) - typemax(a)`)
    m = typemax(a)
    finite = a == a && !isequal(a, m) && !isequal(a, zero(a) - m)
    finite && _law!(out, X, a, isless(zero(a), e), "eps(a) > zero(a) where a is finite", string(e))
    (isnan(a) || !isless(m, a)) || push!(out, LawFailure(X, a, "no value is greater than typemax(a), its infinity, but NaN", string(m)))
    _reflexive(a) && _law!(out, X, a, _same(a / one(a), a), "a / one(a) == a", string(a / one(a)))
    _laws_floatlike_ieee(X, a, out)
end
function _laws_floatlike_ieee(@nospecialize(X), a, out)
    o = try oftype(a, 1.0) catch; nothing end
    o === nothing || _law!(out, X, a, _same(o, one(a)), "oftype(a, 1.0) == one(a)", string(o))
    _laws_beside_int(X, a, out)
    for n in (1, 3)
        _agrees!(out, X, a, "a / n == a / oftype(a, n)", () -> a / n, () -> a / oftype(a, n))
        _agrees!(out, X, a, "n / a == oftype(a, n) / a", () -> n / a, () -> oftype(a, n) / a)
        _agrees!(out, X, a, "max(a, n) == max(a, oftype(a, n))", () -> max(a, n), () -> max(a, oftype(a, n)))
        _agrees!(out, X, a, "min(a, n) == min(a, oftype(a, n))", () -> min(a, n), () -> min(a, oftype(a, n)))
        _agrees!(out, X, a, "max(n, a) == max(oftype(a, n), a)", () -> max(n, a), () -> max(oftype(a, n), a))
        _agrees!(out, X, a, "min(n, a) == min(oftype(a, n), a)", () -> min(n, a), () -> min(oftype(a, n), a))
    end
    _laws_float_edges(X, a, out)
    _agrees!(out, X, a, "isfinite(a) == !isnan(a - a)", () -> isfinite(a), () -> !isnan(a - a), false)
    _agrees!(out, X, a, "isinf(a) == !isnan(a) & isnan(a - a)", () -> isinf(a), () -> !isnan(a) & isnan(a - a), false)
    _agrees!(out, X, a, "float(a) == a", () -> float(a), () -> a)
    _agrees!(out, X, a, "sign(a) by the order", () -> sign(a), () -> a < zero(a) ? zero(a) - one(a) : zero(a) < a ? one(a) : a)
    _agrees!(out, X, a, "hypot(a, zero(a)) == abs(a)", () -> hypot(a, zero(a)), () -> abs(a))
    _agrees!(out, X, a, "eps(T) == eps(one(a))", () -> eps(typeof(a)), () -> eps(one(a)))
    _agrees!(out, X, a, "typemax(T) == typemax(a)", () -> typemax(typeof(a)), () -> typemax(a))
    isnan(a) || _law!(out, X, a, !(abs(a) < zero(a)), "abs(a) is not below zero(a) where a is no NaN", string(abs(a)))
    return out
end
# the zeros' signs and the `NaN`, where the member has them, and the least power
function _laws_float_edges(@nospecialize(X), a, out)
    z, m = zero(a), try oftype(a, -0.0) catch; return out end
    exactly(law, f, v) = (r = try f() catch err; return push!(out, LawFailure(X, a, law, string("raises ", typeof(err)))) end;
                          _law!(out, X, a, _bool(isequal(r, v)), law, string(r, " and ", v)))
    if _bool(isequal(z, m)) === false                     # `isequal` keeps `0.0` and `-0.0` apart
        exactly("-zero(a) is the negative zero", () -> -z, m)
        for (l, u) in ((m, z), (z, m))
            exactly("max of the two zeros is 0.0", () -> max(l, u), z)
            exactly("min of the two zeros is -0.0", () -> min(l, u), m)
        end
    end
    n = try z / z catch; return out end
    if isnan(n)
        for (f, name) in ((max, "max"), (min, "min"))
            _law!(out, X, a, isnan(f(a, n)) && isnan(f(n, a)), string(name, " is a NaN where either argument is one"), string(f(a, n), " and ", f(n, a)))
        end
        _law!(out, X, a, isnan(sign(n)), "sign(NaN) is a NaN", string(sign(n)))
    end
    _agrees!(out, X, a, "a ^ 0 == one(a)", () -> a^0, () -> one(a))
    _agrees!(out, X, a, "a ^ 1 == a", () -> a^1, () -> a)
    _agrees!(out, X, a, "one(a) ^ typemin(Int) == one(a)", () -> one(a)^typemin(Int), () -> one(a))
    abs(a) < one(a) + one(a) || isnan(a) || _agrees!(out, X, a, "a ^ typemin(Int) is zero(a) where abs(a) >= 2", () -> a^typemin(Int), () -> z)
    return out
end
function _laws_floatlike2(@nospecialize(X), a, b, out)
    # IEEE `<` agrees with the order where neither is a `NaN`: `isless` but not equal (`-0.0 < 0.0` is false)
    (isnan(a) || isnan(b)) || _law!(out, X, a, (a < b) == (isless(a, b) && !(a == b)), "a < b agrees with isless where neither is NaN", string("with b = ", b))
    (isnan(a) || isnan(b)) || _law!(out, X, a, (a <= b) == (a < b || a == b), "a <= b is a < b or a == b", string("with b = ", b))
    # (`/` of the same type, `*`'s inverse where nothing is lost: b * (a / b) == a is no law for a float)
    q = a / b
    typeof(q) === typeof(a) || push!(out, LawFailure(X, a, "a / b is of a's type", string(typeof(q))))
    return out
end
function _laws_integerlike(@nospecialize(X), a, out)
    _laws_beside_int(X, a, out)
    _agrees!(out, X, a, "abs(a) by the order", () -> abs(a), () -> isless(a, zero(a)) ? -a : a)
    for n in (-2, -1, 0, 1, 2, 7)
        r = try oftype(a, n) catch; continue end          # (it may raise `InexactError`)
        Int(r) == n || push!(out, LawFailure(X, a, "Int(oftype(a, n)) == n where it returns", string(n, " became ", r)))
    end
    # (mixed with an `Int` through promotion: the same value where `a + one(a)` does not wrap)
    s1 = try a + one(a) catch; nothing end
    (s1 === nothing || !isless(a, s1)) ||
        _law!(out, X, a, a + 1 == s1, "a + 1 == a + one(a) where it does not wrap (mixed with an Int through promotion)", string(a + 1))
    # `+` wraps at a member's width, or raises: at a bounded member, typemax(a) + one(a) is typemin(a) or a raise
    if a isa Bounded
        hi = typemax(a)
        w = try hi + one(hi) catch; nothing end
        (w === nothing || isequal(w, typemin(a))) ||
            push!(out, LawFailure(X, a, "+ wraps at the member's width or raises: typemax(a) + one(a) is typemin(a)", string(w)))
    end
    # the laws of the integers over ℤ, for the members that do not wrap (no bound, or a raise at it): a successor is larger
    nowrap = !(a isa Bounded) || _raises(() -> typemax(a) + one(a))
    if nowrap
        s = try a + one(a) catch; nothing end
        s === nothing || isless(a, s) || push!(out, LawFailure(X, a, "isless(a, a + one(a)), over ℤ where + does not wrap", string(s)))
    end
    return out
end
function _laws_integerlike2(@nospecialize(X), a, b, out)
    _law!(out, X, a, (a <= b) == !isless(b, a), "a <= b == !isless(b, a)", string("with b = ", b))
    _law!(out, X, a, (a < b) == isless(a, b), "a < b == isless(a, b)", string("with b = ", b))
    if !(a isa Bounded) || _raises(() -> typemax(a) + one(a))
        # an order kept by +, over ℤ where + does not wrap
        c = one(a)
        l = try a + c catch; nothing end
        r = try b + c catch; nothing end
        (l === nothing || r === nothing || !isless(a, b) || isless(l, r)) ||
            push!(out, LawFailure(X, a, "isless(a, b) implies isless(a + c, b + c), over ℤ where + does not wrap", string("with b = ", b)))
    end
    return out
end
# a member whose `==` is no `Bool` (a symbolic number): its results' types only, the contract being same-type
function _laws_types(@nospecialize(X), @nospecialize(Y), a, out)
    for (what, f) in ((Additive, () -> (a + a, a - a, -a, zero(a))), (Arithmetic, () -> (a * a, one(a), oftype(a, 1))))
        Y === what || continue
        rs = try f() catch err; return push!(out, LawFailure(X, a, string("the operations of ", Y, " run"), sprint(showerror, err))) end
        all(r -> typeof(r) === typeof(a), rs) ||
            push!(out, LawFailure(X, a, string("the operations of ", Y, " return a's type"), join(map(r -> string(typeof(r)), rs), ", ")))
    end
    return out
end
# the laws of one sample, of two and of three, by trait; two and three samples of one type (the contract is same-type)
const _NUMERIC_LAWS = Any[(Additive, _laws_additive, _laws_additive2, _laws_additive3),
                          (Arithmetic, _laws_arithmetic, _laws_arithmetic2, _laws_arithmetic3),
                          (Comparable, nothing, _laws_ordered2, _laws_ordered3),
                          (Bounded, _laws_bounded, nothing, nothing),
                          (FloatLike, _laws_floatlike, _laws_floatlike2, nothing),
                          (IntegerLike, _laws_integerlike, _laws_integerlike2, nothing)]
function _numeric_laws!(out, @nospecialize(X), samples)
    groups = IdDict{Any,Vector{Any}}()
    for x in samples
        x isa X || continue
        push!(get!(() -> Any[], groups, typeof(x)), x)
    end
    for (T, xs) in groups
        xs = xs[1:min(end, 12)]
        for (Y, one1, two, three) in _NUMERIC_LAWS
            (X <: Y && T <: Y) || continue
            # a member whose comparison is no `Bool` (a symbolic number): its laws are identities of expressions
            if _bool(try xs[1] == xs[1] catch; nothing end) === nothing && Y !== Comparable
                foreach(a -> _laws_types(X, Y, a, out), xs)
                continue
            end
            try
                one1 === nothing || foreach(a -> one1(X, a, out), xs)
                two === nothing || for a in xs, b in xs; two(X, a, b, out); end
                three === nothing || for a in xs, b in xs, c in xs; three(X, a, b, c, out); end
            catch err
                push!(out, LawFailure(X, xs[1], string("the laws of ", Y, " run"), sprint(showerror, err)))
            end
        end
    end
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
or a raise, lossless under `isequal` where it returns, and the identity. The numeric hierarchy's, over the samples of one
type: same-type results, `zero` and `one` the identities, `+` and `*` commutative, and associative and distributive where
the member's arithmetic is exact (`Additive`, `Arithmetic`); exactly one of `isless(a, b)`, `isless(b, a)`,
`isequal(a, b)`, `isless` transitive (`Comparable`); `typemin(a) <= a <= typemax(a)` (`Bounded`); `isnan`, `eps` and
`typemax` as the infinity (`FloatLike`); `Int(oftype(a, n)) == n`, `<=` by the order, `+` wrapping at the width or
raising, and the laws over ℤ for a member that does not wrap (`IntegerLike`); and what each operation beside an `Int`, each test and each value at the type
says against the operation that determines it (`x / 3` and `x / oftype(x, 3)`). A member whose `==` is no `Bool` (a
symbolic number) is tested for its types only. A sample that is no member of `X` is a failure. Empty where every
law holds over the samples.
"""
function check_laws(@nospecialize(X), samples)
    out = LawFailure[]
    any(Y -> X <: Y, (Additive, Comparable, Bounded)) && _numeric_laws!(out, X, samples)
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
