# What a member of Base's number sets need not write (traits §10.6). The sets state each operation their others determine:
# `x / n` is `x / oftype(x, n)`, `iszero(x)` is `x == zero(x)`. Where neither the member's packages nor Base's own methods
# give one at the member, `@implement` writes it from the others: a method at the member's own type, in the declaring
# module, as a block's method is.
#
# Not a default, a method at the set: plain code calls these functions at abstract numbers (`max(::Integer, ::Integer)`),
# and would then ask whether its arguments may be members; each trait declared under the set ends that answer, and the
# code with it (`experiments/implementation/ops/README.md`, "The proxy").

# (trait, function, the arguments' names and types (`:Self`, `:TypeSelf`, or a type), the operation from the others)
const _DERIVED = let S = :Self, T = :TypeSelf
    Any[(Additive, -, (:a => S,), :(zero(a) - a)),
        (Arithmetic, one, (:T => T,), :(one(zero(T)))),
        (Bounded, typemin, (:T => T,), :(typemin(zero(T)))),
        (Bounded, typemax, (:T => T,), :(typemax(zero(T)))),
        # an integer beside an `Int` (a raise where the `Int` is no value of the member's)
        (IntegerLike, +, (:a => S, :n => Int), :(a + oftype(a, n))), (IntegerLike, +, (:n => Int, :a => S), :(oftype(a, n) + a)),
        (IntegerLike, -, (:a => S, :n => Int), :(a - oftype(a, n))), (IntegerLike, -, (:n => Int, :a => S), :(oftype(a, n) - a)),
        (IntegerLike, *, (:a => S, :n => Int), :(a * oftype(a, n))), (IntegerLike, *, (:n => Int, :a => S), :(oftype(a, n) * a)),
        (IntegerLike, <, (:a => S, :b => S), :(isless(a, b))),
        (IntegerLike, <=, (:a => S, :b => S), :(!isless(b, a))),
        (IntegerLike, <, (:a => S, :n => Int), :(isless(a, oftype(a, n)))), (IntegerLike, <, (:n => Int, :a => S), :(isless(oftype(a, n), a))),
        (IntegerLike, <=, (:a => S, :n => Int), :(!isless(oftype(a, n), a))), (IntegerLike, <=, (:n => Int, :a => S), :(!isless(a, oftype(a, n)))),
        (IntegerLike, abs, (:a => S,), :(isless(a, zero(a)) ? zero(a) - a : a)),
        (IntegerLike, iszero, (:a => S,), :(a == zero(a))),
        # a float beside an `Int`
        (FloatLike, +, (:a => S, :n => Int), :(a + oftype(a, n))), (FloatLike, +, (:n => Int, :a => S), :(oftype(a, n) + a)),
        (FloatLike, -, (:a => S, :n => Int), :(a - oftype(a, n))), (FloatLike, -, (:n => Int, :a => S), :(oftype(a, n) - a)),
        (FloatLike, *, (:a => S, :n => Int), :(a * oftype(a, n))), (FloatLike, *, (:n => Int, :a => S), :(oftype(a, n) * a)),
        (FloatLike, /, (:a => S, :n => Int), :(a / oftype(a, n))), (FloatLike, /, (:n => Int, :a => S), :(oftype(a, n) / a)),
        (FloatLike, <, (:a => S, :n => Int), :(a < oftype(a, n))), (FloatLike, <, (:n => Int, :a => S), :(oftype(a, n) < a)),
        (FloatLike, <=, (:a => S, :n => Int), :(a <= oftype(a, n))), (FloatLike, <=, (:n => Int, :a => S), :(oftype(a, n) <= a)),
        (FloatLike, iszero, (:a => S,), :(a == zero(a))),
        (FloatLike, isfinite, (:a => S,), :(!isnan(a - a))),
        (FloatLike, isinf, (:a => S,), :(!isnan(a) & isnan(a - a))),
        (FloatLike, inv, (:a => S,), :(one(a) / a)),
        (FloatLike, float, (:a => S,), :a),
        (FloatLike, sign, (:a => S,), :(a < zero(a) ? zero(a) - one(a) : zero(a) < a ? one(a) : a)),
        (FloatLike, eps, (:T => T,), :(eps(one(zero(T))))),
        (FloatLike, typemax, (:T => T,), :(typemax(zero(T)))),
        # (`max` and `min` give a `NaN` where either argument is one, as Base's do)
        (FloatLike, max, (:a => S, :b => S), :(isnan(a) ? a : isnan(b) ? b : a < b ? b : a)),
        (FloatLike, min, (:a => S, :b => S), :(isnan(a) ? a : isnan(b) ? b : b < a ? b : a)),
        (FloatLike, max, (:a => S, :n => Int), :(max(a, oftype(a, n)))),
        (FloatLike, min, (:a => S, :n => Int), :(min(a, oftype(a, n)))),
        (FloatLike, clamp, (:a => S, :lo => Int, :hi => Int), :(clamp(a, oftype(a, lo), oftype(a, hi)))),
        (FloatLike, abs2, (:a => S,), :(a * a)),
        # (scaled, so that a square neither overflows nor vanishes)
        (FloatLike, hypot, (:a => S, :b => S), quote
            x = max(abs(a), abs(b))
            y = min(abs(a), abs(b))
            (x == zero(x) || x == typemax(x)) && return x
            r = y / x
            return x * sqrt(one(x) + r * r)
        end),
        # (by squaring)
        (FloatLike, ^, (:a => S, :n => Int), quote
            r = one(a)
            x = n < 0 ? one(a) / a : a
            k = abs(n)
            while k > 0
                isodd(k) && (r = r * x)
                x = x * x
                k = k >> 1
            end
            return r
        end)]
end

# the calls of an operation's text, each Base's function whatever the declaring module binds
_in_base(@nospecialize(ex)) = ex isa Symbol && isdefined(Base, ex) && getglobal(Base, ex) isa Function ? GlobalRef(Base, ex) :
    Meta.isexpr(ex, :call) ? Expr(:call, _in_base(ex.args[1]), Any[a isa Expr ? _in_base(a) : a for a in ex.args[2:end]]...) :
    ex isa Expr ? Expr(ex.head, Any[a isa Expr ? _in_base(a) : a for a in ex.args]...) : ex

# whether the member has the operation: a method of its packages' (which the check judges), or one of Base's whose result
# there is the declared one (Base's `x / n` promotes, and raises at every value of a type with no promotion)
function _has_operation(@nospecialize(f), @nospecialize(tt), @nospecialize(S), same::Bool)
    m = _first_serving(Tuple{Core.Typeof(f), tt.parameters...}, Base.get_world_counter())
    m === nothing && return false
    r = Base.moduleroot(m.module)
    (r === Base || r === Core) || return true
    rt = Base.infer_return_type(f, tt)
    return rt !== Union{} && (!same || rt <: S)
end

"Write what `X` states, and neither the member nor Base's methods give it, at `member`: the methods go to `added`."
function _derive!(added::Vector{Method}, mod::Module, @nospecialize(X), @nospecialize(member))
    Xb = bare(X)
    u = Base.unwrap_unionall(member)
    (Xb isa DataType && u isa DataType && (Xb <: Additive || Xb <: Bounded)) || return nothing
    istrait(u.name.wrapper) && return nothing                    # a trait in a set: its members are checked at their own
    wh = member isa UnionAll ? _where_exprs(member) : Any[]
    wh === nothing && return nothing
    ex = _type_expr(u)
    for (Y, f, args, text) in _DERIVED
        Xb <: Y || continue
        at = args[1][2] === :TypeSelf
        tt = Tuple{Any[t === :Self ? member : t === :TypeSelf ? Type{<:member} : t for (_, t) in args]...}
        _runtime_site(_has_operation, f, tt, member, f !== (<) && f !== (<=) && !(Y === IntegerLike) && !(f in (iszero, isfinite, isinf))) && continue
        sig = Expr(:call, GlobalRef(Base, nameof(f)), Any[Expr(:(::), n, t === :Self ? ex : t === :TypeSelf ? :(Type{$ex}) : t) for (n, t) in args]...)
        isempty(wh) || (sig = Expr(:where, sig, wh...))
        before = Set{Method}(methods(f))
        Core.eval(mod, Expr(:function, sig, Expr(:block, LineNumberNode(@__LINE__, Symbol(@__FILE__)), _in_base(text))))
        for m in methods(f)
            m in before || push!(added, m)
        end
    end
    return nothing
end
