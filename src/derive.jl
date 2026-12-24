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
    Any[(Base.Additive, -, (:a => S,), :(zero(a) - a)),
        (Base.Arithmetic, one, (:T => T,), :(one(zero(T)))),
        (Base.Bounded, typemin, (:T => T,), :(typemin(zero(T)))),
        (Base.Bounded, typemax, (:T => T,), :(typemax(zero(T)))),
        # an integer beside an `Int` (a raise where the `Int` is no value of the member's)
        (Base.IntegerLike, +, (:a => S, :n => Int), :(a + oftype(a, n))), (Base.IntegerLike, +, (:n => Int, :a => S), :(oftype(a, n) + a)),
        (Base.IntegerLike, -, (:a => S, :n => Int), :(a - oftype(a, n))), (Base.IntegerLike, -, (:n => Int, :a => S), :(oftype(a, n) - a)),
        (Base.IntegerLike, *, (:a => S, :n => Int), :(a * oftype(a, n))), (Base.IntegerLike, *, (:n => Int, :a => S), :(oftype(a, n) * a)),
        (Base.IntegerLike, <, (:a => S, :b => S), :(isless(a, b))),
        (Base.IntegerLike, <=, (:a => S, :b => S), :(!isless(b, a))),
        (Base.IntegerLike, <, (:a => S, :n => Int), :(isless(a, oftype(a, n)))), (Base.IntegerLike, <, (:n => Int, :a => S), :(isless(oftype(a, n), a))),
        (Base.IntegerLike, <=, (:a => S, :n => Int), :(!isless(oftype(a, n), a))), (Base.IntegerLike, <=, (:n => Int, :a => S), :(!isless(a, oftype(a, n)))),
        (Base.IntegerLike, abs, (:a => S,), :(isless(a, zero(a)) ? zero(a) - a : a)),
        (Base.IntegerLike, iszero, (:a => S,), :(a == zero(a))),
        # a float beside an `Int`
        (Base.FloatLike, +, (:a => S, :n => Int), :(a + oftype(a, n))), (Base.FloatLike, +, (:n => Int, :a => S), :(oftype(a, n) + a)),
        (Base.FloatLike, -, (:a => S, :n => Int), :(a - oftype(a, n))), (Base.FloatLike, -, (:n => Int, :a => S), :(oftype(a, n) - a)),
        (Base.FloatLike, *, (:a => S, :n => Int), :(a * oftype(a, n))), (Base.FloatLike, *, (:n => Int, :a => S), :(oftype(a, n) * a)),
        (Base.FloatLike, /, (:a => S, :n => Int), :(a / oftype(a, n))), (Base.FloatLike, /, (:n => Int, :a => S), :(oftype(a, n) / a)),
        (Base.FloatLike, <, (:a => S, :n => Int), :(a < oftype(a, n))), (Base.FloatLike, <, (:n => Int, :a => S), :(oftype(a, n) < a)),
        (Base.FloatLike, <=, (:a => S, :n => Int), :(a <= oftype(a, n))), (Base.FloatLike, <=, (:n => Int, :a => S), :(oftype(a, n) <= a)),
        (Base.FloatLike, iszero, (:a => S,), :(a == zero(a))),
        (Base.FloatLike, isfinite, (:a => S,), :(!isnan(a - a))),
        (Base.FloatLike, isinf, (:a => S,), :(!isnan(a) & isnan(a - a))),
        (Base.FloatLike, inv, (:a => S,), :(one(a) / a)),
        (Base.FloatLike, float, (:a => S,), :a),
        (Base.FloatLike, sign, (:a => S,), :(a < zero(a) ? zero(a) - one(a) : zero(a) < a ? one(a) : a)),
        (Base.FloatLike, eps, (:T => T,), :(eps(one(zero(T))))),
        (Base.FloatLike, typemax, (:T => T,), :(typemax(zero(T)))),
        # (`max` and `min` give a `NaN` where either argument is one, as Base's do)
        (Base.FloatLike, max, (:a => S, :b => S), :(isnan(a) ? a : isnan(b) ? b : a < b ? b : a)),
        (Base.FloatLike, min, (:a => S, :b => S), :(isnan(a) ? a : isnan(b) ? b : b < a ? b : a)),
        (Base.FloatLike, max, (:a => S, :n => Int), :(max(a, oftype(a, n)))),
        (Base.FloatLike, min, (:a => S, :n => Int), :(min(a, oftype(a, n)))),
        (Base.FloatLike, abs2, (:a => S,), :(a * a)),
        # (scaled, so that a square neither overflows nor vanishes; an infinity before a `NaN`, as Base's)
        (Base.FloatLike, hypot, (:a => S, :b => S), quote
            p = abs(a)
            q = abs(b)
            (p == typemax(p) || q == typemax(q)) && return typemax(p)
            (isnan(p) || isnan(q)) && return p + q
            x = p < q ? q : p
            y = p < q ? p : q
            x == zero(x) && return x
            r = y / x
            return x * sqrt(one(x) + r * r)
        end),
        # (by squaring)
        (Base.FloatLike, ^, (:a => S, :n => Int), quote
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

# an operation's text in the declaring module: the function of each call Base's, whatever the module binds, and each name one that no
# variable of the member's family bears (`Pair2{T} where {T <: FloatLike}`)
_own_name(s::Symbol) = Symbol("#", s)
_in_base(@nospecialize(ex)) = ex isa Symbol ? _own_name(ex) :
    Meta.isexpr(ex, :call) ? Expr(:call, GlobalRef(Base, ex.args[1]::Symbol), Any[_in_base(a) for a in ex.args[2:end]]...) :
    ex isa Expr ? Expr(ex.head, Any[_in_base(a) for a in ex.args]...) : ex

# Whether the member has the operation: a method of its packages' (which the check judges), or one of Base's whose result
# there is the declared one. None is
# - a comparison with an `Int`, `max` or `min` by a method of Base's at every type: `x <= y` is `(x < y) | (x == y)` there,
#   where `==` of two types that no method compares is `===`, and `max` goes by `isless`, which loses a `NaN`;
# - a promoting method at a type with no promotion rule of its own: it raises, at each value. (Inference says so at a
#   concrete type, not at a family.)
function _has_operation(@nospecialize(f), @nospecialize(tt), @nospecialize(S), same::Bool)
    m = _first_serving(Tuple{Core.Typeof(f), tt.parameters...}, Base.get_world_counter())
    m === nothing && return false
    r = Base.moduleroot(m.module)
    (r === Base || r === Core) || return true
    mixed = Int in tt.parameters
    if mixed ? f in (<, <=) : f in (max, min)
        all(p -> _upper(p) === Any, Base.unwrap_unionall(m.sig).parameters[2:end]) && return false
    end
    mixed && f !== (^) && S isa UnionAll && !_promotes(S) && return false
    rt = Base.infer_return_type(f, tt)
    return rt !== Union{} && (!same || rt <: S)
end
# whether a package gives the family a promotion with an `Int`
function _promotes(@nospecialize(S))
    T = Base.rewrap_unionall(Type{Base.unwrap_unionall(S)}, S)
    return any(tt -> any(m -> Base.moduleroot(m.module) !== Base, methods(promote_rule, tt)), (Tuple{T, Type{Int}}, Tuple{Type{Int}, T}))
end

"Write what `X` states, and neither the member nor Base's methods give it, at `member`: the methods go to `added`."
function _derive!(added::Vector{Method}, mod::Module, @nospecialize(X), @nospecialize(member))
    Xb = bare(X)
    u = Base.unwrap_unionall(member)
    (Xb isa DataType && u isa DataType && (Xb <: Base.Additive || Xb <: Base.Bounded)) || return nothing
    istrait(u.name.wrapper) && return nothing                    # a trait in a set: its members are checked at their own
    wh = member isa UnionAll ? _where_exprs(member) : Any[]
    wh === nothing && return nothing
    ex = _type_expr(u)
    for (Y, f, args, text) in _DERIVED
        Xb <: Y || continue
        # (from `zero(T)`, which `Bounded` does not state: a member without it writes the operation itself)
        args[1][2] === :TypeSelf && _first_serving(Tuple{typeof(zero), Base.rewrap_unionall(Type{u}, member)}, Base.get_world_counter()) === nothing && continue
        tt = Tuple{Any[t === :Self ? member : t === :TypeSelf ? Base.rewrap_unionall(Type{u}, member) : t for (_, t) in args]...}
        _runtime_site(_has_operation, f, tt, member, f !== (<) && f !== (<=) && !(Y === Base.IntegerLike) && !(f in (iszero, isfinite, isinf))) && continue
        # (named by its value: at `GlobalRef(Base, :hypot)`, a name that Base only uses from `Base.Math`, a definition makes a new function)
        sig = Expr(:call, Expr(:., Base, QuoteNode(nameof(f))), Any[Expr(:(::), _own_name(n), t === :Self ? ex : t === :TypeSelf ? :(Type{$ex}) : t) for (n, t) in args]...)
        isempty(wh) || (sig = Expr(:where, sig, wh...))
        before = Set{Method}(methods(f))
        Core.eval(mod, Expr(:function, sig, Expr(:block, LineNumberNode(@__LINE__, Symbol(@__FILE__)), _in_base(text))))
        for m in methods(f)
            m in before || push!(added, m)
        end
    end
    return nothing
end
