# What a member of Base's number sets need not write (traits §10.6). The sets state each operation their others determine:
# `x / n` is `x / oftype(x, n)`, `iszero(x)` is `x == zero(x)`. For each, the method table gives one of three answers at the
# member, never inference, for what a membership writes is part of the program's meaning:
# - the operation is missing: no method, or only one of Base's that the table below says is no answer. `@implement` writes it
#   from the others: a method at the member's own type, in the declaring module, as a block's method is;
# - a method serves: one of a package's, always, or one of Base's the table does not name or names as an answer;
# - Base's method promotes, and the owner's promotion with an `Int` leads to another type than the set states: an
#   `ImplementError` that names both.
# At a type the declaring package does not own nothing is written, and what is missing is the error (traits §12.1); a set the
# type is in already asks nothing again.
#
# Not a default, a method at the set: plain code calls these functions at abstract numbers (`max(::Integer, ::Integer)`),
# and would then ask whether its arguments may be members; each trait declared under the set ends that answer, and the
# code with it (`experiments/implementation/ops/README.md`, "The proxy").

# Each row: the set, the function, the arguments' names and types (`:Self`, `:TypeSelf`, or a type), the operation from the
# others, and what Base's own methods say at a number of a package's, each by its arguments' types:
# - `:no`: it is no answer;
# - `:yes`: it is the operation, from the others;
# - `:promotes`: it converts both to `promote_type(S, Int)`, or `S` with `Float64`: no answer where there is none, else that type's;
# - a type: it is the operation for a member under that type.
# (Two values of one family are asked at one shared variable; the matcher then finds `Tuple{Real,Real}` beside `Tuple{T,T} where {T <: Real}`.)
const _DERIVED = let S = :Self, T = :TypeSelf, A2 = Tuple{Any,Any}, N2 = Tuple{Number,Number}, R2 = Tuple{Real,Real}, I2 = Tuple{Integer,Integer}
    same(X) = Tuple{V,V} where {V <: X}
    # an operation beside an `Int`, or a `Float64`, on either side
    beside(X, f, base...; by = Int) = Any[(X, f, (:a => S, :n => by), Expr(:call, nameof(f), :a, :(oftype(a, n))), base),
                                          (X, f, (:n => by, :a => S), Expr(:call, nameof(f), :(oftype(a, n)), :a), base)]
    arith = (N2 => :promotes, I2 => :promotes)                   # (`+(x::Number, y::Number) = +(promote(x, y)...)`)
    order = (A2 => :no, R2 => :promotes)                         # (`x < y` is `isless(x, y)` there, and `x <= y` is `(x < y) | (x == y)`: at two types)
    Any[
        # a float's `-a` first: `zero(a) - a` is `0.0` at `0.0`, where `-0.0` is asked for
        (Base.FloatLike, -, (:a => S,), :(a * (zero(a) - one(a))), ()),
        (Base.Additive, -, (:a => S,), :(zero(a) - a), ()),
        # at the type: from the value's, where that is not from the type's (`_FROM_THE_TYPE`)
        (Base.Arithmetic, one, (:T => T,), :(one(zero(T))), ((Tuple{Type{V}} where {V <: Number}) => :no,)),   # (`convert(T, 1)`, which a number need not have)
        # a conversion from the `oftype` the member has (Base's `oftype` is the conversion: nothing is written from it, `_from_the_value`)
        (Base.Arithmetic, convert, (:T => T, :n => Int), :(oftype(zero(T), n)), ((Tuple{Type{V},Number} where {V <: Number}) => :no,)),
        (Base.FloatLike, convert, (:T => T, :n => Float64), :(oftype(zero(T), n)), ((Tuple{Type{V},Number} where {V <: Number}) => :no,)),
        (Base.IntegerLike, Float64, (:a => S,), :(Float64(Int(a))), ()),
        (Base.Floatable, convert, (:t => Type{Float64}, :a => S), :(Float64(a)), ((Tuple{Type{V},Number} where {V <: Number}) => :yes,)),
        (Base.IntegerLike, convert, (:t => Type{Int}, :a => S), :(Int(a)), ((Tuple{Type{V},Number} where {V <: Number}) => :yes,)),
        (Base.Bounded, typemin, (:T => T,), :(typemin(zero(T))), ()),
        (Base.Bounded, typemax, (:T => T,), :(typemax(zero(T))), ()),
        (Base.FloatLike, eps, (:T => T,), :(eps(one(zero(T)))), ()),
        (Base.FloatLike, typemax, (:T => T,), :(typemax(zero(T))), ()),
        # an integer beside an `Int` (a raise where the `Int` is no value of the member's)
        beside(Base.IntegerLike, +, arith...)..., beside(Base.IntegerLike, -, arith...)..., beside(Base.IntegerLike, *, arith...)...,
        beside(Base.IntegerLike, ==, A2 => :no, N2 => :promotes)...,      # (`===` at two types)
        (Base.IntegerLike, <, (:a => S, :n => Int), :(isless(a, oftype(a, n))), order), (Base.IntegerLike, <, (:n => Int, :a => S), :(isless(oftype(a, n), a)), order),
        (Base.IntegerLike, <=, (:a => S, :n => Int), :(!isless(oftype(a, n), a)), order), (Base.IntegerLike, <=, (:n => Int, :a => S), :(!isless(a, oftype(a, n))), order),
        (Base.IntegerLike, <, (:a => S, :b => S), :(isless(a, b)), (A2 => :yes, R2 => :no, same(Real) => :no)),                                   # (`isless(a, b)`; the second raises)
        (Base.IntegerLike, <=, (:a => S, :b => S), :(!isless(b, a)), (A2 => :yes, R2 => :yes, same(Real) => :yes)),                               # (`(a < b) | (a == b)`)
        (Base.IntegerLike, abs, (:a => S,), :(isless(a, zero(a)) ? zero(a) - a : a), (Tuple{Real} => :yes, Tuple{Signed} => :no, Tuple{Unsigned} => :yes)),   # (`flipsign`, which raises)
        (Base.IntegerLike, iszero, (:a => S,), :(a == zero(a)), (Tuple{Any} => :yes,)),
        # a float beside an `Int`
        beside(Base.FloatLike, +, arith...)..., beside(Base.FloatLike, -, arith...)..., beside(Base.FloatLike, *, arith...)..., beside(Base.FloatLike, /, N2 => :promotes)...,
        beside(Base.FloatLike, ==, A2 => :no, N2 => :promotes)..., beside(Base.FloatLike, <, order...)..., beside(Base.FloatLike, <=, order...)...,
        beside(Base.FloatLike, max, order...)..., beside(Base.FloatLike, min, order...)...,
        # and beside a `Float64`: a member with no promotion takes it at its own type
        beside(Base.FloatLike, +, arith...; by = Float64)..., beside(Base.FloatLike, -, arith...; by = Float64)..., beside(Base.FloatLike, *, arith...; by = Float64)...,
        beside(Base.FloatLike, /, N2 => :promotes; by = Float64)..., beside(Base.FloatLike, ==, A2 => :no, N2 => :promotes; by = Float64)...,
        beside(Base.FloatLike, <, order...; by = Float64)..., beside(Base.FloatLike, <=, order...; by = Float64)...,
        beside(Base.FloatLike, max, order...; by = Float64)..., beside(Base.FloatLike, min, order...; by = Float64)...,
        # `NaN` where either argument is one, else by `isless`, which orders `-0.0` before `0.0`: as for Base's floats. Base's methods
        # lose the `NaN` or the zero's sign: by `isless` alone, by `<`, or by a `signbit` that a member need not define
        (Base.FloatLike, max, (:a => S, :b => S), :(isnan(a) ? a : isnan(b) ? b : isless(a, b) ? b : a), (A2 => :no, R2 => :no, same(Real) => :no, same(AbstractFloat) => :no)),
        (Base.FloatLike, min, (:a => S, :b => S), :(isnan(a) ? a : isnan(b) ? b : isless(b, a) ? b : a), (A2 => :no, R2 => :no, same(Real) => :no, same(AbstractFloat) => :no)),
        (Base.FloatLike, iszero, (:a => S,), :(a == zero(a)), (Tuple{Any} => :yes,)),
        (Base.FloatLike, isfinite, (:a => S,), :(!isnan(a - a)), (Tuple{Number} => :yes, Tuple{Real} => :no, Tuple{AbstractFloat} => :yes, Tuple{Integer} => :no)),   # (`decompose`)
        (Base.FloatLike, isinf, (:a => S,), :(!isnan(a) & isnan(a - a)), (Tuple{Real} => :yes,)),
        (Base.FloatLike, inv, (:a => S,), :(one(a) / a), (Tuple{Number} => :yes, Tuple{Integer} => :no)),
        (Base.FloatLike, float, (:a => S,), :a, (Tuple{Any} => AbstractFloat,)),                                                       # (`AbstractFloat(a)`)
        (Base.FloatLike, abs2, (:a => S,), :(a * a), (Tuple{Number} => :yes, Tuple{Real} => :yes)),
        # (`x / abs(x)`, a `NaN` at an infinity; a conversion of `1` and `-1`, which a number need not have)
        (Base.FloatLike, sign, (:a => S,), :(a < zero(a) ? zero(a) - one(a) : zero(a) < a ? one(a) : a), (Tuple{Number} => :no, Tuple{Real} => :no, Tuple{Unsigned} => :no)),
        # (scaled, so that a square neither overflows nor vanishes; an infinity before a `NaN`, as Base's, whose method asks for `floatmin` and `fma`)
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
        end, (N2 => :no,)),
        # (by squaring; Base's raises at a negative power)
        (Base.FloatLike, ^, (:a => S, :n => Int), quote
            r = one(a)
            x = n < 0 ? one(a) / a : a
            k = unsigned(abs(n))              # (`typemin(Int)` too)
            while k > 0
                isodd(k) && (r = r * x)
                x = x * x
                k = k >> 1
            end
            return r
        end, (Tuple{Number,Integer} => :no,))]
end
# Base's methods that ask the type for what is asked of the value: where one serves the value, nothing at the type is written from it
const _FROM_THE_TYPE = Any[(one, Tuple{V} where {V <: Number}), (typemin, Tuple{V} where {V <: Real}), (typemax, Tuple{V} where {V <: Real}), (eps, Tuple{AbstractFloat})]
# the file of a written method: which methods are `@implement`'s own
const _DERIVE_FILE = Symbol(@__FILE__)

# an operation's text in the declaring module: the function of each call Base's, whatever the module binds, and each name one that no
# variable of the member's family bears (`Pair2{T} where {T <: FloatLike}`)
_own_name(s::Symbol) = Symbol("#", s)
_in_base(@nospecialize(ex)) = ex isa Symbol ? _own_name(ex) :
    Meta.isexpr(ex, :call) ? Expr(:call, GlobalRef(Base, ex.args[1]::Symbol), Any[_in_base(a) for a in ex.args[2:end]]...) :
    ex isa Expr ? Expr(ex.head, Any[_in_base(a) for a in ex.args]...) : ex

# --- the answer at a member ---------------------------------------------------------------------------------------------

# the call's type at the member, a family's variables shared by its arguments: two values of one member, not of two of the family
function _member_call(@nospecialize(f), args, @nospecialize(member))
    u = Base.unwrap_unionall(member)
    ps = Any[t === :Self ? u : t === :TypeSelf ? Type{u} : t for (_, t) in args]
    return Base.rewrap_unionall(Tuple{Core.Typeof(f), ps...}, member)
end
# what the row says of a method of Base's; `nothing` of any other
function _listed(m::Method, base)
    r = Base.moduleroot(m.module)
    (r === Base || r === Core) || return nothing
    sig = Base.rewrap_unionall(Tuple{(Base.unwrap_unionall(m.sig)::DataType).parameters[2:end]...}, m.sig)
    for (t, how) in base
        t == sig && return how
    end
    return nothing
end
# `:serves`, `:write`, a type of the member's and the one its promotion leads to, or a method that serves a part of the call and is not more
# specific than the method to write
function _member_answer(@nospecialize(call), @nospecialize(member), base, result::Symbol)
    ms = Base._methods_by_ftype(call, -1, Base.get_world_counter())
    ms isa Vector || return :serves
    part = nothing
    for match in ms
        m = (match::Core.MethodMatch).method
        (_is_trait_method(m) || _listed(m, base) !== nothing) && continue
        match.fully_covers && return :serves
        part === nothing && ccall(:jl_type_morespecific, Cint, (Any, Any), m.sig, call) == 0 && (part = m)
    end
    part === nothing || return part
    for match in ms
        m = (match::Core.MethodMatch).method
        (_is_trait_method(m) || !match.fully_covers) && continue
        how = _listed(m, base)
        how === :yes && return :serves
        how isa Type && return member <: how ? :serves : :write
        how === :promotes || return :write
        by = _is_float_call(call) ? Float64 : Int
        # (a test holds at any type both have; an integer beside an `Int` is an integer, of the family too)
        stated((S, P)) = result === :Bool || P === S || P === Float64 === by || (result === :IntegerLike && (P <: Base.IntegerLike || P <: member))
        Ps, open = _promoted_with(by, member)
        for p in Ps
            stated(p) || return p
        end
        return (member isa UnionAll ? open !== nothing && stated(open) : !isempty(Ps)) ? :serves : :write
    end
    return :write
end
# whether a call beside another type is one beside a `Float64`
_is_float_call(@nospecialize(call)) = any(p -> p === Float64, (Base.unwrap_unionall(call)::DataType).parameters[2:end])
# What `promote_type(S, by)` is, `by` `Int` or `Float64`: `(S, P)` at each type `S` asked where a rule names a concrete `P`, and whether the family
# has it at its variables as they stand. A member of one type is asked there. A family is in the set at every type of its variables, one that
# another package makes too: a rule that holds at some of them (`promote_rule(::Type{M{T}}, ::Type{T})`, at `Float64` alone) is none of the
# family's. So it is asked at its known types, of which each may lead to another type, and at a type of nobody's (`_open_type`).
function _promoted_with(@nospecialize(by), @nospecialize(member))
    known = Any[]
    isconcretetype(member) ? push!(known, member) : _types_of!(known, member, Ref(64))
    out = Any[]
    for S in known
        P = _promoted(S, by)
        P === nothing || push!(out, (S, P))
    end
    isconcretetype(member) && return out, nothing
    S = _open_type(member)
    P = S === nothing || length(out) < length(known) ? nothing : _promoted(S, by)
    return out, P === nothing ? nothing : (S, P)
end
_promoted(@nospecialize(S), @nospecialize(by)) = (P = try promote_type(S, by) catch; nothing end; P isa Type && isconcretetype(P) ? P : nothing)
# a family at a stand-in for each of its variables, as the check reads it: a type of which only the bounds are known
function _open_type(@nospecialize(member))
    cs = try check_signature(first(methods(promote_type)); sig = Base.rewrap_unionall(Tuple{typeof(identity), Base.unwrap_unionall(member)}, member)) catch; return nothing end
    return cs.sig === nothing ? nothing : (cs.sig::DataType).parameters[2]
end
# the concrete types of a family known here: its variables at a few common types and values that their bounds take
function _types_of!(out::Vector{Any}, @nospecialize(member), tries::Base.RefValue{Int})
    if !(member isa UnionAll)
        isconcretetype(member) && push!(out, member)
        return nothing
    end
    ub = member.var.ub
    for c in (ub isa Union ? Base.uniontypes(ub) : Any[ub, Float64, Float32, Int, 1, ComplexF64, String, Symbol, Nothing])
        (tries[] -= 1) < 0 && return nothing
        c isa Type && !(isconcretetype(c) && c <: ub) && continue
        c isa Type || ub === Any || continue
        S = try member{c} catch; continue end
        _types_of!(out, S, tries)
    end
    return nothing
end

"Write what `X` states and the member lacks at `member`: the methods go to `added`."
function _derive!(added::Vector{Method}, mod::Module, @nospecialize(X), @nospecialize(member))
    Xb = bare(X)
    u = Base.unwrap_unionall(member)
    (Xb isa DataType && u isa DataType && (Xb <: Base.Additive || Xb <: Base.Bounded || Xb <: Base.Floatable)) || return nothing
    istrait(u.name.wrapper) && return nothing                    # a trait in a set: its members are checked at their own
    wh = member isa UnionAll ? _where_exprs(member) : Any[]
    wh === nothing && return nothing
    foreign = !owns(owner(mod), _type_owner(member))
    write, problems = _runtime_site(_to_write, Xb, member, foreign)::Tuple{Vector{Any},Vector{String}}
    if !isempty(write) && foreign
        push!(problems, _runtime_site(_foreign_text, write, mod, member)::String)
    end
    isempty(problems) || throw(ImplementError(X, member, problems))
    ex = _type_expr(u)
    for (call, k) in write
        Y, f, args, text, _ = _DERIVED[k]
        body = _in_base(text)
        _stated_result(Y, f, args) === :Bool && (body = Expr(:(::), body, Bool))       # (`==`'s declared result, at a family too: traits §6.8)
        # (named by its value: at `GlobalRef(Base, :hypot)`, a name that Base only uses from `Base.Math`, a definition makes a new function)
        sig = Expr(:call, Expr(:., Base, QuoteNode(nameof(f))), Any[Expr(:(::), _own_name(n), t === :Self ? ex : t === :TypeSelf ? :(Type{$ex}) : t) for (n, t) in args]...)
        isempty(wh) || (sig = Expr(:where, sig, wh...))
        before = Set{Method}(methods(f))
        Core.eval(mod, Expr(:function, sig, Expr(:block, LineNumberNode(@__LINE__, _DERIVE_FILE), body)))
        for m in methods(f)
            m in before || push!(added, m)
        end
    end
    return nothing
end
# the result the set states: `Bool`, the member, or, for an integer beside an `Int`, a member of the set (`Int8(1) + 1` is an `Int`)
_stated_result(@nospecialize(Y), @nospecialize(f), args) =
    nameof(f)::Symbol in (:(==), :<, :<=, :iszero, :isfinite, :isinf) ? :Bool : Y === Base.IntegerLike && length(args) == 2 ? :IntegerLike : :Self
# the calls to write, each with its row, and what stands against the membership. A type of another package's that is in the
# set already has its owner's answer (`Float16` in `FloatLike`, declared a member of a package's trait below it).
function _to_write(@nospecialize(Xb), @nospecialize(member), foreign::Bool)
    write, problems = Any[], String[]
    others = Tuple{Any,Vector{String}}[]                         # the types other promotions lead to, and the operations
    for (k, (Y, f, args, _, base)) in enumerate(_DERIVED)
        (Xb <: Y && !(foreign && member <: Y)) || continue
        call = _member_call(f, args, member)
        any(w -> w[1] == call, write) && continue
        r = _member_answer(call, member, base, _stated_result(Y, f, args))
        r === :serves && continue
        if r isa Method
            push!(problems, "$(_callform(call)): the method $(_written_method(r)) serves a part of it, and one written for all of it would be ambiguous with that\n" *
                            "    fix: define it for the whole member before `@implement`, or in its block")
        elseif r isa Tuple
            r = (r..., _is_float_call(call) ? "a Float64" : "an Int")
            i = findfirst(o -> o[1] === r, others)
            i === nothing ? push!(others, (r, [_callform(call)])) : push!(others[i][2], _callform(call))
        elseif args[1][2] !== :TypeSelf || _from_the_value(f, member, args)
            push!(write, (call, k))
        end
    end
    for ((S, P, with), calls) in others
        push!(problems, "the promotion of $S with $with is $P (`promote_type`), so Base's methods, which promote, give $(P <: Base.IntegerLike ? "" : "a ")$P where the set states the member:\n" *
                        "      $(join(calls, "\n      "))\n    fix: a `promote_rule` to the member, or these at $member and the other type, before `@implement` or in its block")
    end
    return write, problems
end
# (from `zero(T)` too, which `Bounded` does not state: a member without it writes the operation itself)
function _from_the_value(@nospecialize(f), @nospecialize(member), args)
    w = Base.get_world_counter()
    _first_serving(_member_call(zero, (:T => :TypeSelf,), member), w) === nothing && return false
    if f === convert                                   # (from the member's own `oftype`; Base's is the conversion)
        m = _first_serving(_member_call(oftype, (:a => :Self, :n => args[2][2]), member), w)
        return m !== nothing && _listed(m, (Tuple{Any,Any} => :no,)) === nothing
    end
    m = _first_serving(_member_call(f, (:a => :Self,), member), w)
    m === nothing && return false
    for (g, t) in _FROM_THE_TYPE
        g === f && _listed(m, (t => :yes,)) !== nothing && return false
    end
    return true
end
function _foreign_text(write::Vector{Any}, mod::Module, @nospecialize(member))
    return "$(_owner_name(owner(mod))) does not own the type (owned by $(_owner_name(_type_owner(member)))), so `@implement` writes nothing at it, and it lacks\n" *
           "      $(join((_callform(w[1]) for w in write), "\n      "))\n" *
           "    fix: the type's owner declares the membership, in its package or an extension of it; or a type of your own that holds one"
end

# --- a later method at a written operation (traits §5.11) -----------------------------------------------------------------

# function => the methods written in the session and those of the images loaded
const _WRITTEN = IdDict{Any,Vector{Any}}()
const _WRITTEN_LISTS = Vector{Any}[]
_is_written(m::Method) = m.file === _DERIVE_FILE
function _record_written!(ms)
    for m in ms
        m isa Method && _is_written(m) || continue
        _first_serving(m.sig, Base.get_world_counter()) === m || continue      # (replaced, or taken away)
        fT = (Base.unwrap_unionall(m.sig)::DataType).parameters[1]
        fT isa DataType && isdefined(fT, :instance) && push!(_records_for!(_WRITTEN, _WRITTEN_LISTS, fT.instance), m)
    end
    return nothing
end
# the member a written method is at: its argument that is no `Int` and no `Float64`
function _written_member(m::Method)
    ps = (Base.unwrap_unionall(m.sig)::DataType).parameters
    p = ps[2] === Int || (ps[2] === Float64 && length(ps) == 3) ? ps[3] : ps[2]
    if p isa DataType && p.name === Type.body.name
        p = p.parameters[1]
        # `convert(::Type{Float64}, a::S)`: the member is the argument (declared: `Floatable`, `IntegerLike`)
        length(ps) == 3 && (p === Float64 || p === Int) && ps[3] !== Any && (p = ps[3])
    end
    return Base.rewrap_unionall(p, m.sig)
end
function _forget_written!(@nospecialize(member))
    was = Any[]
    for l in _WRITTEN_LISTS
        j = 0
        for i in eachindex(l)
            _written_member(l[i]::Method) == member && (push!(was, l[i]); continue)
            j += 1
            l[j] = l[i]
        end
        resize!(l, j)
    end
    return was
end
# the set whose row a written method is
function _written_set(m::Method, @nospecialize(member))
    for (Y, f, args, _, _) in _DERIVED
        m.sig == _member_call(f, args, member) && member <: Y && return Y
    end
    return Base.Additive
end
function _check_written(m::Method, ws::Vector{Any}, world::UInt)
    for w in ws
        w = w::Method
        w === m && continue
        s = typeintersect(w.sig, m.sig)
        (s === Union{} || !_would_win(m, s, world)) && continue
        S = _written_member(w)
        X = _written_set(w, S)
        throw(_method_refused(X, S, "`@implement $(nameof(X)) $S` has written $(_callform(w.sig)) from the member's other operations: a later method would replace it\n" *
                                    "    fix: define $(_written_method(m)) before `@implement`, or in its block"))
    end
    return nothing
end
