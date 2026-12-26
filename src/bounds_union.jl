# A second reading of an entry whose type variable stands inside a type (`v::Vector{T}`): may the variable be a union
# (`Vector{Union{Missing, Float64}}`)? A measuring instrument of stage `uni` (E-1012; finding 1118), reached by no check and
# no option: only `Bounds.union_reading(m)` asks it.
#
# The check reads such an entry with `T` at one stand-in: two values read at `T` are of one type. Here `T` is the union of
# two stand-ins under its bound. So each value read at `T` is of one of two types nobody knows, two such values may be of
# two types, and a type made from a value (`[x]`, `Dict(x => 0)`) is none of `T`'s. The engine splits a union at a call, so
# it reads each arm by its own rules. Nothing else differs: the method is read by `check_bounds` at the signature given.

"The stand-ins that stand inside a type (not a tuple's element, whose variable is a value's own type), each once."
function inside_types(@nospecialize(sig))
    out = Any[]
    function walk(@nospecialize(T), inside::Bool, d::Int = 0)
        d > CUT && return
        if T isa Core.TypeofVararg
            isdefined(T, :T) && walk(T.T, inside, d + 1)
        elseif T isa Union
            walk(T.a, inside, d + 1); walk(T.b, inside, d + 1)
        elseif T isa UnionAll
            walk(T.body, inside, d + 1)
        elseif T isa DataType && TW.is_standin(T)
            inside && !in_identity(out, T) && push!(out, T)
        elseif T isa DataType && T.name === Type.body.name
            # (`Type{T}` alone names the variable and holds no value of it; `Type{Vector{T}}` a type made with it)
            p = T.parameters[1]
            p isa DataType && TW.is_standin(p) ? (inside && walk(p, true, d + 1)) : p isa Type && walk(p, inside, d + 1)
        elseif T isa DataType
            into = T.name !== Tuple.name && T.name !== DYNAMIC
            for p in T.parameters; p isa Type && walk(p, inside || into, d + 1); end
        end
    end
    for p in (Base.unwrap_unionall(sig)::DataType).parameters; walk(p, false); end
    return out
end

"A fresh stand-in under the bound of `S`."
function another(@nospecialize(S))
    k = TW._fresh_number()
    u = get(TW._UNDER_OF, S, nothing)
    return u === nothing ? TW.Opaque{k} : TW.opaque_under(u[1], k)
end

"The signature `cs` with each variable of `inside_types` (`only`: the one of that number) at a union of `n` fresh stand-ins under its bound; `nothing` where it has none."
function at_unions(cs::TW.CheckSignature, n::Int = 2, only::Int = 0)
    cs.sig === nothing && return nothing
    Ss = inside_types(cs.sig)
    only == 0 || (Ss = only <= length(Ss) ? Any[Ss[only]] : Any[])
    isempty(Ss) && return nothing
    sub = IdDict{Any,Any}()
    for S in Ss
        Xs = Any[another(S) for _ in 1:n]          # (none is the first reading's: `JOINED` is asked at these alone)
        any(isnothing, Xs) && return nothing
        sub[S] = Union{Xs...}
        foreach(X -> JOINED[X] = Any[Y for Y in Xs if Y !== X], Xs)
    end
    return TW.CheckSignature(cs.method, substitute(cs.sig, sub), cs.vars, cs.unhandled)
end

"""
    union_reading(m::Method; n = 2, only = 0, seconds = 12) -> Vector{Tuple{CheckSignature, BoundsVerdict}}

What the check says of the entry `m` where each variable inside a type (`only`: that one) is a union of `n` types under its
bound, one row per signature it is read at; empty where it has no such variable. A reading ends after `seconds`, without an
answer (arithmetic at a union makes types without end): `:noanswer`, with the first fault it noted, by a reading that ends there.
"""
function union_reading(m::Method; n::Int = 2, only::Int = 0, seconds::Real = 12)
    out = Tuple{TW.CheckSignature,BoundsVerdict}[]
    for cs in check_signatures_of(m)
        us = at_unions(cs, n, only)
        us === nothing || push!(out, (us, reading_at(us; seconds)))
    end
    return out
end
"The verdict of a method at one signature. (`first_only`: the reading ends at the first fault noted, which the whole reading may take back.)"
function reading_at(cs::TW.CheckSignature; seconds::Real = 12, first_only::Bool = false)
    m = cs.method
    UNION_READ[] = true; FIRST_ONLY[] = first_only; ENDED[] = false; UNTIL[] = time() + seconds
    v = try
        v = only(check_bounds(m.module; ms = Method[m], root = TW._package_root(m.module), at = cs, builds = false).verdicts)
        ENDED[] || return v
        # (what the reading's end itself leaves is no fault of the method's)
        fs = BoundsFault[f for f in v.faults if !any(s -> startswith(string(f.what), s), ("not yet: a statement typed outside the engine's rules", "returns ", "a branch needs a Bool: its condition is Any"))]
        BoundsVerdict(m, v.sig, :noanswer, fs, v.residuals, v.obligations, v.record, v.rt, v.read, v.rests)
    finally
        # (the code of a reading that was ended holds no answers: nothing of it is kept)
        ENDED[] && reset!()
        UNION_READ[] = FIRST_ONLY[] = ENDED[] = false; UNTIL[] = Inf
    end
    return first_only ? v : reading_at(cs; seconds, first_only = true)
end

# **What a reading rests on.** A call of a declared function has the declared result, whoever's it is: its method is read as
# an entry of its own, at one type for each variable. Called at a union, it has to pass this reading too. So has a method
# called at a value of a trait whose parameter the place leaves open (an item of a `Vector{Column}`): nobody says there that
# the parameter is no union (`open`).
"The methods of checked packages that a call runs with a variable inside a type at a union, or at an open parameter: `(method, open)`."
function at_union_calls(st::State, v::BoundsVerdict)
    out = Tuple{Method,Bool}[]
    for r in v.record
        r.kind === :operation && continue           # (its members' methods are entries, and which one runs nobody knows here)
        ps = (Base.unwrap_unionall(r.sig)::DataType).parameters
        u, o = any(p -> joint(p), ps), any(p -> left_open(p), ps[2:end])
        u || o || continue
        g = try first(generalize(st, r.sig)) catch; r.sig end
        ms = matches(lookup(g, 60, st.world; couldmode = true))
        ms isa Vector || continue
        for mm in ms
            m = (mm::Core.MethodMatch).method
            # (an operation at a trait is its members' methods, each an entry; a constructor Julia writes is checked at its callers)
            is_julias(m.module) || of_library(m) || TW._is_trait_method(m) || implicit_ctor(m) || any(x -> x[1] === m && x[2] == !u, out) || push!(out, (m, !u))
        end
    end
    return out
end
"Whether two stand-ins stand joined inside a type."
function joint(@nospecialize(T), inside::Bool = false, d::Int = 0)
    d > CUT && return true
    T isa Core.TypeofVararg && return isdefined(T, :T) && joint(T.T, inside, d + 1)
    T isa UnionAll && return joint(T.body, inside, d + 1)
    T isa Union && return inside && count(TW.is_standin, Base.uniontypes(T)) > 1 || any(t -> joint(t, inside, d + 1), Base.uniontypes(T))
    T isa DataType || return false
    into = T.name !== Tuple.name && T.name !== DYNAMIC && T.name !== Type.body.name
    return any(p -> p isa Type && joint(p, inside || into, d + 1), T.parameters)
end
"Whether a value's type names a trait whose parameter it leaves open."
function left_open(@nospecialize(T), d::Int = 0)
    d > CUT && return true
    T isa Core.TypeofVararg && return isdefined(T, :T) && left_open(T.T, d + 1)
    T isa Union && return left_open(T.a, d + 1) || left_open(T.b, d + 1)
    if T isa UnionAll
        TW._istrait_type(T) && return true
        u = Base.unwrap_unionall(T)
        return u isa DataType && (u.name === DYNAMIC || u.name === COMPILED) && left_open(T.var.ub, d + 1)
    end
    T isa DataType && (T.name === DYNAMIC || T.name === COMPILED) || return false
    p = T.parameters[1]
    return p isa Type && left_open(p, d + 1)
end
"""
    union_verdict(m::Method; open = true) -> (verdict, fault, method)

The reading of `m`, and of each method it reaches by calls at a union (`open`: or at an open parameter): `:pass`, or the
first that does not pass, with its fault.
"""
function union_verdict(m::Method; open::Bool = true)
    seen = IdSet{Method}(); work = Method[m]
    while !isempty(work)
        x = popfirst!(work)
        x in seen && continue
        push!(seen, x)
        verdict, fault, calls = get!(() -> read_alone(x), READ_ALONE, x)
        verdict === :pass || return verdict, fault, x
        for (c, o) in calls; o && !open || push!(work, c); end
    end
    return :pass, nothing, m
end
const READ_ALONE = IdDict{Method,Any}()
function read_alone(m::Method)
    calls = Tuple{Method,Bool}[]
    rows = Tuple{TW.CheckSignature,BoundsVerdict}[(cs, reading_at(something(at_unions(cs), cs))) for cs in check_signatures_of(m)]
    for (_, v) in rows
        v.verdict === :pass || return v.verdict, isempty(v.faults) ? nothing : first(v.faults), calls
        world = Base.get_world_counter()
        C = cache_of(world); root = TW._package_root(m.module)
        append!(calls, at_union_calls(State(root, world, C.bound, IdDict{Any,Bool}(), C.gmemo, notes_of(world, root), C, nothing), v))
    end
    return :pass, nothing, calls
end
