# **The check with unions** (part of the module `Bounds`; `check_fully_typed(M; unions = true)`, off as shipped). A call may bind a method's variable to a
# union: `f(Union{Int, Missing}[1, missing])` at `f(v::Vector{T}) where {T}`. The package check reads such a `T` as one type. Here it is read *open*, a type
# that may be a union of types (the model's `Ci`, `experiments/formal`):
# - `T` stands for `Union{T, T_2}`, two stand-ins under its bound: a `Vector{T}` holds values of two types, and `T` is no `DataType`. A variable bounded by a
#   union stands for the whole of it.
# - A call gives a union to a named variable of another checked method only where that method is right at one too. The methods may call each other, so the
#   answer is the largest set of variables for which all of it holds.
# - Where a method is not right with every variable open, they are asked one by one, in the order written, each beside those open already. The others need one type.

# --- two stand-ins for one variable (the main path asks for them where `TWO` is set) ---
# the variable of two stand-ins that stand for one read as a union
function _gen_two(st::State, @nospecialize(S), vars, depth)
    U = of_two(S, twin(S))
    haskey(vars, U) && return vars[U]
    st.bound[U] = st.bound[S]
    B = _gen(st, st.bound[S], vars, depth + 1)
    return vars[U] = TypeVar(Symbol("_S", length(vars) + 1), B)
end
# a stand-in's other one (`nothing`: it is none of two), and its place among the types of a union (0: none)
function twin(@nospecialize(S))
    n = TW.twin_of(TW.standin_id(S))
    n == 0 && return nothing
    S.name === TW._OPAQUE_NAME && return TW.Opaque{n}
    return TW.opaque_under(supertype(S), n)
end
# (the union of the two, written in one order: Julia keeps that of `Opaque{1}` and `Opaque{2}` as written)
of_two(@nospecialize(S), @nospecialize(S2)) = TW.standin_id(S) < TW.standin_id(S2) ? Union{S, S2} : Union{S2, S}
function twin_in(us::Vector, i::Int)
    n = us[i] isa DataType ? TW.standin_id(us[i]) : 0
    (n == 0 || (n = TW.twin_of(n)) == 0) && return 0
    return something(findfirst(x -> x isa DataType && TW.standin_id(x) == n, us), 0)
end
# what an arm knows of a variable read as a union (`narrowed_spec`: of a stand-in, `met` its bound there, `exact` its type) it knows of each of the two
function each_of_two!(st::State, met::IdDict{Any,Any}, exact::IdDict{Any,Any})
    for (U, X) in collect(exact)
        U isa Union || continue
        for S in Base.uniontypes(U); haskey(exact, S) || (exact[S] = haskey(met, S) ? ask_meet(st, X, met[S]) : X); end
    end
    for (U, I) in collect(met)
        U isa Union || continue
        delete!(met, U)
        for S in Base.uniontypes(U); met[S] = ask_meet(st, get(() -> bound_of(st, S), met, S), I); end
    end
    return nothing
end
# and where both are narrowed, the two new ones are a variable's two again
function keep_twins!(sub::IdDict{Any,Any}, @nospecialize(S), @nospecialize(v))
    S2 = twin(S)
    w = S2 === nothing ? nothing : get(sub, S2, nothing)
    (w === nothing || v === nothing || w === v || !TW.is_standin(v) || !TW.is_standin(w)) && return nothing
    TW.TWINS[TW.standin_id(v)] = TW.standin_id(w); TW.TWINS[TW.standin_id(w)] = TW.standin_id(v)
    return nothing
end

# --- the readings ---
"A call that binds a named variable of a checked method to a union: the method, the variable, the call, and its line."
struct UnionNeed
    method::Method
    var::Symbol
    at::Any
    file::Symbol
    line::Int
end
"One reading of a method with the variables `open` at unions: its faults, the calls that give a union on, and the calls of Julia's functions at one, answered by what is declared of them."
struct UnionReading
    faults::Vector{BoundsFault}
    needs::Vector{UnionNeed}
    julias::Vector{Any}
end
"""
What the check with unions says of a method: `vars`, its variables that a call may bind to a union, each with its bound; `open`, those at which the method
is right at a union; `reading`, what was found with every one of them open; `unmet`, the calls among its needs that no method answers.
"""
struct UnionVerdict
    method::Method
    vars::Vector{Pair{Symbol,Any}}
    open::Vector{Symbol}
    reading::UnionReading
    unmet::Vector{UnionNeed}
end
takes_unions(v::UnionVerdict) = length(v.open) == length(v.vars)

mutable struct UnionCheck
    readings::Dict{Tuple{Method,Vector{Symbol}},UnionReading}
    vars::IdDict{Method,Vector{Pair{Symbol,Any}}}
    open::IdDict{Method,Vector{Symbol}}        # what is thought of each method so far: it only shrinks
    order::Vector{Method}
    alone::IdDict{Method,Bool}                 # whether the method passes the check as shipped, read by itself
end
UnionCheck() = UnionCheck(Dict{Tuple{Method,Vector{Symbol}},UnionReading}(), IdDict{Method,Vector{Pair{Symbol,Any}}}(), IdDict{Method,Vector{Symbol}}(), Method[], IdDict{Method,Bool}())
union_vars(U::UnionCheck, m::Method) = get!(() -> TW.union_variables(is_kwcall(m) && keywords(m) !== nothing ? keywords(m).sig : m.sig), U.vars, m)
passes_alone(U::UnionCheck, m::Method) = get!(U.alone, m) do
    css = check_signatures_of(m)
    all(cs -> cs.sig !== nothing && passes(check_bounds(m.module; ms = Method[m], at = cs, builds = false)), css)
end

# whether a variable's value may be of several types: a union, a trait, an abstract type
several(@nospecialize(x)) = (x isa TypeVar && (x = x.ub); x isa Type && !CC.isType(x) && !isconcretetype(Base.unwrap_unionall(x)) && !(x isa DataType && x.name === Tuple.name && Base.isdispatchtuple(x)))
inside_several(@nospecialize(p)) = p isa Union ? inside_several(p.a) || inside_several(p.b) : p isa UnionAll ? inside_several(p.body) :
    p isa DataType && any(q -> p.name === Tuple.name ? inside_several(q) : q isa Type && (several(q) || inside_several(q)), p.parameters)
# whether the check answers for a method: one of a fully typed package, or of the package asked
answered_for(m::Method, root::Module) = !TW._is_machinery(m) && (within(m.module, root) || (TW._module_mode(m.module) != 0 && !is_julias(m.module)))
# the calls of a reading that bind a named variable of a checked method to several types
function union_needs!(out::UnionReading, U::UnionCheck, v::BoundsVerdict)
    world, root = Base.get_world_counter(), TW._package_root(v.method.module)
    for r in v.record
        u = Base.unwrap_unionall(r.sig)
        u isa DataType && any(inside_several, u.parameters) || continue
        ft = u.parameters[1]
        fm = fn_module(ft === typeof(Core.kwcall) && length(u.parameters) >= 3 ? u.parameters[3] : ft)
        is_julias(fm) && !any(x -> x === r.sig, out.julias) && push!(out.julias, r.sig)
        ss = _splits_of(r.sig)
        for s in (ss isa Vector ? ss : (r.sig,))
            ms = matches(lookup(s, 60, world))
            ms isa Vector || continue
            for mm in ms
                m = (mm::Core.MethodMatch).method
                answered_for(m, root) || continue
                vs = union_vars(U, m)
                isempty(vs) && continue
                names = Symbol[]
                t = m.sig
                while t isa UnionAll; push!(names, t.var.name); t = t.body; end
                env = (ccall(:jl_type_intersection_with_env, Any, (Any, Any), s, m.sig)::Core.SimpleVector)[2]::Core.SimpleVector
                for (i, n) in enumerate(names)
                    any(p -> p.first === n, vs) && i <= length(env) && several(env[i]) || continue
                    any(x -> x.method === m && x.var === n && x.at === s, out.needs) && continue
                    file, line = row_place(r)
                    push!(out.needs, UnionNeed(m, n, s, file, line))
                end
            end
        end
    end
    return out
end
# the line of a call of the record (a method's own code, as written)
function row_place(r::CallRow)
    src = try Base.uncompressed_ast(r.method) catch; return (r.method.file, Int(r.method.line)) end
    di = try Base.IRShow.buildLineInfoNode(src.debuginfo, r.method, r.pc) catch; nothing end
    (di === nothing || isempty(di)) && return (r.method.file, Int(r.method.line))
    return (Symbol(di[1].file), Int(di[1].line))
end
function union_reading(U::UnionCheck, m::Method, open::Vector{Symbol})
    return get!(U.readings, (m, open)) do
        out = UnionReading(BoundsFault[], UnionNeed[], Any[])
        for cs in check_signatures_of(m; open)
            if cs.sig === nothing
                push!(out.faults, BoundsFault(:notyet, Msg("not yet: a check signature (", join(cs.unhandled, "; "), ")"), m.module, m.file, Int(m.line)))
                continue
            end
            TWO[] = true
            r = try check_bounds(m.module; ms = Method[m], at = cs, builds = false) finally TWO[] = false end
            for v in r.verdicts
                append!(out.faults, v.faults)
                union_needs!(out, U, v)
            end
        end
        unique!(out.faults)
        out
    end
end
# what is thought of a method's variable: a method that the check does not read by itself is read at its callers' types, and needs nothing here
function thought_open(U::UnionCheck, m::Method, var::Symbol)
    open = get(U.open, m, nothing)
    if open === nothing
        passes_alone(U, m) || return true
        push!(U.order, m)
        open = U.open[m] = Symbol[p.first for p in union_vars(U, m)]
    end
    return var in open
end
unmet(U::UnionCheck, r::UnionReading) = UnionNeed[n for n in r.needs if !thought_open(U, n.method, n.var)]
right_at(U::UnionCheck, m::Method, open::Vector{Symbol}) = (r = union_reading(U, m, open); isempty(r.faults) && isempty(unmet(U, r)))
"""
    check_unions(ms) -> Vector{UnionVerdict}

Which of the methods' named variables may stand for a union: a verdict for each method among `ms` that names one a call may bind to a union and that passes
the check as shipped. The checked methods they call are read too.
"""
function check_unions(ms::Vector{Method}; U::UnionCheck = UnionCheck())
    for m in ms
        isempty(union_vars(U, m)) || haskey(U.open, m) || foreach(p -> thought_open(U, m, p.first), union_vars(U, m))
    end
    again = true
    while again
        again = false
        i = 0
        while i < length(U.order)                 # (a reading may add methods)
            m = U.order[i += 1]
            open = U.open[m]
            isempty(open) || right_at(U, m, open) && continue
            isempty(open) && continue
            kept = Symbol[]
            length(open) == 1 || for v in open
                right_at(U, m, Symbol[kept; v]) && push!(kept, v)
            end
            U.open[m] = kept
            again = true
        end
    end
    return UnionVerdict[(r = union_reading(U, m, Symbol[p.first for p in union_vars(U, m)]); UnionVerdict(m, union_vars(U, m), U.open[m], r, unmet(U, r)))
                        for m in ms if haskey(U.open, m)]
end
# the methods of a module that the check with unions is asked of: its entries, and its own functions' other methods
named_methods(M::Module) = Method[m for (m, k) in TW._package_methods(M) if k === :public || k === :foreign || k === :internal]
# the line that needs one type, in one line of text
function one_type_line(v::UnionVerdict)
    if isempty(v.reading.faults)
        n = first(v.unmet)
        return string("calls `", n.method.name, "`, whose `", n.var, "` needs one type (", basename(string(n.file)), ":", n.line, ")")
    end
    f = v.reading.faults[something(findfirst(x -> x.kind !== :notyet, v.reading.faults), 1)]
    return string(f.what, " (", basename(string(f.file)), ":", f.line, ")")
end
function show_unions(io::IO, vs::Vector{UnionVerdict})
    no = filter(v -> !takes_unions(v), vs)
    print(io, "\n  ", length(vs), " methods name a type variable that a call may bind to a union: ", length(vs) - length(no), " take one, ", length(no), " need one type")
    for v in no
        print(io, "\n    ", entry_name(v.method), ", ", join((string("`", p.first, "`") for p in v.vars if !(p.first in v.open)), ", "), "\n      ", first(replace(one_type_line(v), r"\s+" => " "), 400))
    end
end
