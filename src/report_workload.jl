# The reports behind the warnings of fully typed mode, compiled into the library's image: a report is made in a program's first
# run, so the code that makes it is the library's, compiled once where the library is precompiled (as the bounds check's,
# bounds_workload.jl). A workload asks for the report of `sum(::Vector{Any})`, a function of Base's that leaves calls to run
# time in a session and in a build, and prints it (more reports made the image larger and a first report no faster). It
# leaves nothing in the image but compiled code: the checks kept are dropped, and the table it fills restored.
module _CheckedProgram
struct Entry
    name::String
    x::Base.FloatLike
    f::Core.Callable
end
apply(f::Core.Callable{Tuple{Float64},Float64}, x::Float64) = f(x)
label(x::Base.FloatLike) = string(x + x, " ", isnan(x))
known(xs, i) = xs[i]
function main(args::Vector{String})
    es = Entry[]
    for a in args
        v = parse(Float64, a)
        push!(es, Entry(a, v > 1 ? v : Float32(v), v > 2 ? sin : cos))
    end
    d = Dict{String,Vector{Float64}}()
    for e in es
        println(e.name, ": ", label(e.x), " ", (e.name, 1))
        push!(get!(() -> Float64[], d, e.name), apply(e.f, 1.0))
    end
    for (k, v) in sort!(collect(d); by = first)
        println(k, " ", v, " ", known(Any[v, 1], length(v)))
    end
    return try known([1, 2], length(args)) catch e; e isa BoundsError ? 0 : rethrow() end
end
end
function _report_workload()
    saved = copy(_WRITTEN_SRC)
    try
        # a program's check, whose first question is a session's most awaited (`fully_typed(main, (Vector{String},))`), and what
        # is written of it for the next session (`kept_store.jl`)
        r = fully_typed(_CheckedProgram.main, (Vector{String},))
        sprint(show, MIME("text/plain"), r)
        foreach(_texts, r.session_sites)
        codes = Core.CodeInstance[ci for ci in _reached_codes(only(c for c in values(_CHECKS_KEPT)), Base.method_instance(_CheckedProgram.main, (Vector{String},)), Base.get_world_counter())]
        _left_roots(codes)
        texts = IdDict{Any,String}()
        foreach(ci -> _typetext(CC.get_ci_mi(ci).specTypes, texts), codes)
        _drop_kept_checks!()
        sprint(showerror, _ft_error(Base.method_instance(sum, Tuple{Vector{Any}})::Core.MethodInstance)::NotFullyTypedError)
    catch err
        # (the image is written without the workload's code: reported, never raised)
        @warn "TraitWorld: the reports' workload failed" exception = (err, catch_backtrace())
    finally
        _drop_kept_checks!()
        empty!(_WRITTEN_SRC); merge!(_WRITTEN_SRC, saved)
    end
    return nothing
end
ccall(:jl_generating_output, Cint, ()) == 1 && Base.JLOptions().incremental == 1 && get(ENV, "JULIA_TW_NO_WORKLOAD", "") != "1" &&
    _runtime_site(_report_workload)
# what the workload does not reach (the build's Base is read in a session, not while an image is written), and Julia's own
# functions that no code of the library names: an image keeps those where they are asked for by name
precompile(_warn_report, (NotFullyTypedError,))
precompile(_overlay_eval, (Module, Any))
precompile(_rebinding, (Module, Any))
precompile(_setting, (Module, Any))
precompile(CC.TrimVerifier.verify_print_stmt, (IOBuffer, Core.CodeInfo, Vector{CC.VarState}, Int))
precompile(setindex!, (Dict{Any,Any}, CC.ClosedCheck, Core.MethodTable))
precompile(get, (Dict{Any,Any}, Core.MethodTable, Nothing))
precompile(any, (Function, Vector{Any}))
precompile(findfirst, (Function, Vector{Pair{Any,Tuple{Any,Vector{Int}}}}))
precompile(join, (Vector{Any}, String))
precompile(repr, (Core.PhiNode,))
precompile(print, (IOBuffer, String, LazyString))
precompile(setindex!, (Dict{Any,Int}, Int, Tuple{Core.MethodInstance,Int}))
precompile(haskey, (Dict{Any,Int}, Tuple{Core.MethodInstance,Int}))
# what a session's first check asks of the library's code by name (what it asks of Julia's own is in Julia's precompile list)
precompile(setindex!, (Base.RefValue{Any}, Tuple{String,Vector{Base.PkgId},Int,Bool}))
precompile(delete!, (Dict{Any,Any}, Core.MethodTable))
