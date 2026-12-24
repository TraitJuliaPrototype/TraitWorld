# The reports behind the warnings of fully typed mode, compiled into the library's image: a report is made in a program's first
# run, so the code that makes it is the library's, compiled once where the library is precompiled (as the bounds check's,
# bounds_workload.jl). A workload asks for the reports of some functions of Base at types that leave calls to run time, and
# prints them. It leaves nothing in the image but compiled code: the checks kept are dropped, and the table it fills restored.
function _report_workload()
    saved = copy(_WRITTEN_SRC)
    try
        for (f, A) in ((sum, Tuple{Vector{Any}}), (sum, Tuple{Vector{String}}), (map, Tuple{Function,Vector{Int}}), (print, Tuple{IOBuffer,Vector{Any}}),
                       (sprint, Tuple{typeof(showerror),ArgumentError}), (sprint, Tuple{typeof(showerror),Any}))
            err = _ft_error(Base.method_instance(f, A)::Core.MethodInstance)
            err === nothing || sprint(showerror, err)
        end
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
precompile(repr, (Core.PhiNode,))
precompile(print, (IOBuffer, String, LazyString))
precompile(setindex!, (Dict{Any,Int}, Int, Tuple{Core.MethodInstance,Int}))
precompile(haskey, (Dict{Any,Int}, Tuple{Core.MethodInstance,Int}))
