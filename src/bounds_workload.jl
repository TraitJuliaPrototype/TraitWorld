# The bounds check's code, compiled into the library's image (GT-39): a package's check runs at its module's end while
# the package is precompiled (traits §14.3), so the check's own code is the library's, compiled once where the library is
# precompiled, not in each package's precompile. A workload runs `check_bounds` on a small module of the library's own
# whose entries reach the engine's paths: the four transfer functions (the lookup under the bound, the table of builtins
# and a test's branch at a stand-in, no evaluation at a stand-in, the refinement kept at a stand-in), the stop at every
# other owner's function (an obligation at concrete types, a declared function's row and an operation's contract at an open value), the verdict cache, and the "not yet" faults.
#
# The workload leaves nothing in the image but compiled code: the check's code instances are taken out of their
# instances' caches (`Bounds.drop_code!`), and every table of the library it filled is restored to what it held before.

"A module of the library checked by the workload that precompiles the bounds check (its entries are exported)."
module BoundsWorkload
using ..TraitWorld
using Base: Arithmetic, HasTLength
@trait_module
export wl_first, wl_count, wl_test, wl_lookup, wl_fold, wl_obligation, wl_declared, wl_length, wl_add, wl_bad,
       wl_notyet, wl_known, wl_known_raise, wl_known_split, wl_sort, wl_items, wl_assumed

# a container at an open element type (the harness's trivial and typical entries)
function wl_first(v::Vector{T}, i::Int)::T where {T}
    x = v[i]
    v[i] = x
    return x
end
function wl_count(v::Vector{T}, x::T)::Int where {T}
    n = 0
    for y in v
        isequal(y, x) && (n += 1)
    end
    push!(v, x)
    return n + length(v)
end
# a type test at a stand-in: its branch keeps the refinement, and the module's own function is called at it
wl_int(x::Int) = x + 1
wl_test(x::T) where {T} = x isa Int ? wl_int(x) : 0
# the module's own function at an open value: the lookup under the bound, one arm per method
wl_kind(x::Integer) = 1
wl_kind(x::AbstractFloat) = 2
wl_kind(x::Real) = 3
wl_lookup(x::T) where {T <: Real} = wl_kind(x)
# no evaluation at a stand-in; a constant call folds
wl_pure(n::Int) = n * 2
wl_fold(x::T) where {T} = (x === nothing ? wl_pure(1) : wl_pure(2)) + sizeof(Int)
# another owner's function at concrete types (an obligation), and at an open value (declared, rule 14)
wl_obligation(n::Int) = string(n, "x")
wl_declared(x::T) where {T} = hash(x)
# another owner's function at constants its caller knows: an index, a field's name, a union's splits beside one, a raise
mutable struct WLRec; n::Int; s::String; end
function wl_known(x::Int)
    a, b = (x, string(x))
    r = WLRec(a, b)
    r.n = 2
    push!(String[], r.s)
    return r.n
end
wl_known_raise(r::WLRec) = (r.n = "one")
wl_known_split(r::WLRec, y::Union{Int,String}) = (r.n = y)
# an operation's call at a value known by its trait: typed by the contract
wl_length(x::T) where {T <: HasTLength{Int}} = length(x) + 1
wl_add(x::T, y::T) where {T <: Arithmetic} = x + y
# a call no method takes for some type under the bound: refused
wl_bad(x::T) where {T} = wl_int(x)
# a function value of the module's own code given to a declared function: not yet
wl_notyet(v::Vector{T}) where {T} = map(wl_test, v)
# a declared function with keywords at an open value
wl_sort(v::Vector{T}) where {T} = sort!(v; alg = Base.Sort.InsertionSort)
# what Base makes of a container's items (`by_items`, `by_parts`, `by_shape`), and a call whose result the package assumes
function wl_items(v::Vector{T}, x::T)::Int where {T <: Comparable}
    y = max(maximum(v), x)
    w = [isequal(z, y) for z in v if z !== x]
    return count(z -> isequal(z, x), v) + (isempty(enumerate(v)) || v == reverse(v) ? 1 : length(w)) + length(string(x))
end
function wl_assumed(v::Vector{T})::T where {T}
    return @assume rand(v)::T
end
end

# Every table of the library (a constant `Dict`, `IdDict`, `Set`, `IdSet`, `Vector` or `Ref` of its modules): what it
# holds, to be restored after the workload
function _workload_tables(mods)
    saved = Any[]
    for M in mods, n in names(M; all = true)
        (isdefinedglobal(M, n) && isconst(M, n)) || continue
        v = getglobal(M, n)
        if v isa Base.RefValue
            push!(saved, (v, isassigned(v) ? Some(v[]) : nothing))
        elseif v isa AbstractDict || v isa AbstractSet || v isa IdSet || v isa Vector
            push!(saved, (v, copy(v)))
        end
    end
    return saved
end
function _restore_tables!(saved)
    for (v, c) in saved
        if v isa Base.RefValue
            c === nothing || (v[] = something(c))
        elseif v isa AbstractDict
            empty!(v); merge!(v, c)
        elseif v isa AbstractSet || v isa IdSet
            empty!(v); union!(v, c)
        elseif v isa Vector
            resize!(v, length(c)); copyto!(v, c)
        end
    end
    return nothing
end
function _library_modules(M::Module, out = Module[])
    push!(out, M)
    for n in names(M; all = true)
        isdefinedglobal(M, n) || continue
        v = getglobal(M, n)
        (v isa Module && v !== M && parentmodule(v) === M && v !== BoundsWorkload) && _library_modules(v, out)
    end
    return out
end

# The workload module's entries: the methods of its exported functions. (`package_entries` finds none in a module of the
# library, whose functions are the library's machinery; it is run for its own code, and the entries are given.)
_workload_entries() = Method[m for n in names(BoundsWorkload) if n !== :BoundsWorkload
                            for m in methods(getglobal(BoundsWorkload, n)) if m.module === BoundsWorkload]

function _bounds_workload()
    saved = _workload_tables(_library_modules(@__MODULE__))
    try
        W = BoundsWorkload
        package_entries(W)
        ms = _workload_entries()
        r = check_bounds(W; ms, root = W)
        check_bounds(W; ms, root = W)               # the verdict cache
        # the kept verdict, written and read: over the entries that pass
        K = Bounds.Kept()
        check_bounds(W; ms = Method[v.method for v in r.verdicts if v.verdict === :pass], root = W, keep = K)
        Bounds.ended_entries(K)
        # what a module's end asks of its report
        Bounds.surface_faults(W, r); Bounds.given_text(r)
        sprint(showerror, PackageCheckError(r))      # the report, as a warning prints it
    catch err
        # (the image is written without the workload's code: reported, never raised)
        @warn "TraitWorld: the bounds check's workload failed" exception = (err, catch_backtrace())
    finally
        Bounds.drop_code!()
        _restore_tables!(saved)
    end
    return nothing
end

# the module's end: the check at a package's end, and its report in warn mode, compiled without running
precompile(Bounds.check_at_end, (Module, Int))
precompile(Bounds.keep_verdict!, (Module, Bounds.BoundsReport, Bounds.Kept))
precompile(Bounds.decide!, (Module,))
precompile(Bounds.check_edit, (Module, Method, Vector{Method}, Int))
precompile(_package_check_at_end, (Module,))
# (only where the library's own image is written: not in a build's process, which writes an output that is not incremental;
# through a run-time site, as the module-end hook reaches the check: code that handles values of any type by its purpose,
# compiler §3.2, gate n36)
ccall(:jl_generating_output, Cint, ()) == 1 && Base.JLOptions().incremental == 1 && get(ENV, "JULIA_TW_NO_WORKLOAD", "") != "1" &&
    _runtime_site(_bounds_workload)
