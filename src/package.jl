# The package check (the design of fully typed packages, rules 1, 2, 7, 9, 13, 14, 16; traits §14.3): when a module's entries are checked, and
# which. The check itself is `Bounds.check_bounds` (`bounds.jl`). The modes act on its report: `@enforce_fully_typed @trait_module` refuses at the
# module's end (the package's precompile fails, with every fault in one report); `@warn_not_fully_typed @trait_module` reports.

_is_stdlib(m::Module) = (r = _package_root_of(m); r !== nothing && occursin(string(Sys.STDLIB), string(pathof(r))))
function _package_root_of(m::Module)
    while true
        p = parentmodule(m)
        (p === m || Base.is_root_module(m)) && return m
        m = p
    end
end

# --- the entries ---------------------------------------------------------------------------------------------------------

# A method that serves an operation for a member is called only within the operation's declared signature (rule 10):
# its untyped arguments are read at the declared types at the member's trait instance (`cput!(c, x)` of `@implement
# Col{T} Vector{T} where {T}` at `cput!(::Vector{T}, ::T)`, the trait's `T` the member's). Subtyping meets a set with a
# member pattern without binding the trait's parameters, so the instance comes from the membership (`_member_instance_at`).
function _served_check_signature(m::Method, cs::CheckSignature)
    cs.sig === nothing && return cs
    _serves_operation(m) || return cs
    msig = Base.unwrap_unionall(m.sig)::DataType
    F = msig.parameters[1]
    X = _operation_of(F)
    X === nothing && return cs
    ps = Any[(cs.sig::DataType).parameters...]
    length(ps) >= 2 || return cs
    at = try _member_instance_at(ps[2], X) catch; nothing end
    at === nothing && return cs
    inst = at.inst
    es = Any[]
    CC.operation_entries!(es, F, X, 0)
    for e in es
        S = (e::Core.SimpleVector)[2]
        S isa Type || continue
        Base.has_free_typevars(S) && (S = try Base.rewrap_unionall(S, X) catch; continue end)
        length((Base.unwrap_unionall(S)::DataType).parameters) == length(ps) || continue
        probe = try Tuple{F, inst, Any[Any for _ in 3:length(ps)]...} catch; continue end
        I = try typeintersect(probe, S) catch; continue end
        (I isa DataType && !Base.has_free_typevars(I)) || continue
        out = copy(ps)
        for k in 3:length(ps)
            msig.parameters[k] === Any && (out[k] = I.parameters[k])
        end
        sig = try Tuple{out...} catch; continue end
        return CheckSignature(cs.method, sig, cs.vars, cs.unhandled)
    end
    return cs
end

# --- the package check ----------------------------------------------------------------------------------------------

# the methods that serve an operation for a member, defined in `M` at a type that names no set: entries too (the
# review's P6, a family's implementation at an open parameter)
function _serves_operation(m::Method)
    u = Base.unwrap_unionall(m.sig)
    (u isa DataType && !isempty(u.parameters)) || return false
    _is_operation_fn(u.parameters[1]) || return false
    return !any(p -> ccall(:jl_has_open_set, Cint, (Any,), p) != 0, u.parameters[2:end])
end

"""
The entries of a module (the implementation plan §3.1): the methods of its exported and `public` functions and types,
its methods of other packages' functions, the methods that serve an operation for its members. `own`: only the methods
of `M` itself, not of its submodules (a module's mode does not cover its submodules, compiler §2.7).
"""
function package_entries(M::Module; own::Bool = false, methods = _package_methods(M))
    out = Method[]
    for (m, kind) in methods
        own && m.module !== M && continue
        if kind in (:public, :foreign)
            push!(out, m)
        elseif kind === :machinery && !_is_trait_method(m) && !_is_forwarder(m) && _serves_operation(m) &&
               !startswith(string(m.name), "#")
            push!(out, m)
        elseif kind === :internal && (_serves_operation(m) || _declared_by(m, M))
            # (a function the module declares is an entry, public or not: its declaration is trusted by the packages
            # after only where the check read its methods, rule 9; the review of FT-S3, V3)
            push!(out, m)
        end
    end
    return out
end
# whether `m` is a method of a function the module `M` owns and declares (`@declare`)
function _declared_by(m::Method, M::Module)
    F = _function_type_of(m)
    return F isa DataType && _has_declared(F) && _within_module(CC.declared_typename(F).module, M)
end

# The key under which a check notes that it reached a function, or nothing where a later method cannot change a verdict
# through it: the package's own functions and constructors (by their type's name), not a declared function (rule 10
# judges its new method itself), an operation, nor Base's undeclared functions (rule 14's residual, rule 19's net)
function _reach_key(@nospecialize(F), root::Module)
    F = Base.unwrap_unionall(F)
    F isa DataType || return nothing
    # (a declared callee, a function or a type's constructor, traits §6.8: rule 10 judges its new method itself)
    _has_declared(F) && return nothing
    if F.name === Type.body.name
        X = Base.unwrap_unionall(F.parameters[1])
        X isa DataType || return nothing
        _within_module(X.name.module, root) || return nothing
        return X.name
    end
    _is_operation_fn(F) && return nothing
    _within_module(F.name.module, root) || return nothing
    return F
end

# --- the modes: refused at the module's end, reported, checked again at an edit -------------------------------------

"""
    PackageCheckError

Raised at the end of a module in `@enforce_fully_typed @trait_module` whose package check has a fault (traits §14.3):
the package's precompile fails, with every fault in one report. Raised too where a method defined after the module's
end fails the check; the method does not exist. Its report is a `BoundsReport`.
"""
struct PackageCheckError <: Exception
    report::Any
end
Base.showerror(io::IO, e::PackageCheckError) = (print(io, "PackageCheckError: "); Bounds.show_refusal(io, e.report))

# the modules whose package check ran at their end in this session: a method defined later is checked alone
const _PACKAGE_CHECKED = IdDict{Module,Bool}()

# At a module's end (the module-end hook, compiler §10.1; it runs while a package's image is written): a module in a
# fully typed mode is checked, its surface and all its entries in one check
function _package_check_at_end(M::Module)
    mode = _module_mode(M)
    # (a measurement's knob, X-5: `JULIA_TW_PACKAGE_CHECK=<module names>` checks those modules as in warn mode)
    mode == 0 && string(nameof(M)) in split(get(ENV, "JULIA_TW_PACKAGE_CHECK", ""), ',') && (mode = 1)
    mode == 0 && return nothing
    return Bounds.check_at_end(M, mode)
end

# The check leaves nothing in the world (traits §14.1; T-194): every code instance at a stand-in type left in Julia's own
# caches, by whatever reading made it, is ended and taken out, as `closed_drop!` takes out the closed check's own; the
# count is kept (`_STANDIN_DROPPED`), a gate's to read
const _STANDIN_DROPPED = Ref(0)
# Whether a signature is at a stand-in the check made. The check's stand-ins have a number; a signature that names the
# family alone (`Type{OpaqueBits{N}} where N`) is the library's own code that makes one (`OpaqueBits{k}` as a value), which
# no check read: ended, it takes the check's compiled code with it, its callers, at every module's end. (Deeper than this
# reads: yes, the code is ended. A variable is at one where a bound of it is.)
function _at_standin(@nospecialize(p), depth::Int = 0)
    depth > 8 && return true
    p isa TypeVar && return _at_standin(p.lb, depth + 1) || _at_standin(p.ub, depth + 1)
    p isa Union && return _at_standin(p.a, depth + 1) || _at_standin(p.b, depth + 1)
    p isa UnionAll && return _at_standin(p.var, depth + 1) || _at_standin(p.body, depth + 1)
    Base.isvarargtype(p) && return isdefined(p, :T) && _at_standin(Base.unwrapva(p), depth + 1)
    p isa DataType || return false
    (p.name === _OPAQUE_NAME || p.name === _BITS_NAME) && return !(p.parameters[1] isa TypeVar)
    CC.has_standin(p.name.wrapper) && return true
    for x in p.parameters
        _at_standin(x, depth + 1) && return true
    end
    return false
end
function _drop_standin_code!()
    world = Base.get_world_counter()
    n = 0
    Base.visit(Core.methodtable) do m
        m isa Method || return
        for mi in Base.specializations(m)
            mi isa Core.MethodInstance || continue
            isdefined(mi, :cache) || continue
            CC.has_standin(mi.specTypes) && _at_standin(mi.specTypes) || continue
            ci = mi.cache
            drop = Any[]
            while ci isa Core.CodeInstance
                # (the bounds check's own, under its owner, is what its kept verdicts read their frames from, in the process)
                ci.owner isa CC.ClosedCheck || ci.owner isa Base.RefValue{UInt} || push!(drop, ci)
                ci = isdefined(ci, :next) ? ci.next : nothing
            end
            for c in drop
                CC.closed_end_code!(c, world); CC.closed_unlink_code!(c); n += 1
            end
        end
    end
    _STANDIN_DROPPED[] += n
    return n
end

# The check's own code, compiled while a package is precompiled, is the library's, not the package's: it is not recorded
# for the package's image (traits §14.1, the check leaves nothing in the world), as Julia records none of the code it
# compiles for a load's validation (`Base.include_package_for_output`). Julia's own code at the package's types that is
# inferred there (`push!(::Vector{Axis}, ::Axis)`) is ended with it: left in Julia's caches, the package's workload would
# find it there, and the image, which holds what is inferred while it is recorded, would hold none.
const _OUTSIDE_DEPTH = Ref(0)
const _INFERRED_OUTSIDE = Any[]
function _outside_the_image(f)
    ccall(:jl_generating_output, Cint, ()) == 0 && return f()
    # (nested: only the outermost turns the record off and on again)
    _OUTSIDE_DEPTH[] += 1
    _OUTSIDE_DEPTH[] == 1 && ccall(:jl_set_newly_inferred, Cvoid, (Any,), _INFERRED_OUTSIDE)
    try
        return f()
    finally
        _OUTSIDE_DEPTH[] -= 1
        if _OUTSIDE_DEPTH[] == 0
            ccall(:jl_set_newly_inferred, Cvoid, (Any,), nothing)
            _runtime_site(_end_inferred_outside!)
            ccall(:jl_set_newly_inferred, Cvoid, (Any,), Base.newly_inferred)
        end
    end
end
function _end_inferred_outside!()
    world = Base.get_world_counter()
    for ci in _INFERRED_OUTSIDE
        ci isa Core.CodeInstance && ci.owner === nothing || continue
        _names_unwritten(CC.get_ci_mi(ci).specTypes) && (CC.closed_end_code!(ci, world); CC.closed_unlink_code!(ci))
    end
    empty!(_INFERRED_OUTSIDE)
    return nothing
end
# whether a type names a module of the package whose image is being written (one that no image holds)
function _names_unwritten(@nospecialize(p), depth::Int = 0)
    depth > 8 && return false
    p isa TypeVar && return _names_unwritten(p.lb, depth + 1) || _names_unwritten(p.ub, depth + 1)
    p isa Union && return _names_unwritten(p.a, depth + 1) || _names_unwritten(p.b, depth + 1)
    p isa UnionAll && return _names_unwritten(p.var, depth + 1) || _names_unwritten(p.body, depth + 1)
    Base.isvarargtype(p) && return isdefined(p, :T) && _names_unwritten(Base.unwrapva(p), depth + 1)
    p isa DataType || return false
    ccall(:jl_object_in_image, Cuchar, (Any,), p.name.module) == 0 && return true
    for x in p.parameters
        _names_unwritten(x, depth + 1) && return true
    end
    return false
end

# the functions each entry's check reached, by the module checked at its end (`_reach_key`): a method added to one later
# checks the entries that reached it again (traits §14.3); and each such key's checked modules
const _ENTRY_REACH = IdDict{Module,IdDict{Any,Vector{Method}}}()
const _REACHED_KEYS = IdDict{Any,Vector{Module}}()
# the property keys among them (`_property_key`), by the type's TypeName: a later method of `getproperty` or `setproperty!`
# finds its keys without a walk over the reach
const _PROPERTY_KEYS = IdDict{Core.TypeName,Vector{Any}}()
function _record_entry_reach!(M::Module, R::IdDict{Any,Vector{Method}})
    lock(_RULE10_LOCK)
    try
        _ENTRY_REACH[M] = R
        for key in keys(R)
            v = get!(() -> Module[], _REACHED_KEYS, key)
            any(x -> x === M, v) || push!(v, M)
            if key isa Tuple{Any, Any, Any} && getfield(key, 2) isa Core.TypeName
                pv = get!(() -> Any[], _PROPERTY_KEYS, getfield(key, 2)::Core.TypeName)
                seen = false
                for x in pv
                    seen |= x === key
                end
                seen || push!(pv, key)
            end
        end
    finally
        unlock(_RULE10_LOCK)
    end
    return nothing
end
# The key field access at a type `X` of another package that is not fully typed is noted under in the reach, from the
# call's types `Tuple{typeof(getproperty), X, Symbol}` (`setproperty!`): `(the function's type, X's TypeName, X)`;
# nothing at the module's own types, a fully typed package's, or a type that is not concrete
function _property_key(@nospecialize(tt), root::Module)
    u = Base.unwrap_unionall(tt)
    (u isa DataType && length(u.parameters) >= 2) || return nothing
    F = u.parameters[1]
    (F === typeof(getproperty) || F === typeof(setproperty!)) || return nothing
    X = u.parameters[2]
    (X isa DataType && isconcretetype(X)) || return nothing
    mod = X.name.module
    (_within_module(mod, root) || _julias_own(mod) || _checked_package(mod)) && return nothing
    return (F, X.name, X)
end
# the keys a later method is looked up by in the reach: its function's, and at `getproperty` or `setproperty!` the
# property key of the type it is defined at
function _edit_keys(m::Method)
    F = _function_type_of(m)
    F === nothing && return Any[]
    keys_ = Any[]
    key = _reach_lookup_key(F)
    key === nothing || push!(keys_, key)
    if F === typeof(getproperty) || F === typeof(setproperty!)
        u = Base.unwrap_unionall(_positional_sig(m))
        if u isa DataType && length(u.parameters) >= 2
            X = Base.unwrap_unionall(_upper(u.parameters[2]))
            if X isa DataType
                # (a typed index and builtins: the library's hooks stay in the deep class, gate n36)
                pv = get(_PROPERTY_KEYS, X.name, nothing)
                if pv !== nothing
                    for k in pv
                        k isa Tuple{Any, Any, Any} && getfield(k, 1) === F && push!(keys_, k)
                    end
                end
            end
        end
    end
    return keys_
end
# whether a definition after a module's end changes a checked module's entries: its own module checked, or a function
# (a constructor, by its type) whose owner's checked entries reached it
function _edit_needed(m::Method)
    (_module_mode(m.module) != 0 && get(_PACKAGE_CHECKED, m.module, false)) && return true
    for k in _edit_keys(m)
        haskey(_REACHED_KEYS, k) && return true
    end
    return false
end

# A method defined after a checked module's end (an edit), keyed on the function's owner (the review of FT-S1, S7): the
# entries whose check reached its function (a later method of an owner-only function changes what dispatch selects in
# them, traits §14.1), and the method itself where it is an entry of its own checked module. The owner's own edit is
# refused in enforce mode (the method goes); another module's method (a pirate, traits §12.2) is never deleted: it is
# refused where its module is in `@enforce_fully_typed`, else reported to its module, naming both methods, and the
# owner is not named at fault
function _package_check_edit(m::Method)
    eks = _edit_keys(m)
    owners = Module[]
    (_module_mode(m.module) != 0 && get(_PACKAGE_CHECKED, m.module, false)) && push!(owners, m.module)
    for key in eks
        for M in get(_REACHED_KEYS, key, Module[])
            any(x -> x === M, owners) || push!(owners, M)
        end
    end
    world = Base.get_world_counter()
    for M in owners
        mode = _module_mode(M)
        mode == 0 && continue
        entries = Bounds.bounds_entries(M; own = true)
        again = Method[]
        m.module === M && m in entries && push!(again, m)
        R = get(_ENTRY_REACH, M, nothing)
        if R !== nothing
            for key in eks, e in get(R, key, Method[])
                (e === m || any(x -> x === e, again)) && continue
                any(x -> x === e, entries) && _method_in_table(e, world) && push!(again, e)
            end
        end
        isempty(again) && continue
        Bounds.check_edit(M, m, again, mode)
    end
    return nothing
end
