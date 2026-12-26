"""
    TraitWorld

Traits as abstract types, on Julia's unified build (branch `unified` of the julia repository):
a trait is an open abstract type with a contract, a membership an entry of the type system.
The references: `writeup/reference/traits.md`, `lowering.md` and `compiler.md` of the design
repository. What the library does is to declare, to check and to report (lowering §1).
"""
module TraitWorld

isdefined(Core, :MembershipEntry) ||
    error("TraitWorld needs Julia's unified build, whose type system has memberships")

# The library's own code is compiled by facts, as trait modules are (the other options off). Its
# image holds the code its run-time sites reach whatever the values (compiler §9; E-326).
Base.Experimental.@compiler_options facts = true

export @trait, @implement, Dynamic, unwrap, like, withfields, ImplementError, TraitUseError,
       @bounded, @unbounded, check_definitions, classify, @trait_module, compiled_for, Callable,
       @enforce_fully_typed, @warn_not_fully_typed, fully_typed, isfullytyped, FullyTypedReport, nomethod_counts,
       NotFullyTypedError, AbstractTypeError, @enforce_concrete_only, @warn_on_abstract,
       OwnershipError, @joint_owners, @owner_only, delete_membership, PirateError, verify_main, VerifyReport, add_entrypoints, make_executable, make_library, BuildError,
       Compiled, erases, check_at_box, operations, @declare, declared_signatures, DeclaredSignature,
       check_declared, DeclaredReport, DeclarationError, check_fully_typed, FullyTypedModuleReport, check_signature,
       check_method, propose_declaration, package_entries, PackageCheckError,
       check_added_behaviour, AddedBehaviour, AddedBehaviourError, method_ambiguities
public Opaque, OpaqueBits, is_declared_type, is_standin, opaque_under, MethodCheck, StandInFault, StandInVar,
       CheckSignature, SurfaceFault, DeclarationProposal, BoundaryUse

# The bounds check (move 2; `src/bounds.jl`) is compiled into the library only where TraitWorld's preference
# `bounds_engine = true` is set (`LocalPreferences.toml`, or `[preferences.TraitWorld]` in an environment of the load
# path). The preference is read at compile time and keys the library's image, so a user who never switches the engine on
# loads none of its code and runs none of its workload (the review of the new engine, D).
const _BOUNDS_COMPILED = let id = Base.PkgId(@__MODULE__)
    id.uuid === nothing ? false :
        (Base.record_compiletime_preference(id.uuid, "bounds_engine");
         get(Base.get_preferences(id.uuid), "bounds_engine", false) === true)
end
_by_bounds() = @static _BOUNDS_COMPILED ? Bounds.use_bounds() : false      # whether the bounds engine checks
export NamedPartError

# Intersections All{X, Y, …} (traits §3.6): Core does not export the name, and the library does,
# so a module that also uses DataAPI's `All` qualifies one of them (open issue 148)
@static if isdefined(Core, :All)
    const All = Core.All
    export All
end

include("contract.jl")
include("runtime.jl")
include("errors.jl")
include("namedparts.jl")
include("ownership.jl")
include("dynamic.jl")
include("compiled.jl")
include("trait.jl")
include("check.jl")
include("implement.jl")
include("derive.jl")
include("like.jl")
include("classify.jl")
include("erasing.jl")
include("atbox.jl")
include("scope.jl")
include("callable.jl")
include("fullytyped.jl")
include("causes.jl")
include("raises.jl")
include("declared.jl")
include("hints.jl")
include("operations.jl")
include("strict.jl")
include("report.jl")
include("delete.jl")
include("checkinstance.jl")
include("ahead.jl")
include("session.jl")
include("build.jl")
include("bundle.jl")
include("quick.jl")
include("buildbase.jl")
include("kept_store.jl")
include("standin.jl")
include("surface.jl")
include("package.jl")
include("recordshadow.jl")
include("composing.jl")
include("assume.jl")
@static if _BOUNDS_COMPILED
    include("bounds.jl")
end

# BaseTraits (traits §10): a module of the library, its names exported with the library's
include("BaseTraits.jl")
using .BaseTraits
export HasLength, HasTLength, lengthtype, IntegerLike, Additive, Arithmetic, Floatable, FloatLike, Elementary, Comparable, Bounded, Iterable, Reiterable, iterstate, Indexable, MutableIndexable,
       Resizable, Keyed, Solvable, LinearOp, apply!, BoundedText, textbound, HasProperty, asvector, IndexableVector, retain!,
       ConvertsTo, check_laws, LawFailure

# TraitBase (traits §10.5): the fully typed surface of Base and the standard libraries, and the option `surface` (traits §13)
include("traitbase.jl")
export TraitBase, SurfaceError, SurfaceUse, surface_uses, surface_forms, surface_calls

# The hooks the runtime and Base call through `invokelatest` or `jl_apply`: precompiled, so that no session
# compiles them at its first package load (W-121, E-286: `_strict_at_load!` took half of TraitWorld's load)
precompile(_strict_at_load!, (Base.PkgId,))
precompile(_report_at_load!, (Base.PkgId,))
precompile(_report_endings!, (Vector{Any},))
precompile(_ambiguities_at_load!, (Base.PkgId,))   # rule 17, at each package load (gate n75)
precompile(_ambiguities_load_hook!, (Base.PkgId,))
precompile(_named_parts_load_hook!, (Base.PkgId,))
precompile(_named_parts_at_load!, ())
precompile(_image_methods_seen!, (Vector{Any},))
precompile(_hidden_recursion, (CC.ClosedCheck, IdSet{Any}, UInt))   # after each question of `fully_typed`
precompile(_meets!, (IdSet{Any}, IdSet{Any}, Vector{_Calls}, IdSet{Any}, IdDict{Any,Int}, Core.MethodInstance, Core.MethodInstance, Bool))
precompile(_named_parts_after, (Method,))          # at a definition, and at a membership
precompile(_named_parts_at_membership!, (Any, Any, Module, Any, UInt))
precompile(_named_parts_at_end, (Module,))
precompile(_constructors_twins, (Any, Vector{_Twin}))      # (at a load of a package with a constructor at a mixed union)
precompile(_constructed_name, (Any,))
precompile(isempty, (Vector{_NamedPart},))
precompile(iterate, (Vector{_NamedPart},))
precompile(isempty, (Vector{_Twin},))
precompile(iterate, (Vector{_Twin},))
precompile(iterate, (Vector{_Twin}, Int))
precompile(push!, (Vector{_Twin}, _Twin))
precompile(getproperty, (_Twin, Symbol))
precompile(_Twin, (Method, Type))
precompile(_replaced_breaker, (Method, UInt))
precompile(_own_type_argument, (Method, Core.SimpleVector))
precompile(_breaks_tie, (Method, UInt))            # a method that breaks a tie is no pirate (traits §12.2)
precompile(_residuals_at_load!, (Base.PkgId,))     # rule 19, at each package load
precompile(_residuals_load_hook!, (Base.PkgId,))
precompile(_member_hook, (Any, Any))
precompile(_definition_hook, (Method, Bool))
precompile(_expand_definition, (Core.SimpleVector, Core.CodeInfo, Module))
precompile(_image_methods_hook, (Vector{Any}, String))
precompile(_module_end_hook, (Module,))
precompile(_deletion_hook, (Method,))
precompile(_fully_typed_hook, (Core.SimpleVector,))
precompile(_owns_argument, (Any, Any))          # the image hook's, at each package load
precompile(_records_from_entry!, (Any,))       # the records of each membership an image activates
precompile(_records_at, (Any, Any, Any, How))
precompile(_record_checks!, (Any, Any, Vector{Any}, Vector{Any}))
precompile(_forget_records!, (Any, Any))
precompile(_record_forwarders!, (Any, Any, Symbol))
# strict mode's path at a load (traits §12.3): what it reaches through run-time sites is compiled into the image too,
# not where it first runs (GT-2: E-558's load under strict mode compiled these)
precompile(_report_load_memberships!, ())
precompile(_report_load_ambiguities!, ())
precompile(_declared_result, (_CheckedResult,))
precompile(_kept_check_result, (Any, UInt64))
precompile(Tuple{typeof(_runtime_site), Function, Type, Vararg{Any}})
precompile(_owner_only_binding, (DataType,))
precompile(_strict_image_refusals, (Vector{Any},))
precompile(_load_pirates, (Vector{Any},))
precompile(Base.getproperty, (TypeVar, Symbol))     # a pattern's bound, read at an image's membership
# a member's check instances (traits §5.10): made through run-time sites by intent, since they handle any call signature
precompile(Tuple{typeof(_runtime_site), typeof(_check_instance), Any, UInt64})
precompile(Tuple{typeof(_runtime_site), typeof(_anchor_mi), Any})
# rule 10 after a definition (traits §6.8): a method of a declared function of Base's at the prompt or in a program
precompile(_rule10_after_definition, (Method,))
precompile(Tuple{typeof(_runtime_site), typeof(_rule10_after_definition), Method})

function __init__()
    # the member hook (compiler §10.4): a member of a pattern is checked at its first use
    ccall(:jl_set_member_hook, Cvoid, (Any,), _member_hook)
    # the definition and module-end hooks (compiler §10.1): the override rule, a missing `@implement`
    ccall(:jl_set_method_definition_hook, Cvoid, (Any,), _definition_hook)
    # the expansion hook (compiler §10.1; lowering §5): a method at a trait that erases by default is defined at
    # the kept forms, with a forwarder that boxes a plain member
    ccall(:jl_set_method_expansion_hook, Cvoid, (Any,), _expand_definition)
    ccall(:jl_set_module_end_hook, Cvoid, (Any,), _module_end_hook)
    ccall(:jl_set_image_methods_hook, Cvoid, (Any,), _image_methods_hook)
    _ENTRY_CURSOR[] = 0                  # the image's records are made again from the runtime's list
    _DECLARED_FNS[] = nothing            # the declared functions are found again in this process (its worlds)
    # fully typed mode's hook (compiler §2.7): code that fails it reports through the library
    ccall(:jl_set_fully_typed_hook, Cvoid, (Any,), _fully_typed_hook)
    # the hints on MethodError where a trait is involved (traits §11.4)
    _hint_once!(_method_error_hint, MethodError)
    # and where a `Callable`'s result fails its check (traits §9)
    _hint_once!(_callable_result_hint, TypeError)
    # and where a declared result fails its check (traits §6.5)
    _hint_once!(_declared_result_hint, TypeError)
    # strict mode (traits §12.3): JULIA_TW_STRICT=1, the report after each package load
    _strict_init!()
    # the pirate's report (traits §12.2): by default, after a definition, a declaration and a load
    _report_init!()
    # the files a session includes, for a quick build (traits §16)
    _quick_init!()
    # the prompt's inputs, for a build of what is defined there (traits §16)
    _inputs_init!()
    ccall(:jl_set_method_deletion_hook, Cvoid, (Any,), _deletion_hook)
    # a member's check instances (traits §5.10; compiler §10.2): the runtime keeps those that end, and calls back
    ccall(:jl_set_check_endings, Cint, (Cint,), 1)
    ccall(:jl_set_check_ended_hook, Cvoid, (Any,), _check_ended)
    _callback_once!(_check_at_load!, true)
    # rule 19's residuals from a checked package's image; rule 17's report of an image's ambiguities
    _callback_once!(_residuals_load_hook!)
    _callback_once!(_ambiguities_load_hook!)
    # the named parts that packages loaded together hide (traits §6.3): from the memberships after the library's own
    # (what the library's own build looked at is not this process's)
    foreach(empty!, (_TWINS, _NAMED_SEEN, _NAMED_PENDING, _NAMED_IMAGE_METHODS))
    _NAMED_CURSOR[] = Int(ccall(:jl_activated_memberships_count, Csize_t, ()))
    _callback_once!(_named_parts_load_hook!)
end

# `__init__` installs: run again, it adds no second callback or hint. Julia runs it where a process loads the library
# and again where an output that process writes starts (compiler §10.1, the library's module).
function _callback_once!(f, first::Bool = false, cbs::Vector{Any} = Base.package_callbacks)
    for i in 1:length(cbs)
        cbs[i] === f && return nothing
    end
    first ? pushfirst!(cbs, f) : push!(cbs, f)
    return nothing
end
function _hint_once!(f, exct::Type)
    list = get(Base.Experimental._hint_handlers, Core.typename(exct), nothing)
    if list !== nothing
        for i in 1:length(list)
            p = list[i]
            p.first === exct && p.second === f && return nothing
        end
    end
    _runtime_site(Base.Experimental.register_error_hint, f, exct)
    return nothing
end

# The library's module (compiler §10.1): Julia runs its `__init__`, which installs the hooks, wherever a process loads
# the library, from its source or its image, also a process that writes an output that is not incremental (a trimmed
# build, a system image), where it defers every other module's `__init__` to the output's start.
ccall(:jl_set_library_module, Cvoid, (Any,), @__MODULE__)

# The bounds check's code compiled into the library's image where the engine is: a workload, run where the library is
# precompiled (GT-39)
@static if _BOUNDS_COMPILED
    include("bounds_workload.jl")
end
include("report_workload.jl")

end # module
