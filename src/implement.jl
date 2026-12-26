# @implement (traits §5; lowering §3).

"""
    @implement X S                          # S serves X by its own methods and the defaults
    @implement X S begin … end              # with the operations' methods written here
    @implement X S by f                     # forwarding: the field f serves X
    @implement (X, Y) S …                   # several traits at once
    @implement X{p…} S                      # stating parameters
    @implement X{T} S{T} where {T}          # a family: every instance of S
    @implement X A                          # A a closed abstract type or a trait

Declare `S` a member of the trait `X` (traits §5): define the block's methods, check the
contract (§5.10), and declare the membership. A refusal raises `ImplementError` and declares
nothing. The declaring code continues in the new world.
"""
macro implement(args...)
    return _implement_expr(__module__, args, __source__)
end

function _implement_expr(mod::Module, args, source = nothing)
    length(args) >= 2 || error("@implement X S [begin … end | by f]")
    traitsex, memberex = args[1], args[2]
    rest = args[3:end]
    by = nothing
    block = nothing
    wherevars = Any[]
    if Meta.isexpr(memberex, :where)
        append!(wherevars, memberex.args[2:end])
        memberex = memberex.args[1]
    end
    if length(rest) == 1 && Meta.isexpr(rest[1], :block)
        block = rest[1]
    elseif length(rest) == 2 && rest[1] === :by
        f = rest[2]
        if Meta.isexpr(f, :where)
            append!(wherevars, f.args[2:end])
            f = f.args[1]
        end
        f isa Symbol || error("@implement … by f: f is a field's name, got $f")
        by = f
    elseif !isempty(rest)
        error("@implement X S, then nothing, a begin … end block, or by f; got " * _runtime_site(string, rest)::String)
    end
    traits = Meta.isexpr(traitsex, :tuple) ? Any[traitsex.args...] : Any[traitsex]
    names = Symbol[]
    tvdefs = Any[]
    for v in wherevars
        if v isa Symbol
            push!(names, v); push!(tvdefs, :($v = Core.TypeVar($(QuoteNode(v)))))
        elseif Meta.isexpr(v, :<:) && v.args[1] isa Symbol
            push!(names, v.args[1]); push!(tvdefs, :($(v.args[1]) = Core.TypeVar($(QuoteNode(v.args[1])), $(v.args[2]))))
        else
            error("@implement: a where variable is T or T <: B; got $v")
        end
    end
    call = :($(GlobalRef(@__MODULE__, :_implement_caught!))($mod, Any[$(traits...)], $memberex,
             Any[$(names...)], $(QuoteNode(by)), $(QuoteNode(block))))
    # a check's error is raised here, in the caller's code: its first frame is the `@implement` line,
    # not the library's (traits §11.3)
    err = gensym(:err)
    raise = Expr(:block)
    source isa LineNumberNode && push!(raise.args, source)
    push!(raise.args, :($err === nothing || throw($err)))
    out = Expr(:block, :(local $err = $(Expr(:let, Expr(:block, tvdefs...), call))), raise,
               _membership_marks(mod, traits, memberex, wherevars, names, tvdefs, source)..., Expr(:latestworld), nothing)
    return esc(out)
end

"""
The declaration's marks (traits §5.13): one method per trait of the declarer's function `#implement#`, at
`(::Type{X}, ::Type{S})` as the declaration writes them. A definition that a tool deletes (Revise, for a
declaration removed from its file) or `Base.delete_method` takes its membership back with it, through the
library's deletion hook: a membership's declaration in the source is a method's.
"""
function _membership_marks(mod::Module, traits::Vector{Any}, @nospecialize(memberex), wherevars::Vector{Any},
                           names::Vector{Symbol}, tvdefs::Vector{Any}, source)
    out = Any[]
    for X in traits
        sig = :($MARK_NAME(::Type{$X}, ::Type{$memberex}))
        isempty(wherevars) || (sig = Expr(:where, sig, wherevars...))
        body = Expr(:block)
        source isa LineNumberNode && push!(body.args, source)
        push!(body.args, nothing)
        # while an image is built, a redeclaration keeps the mark it has: the build refuses an overwritten method.
        # In a session the mark is defined each time, so a tool that reads a file's definitions again (Revise) sees it
        argsig = foldr((v, acc) -> :(Core.UnionAll($v, $acc)), names; init = :(Tuple{Type{$X}, Type{$memberex}}))
        has = Expr(:let, Expr(:block, tvdefs...), :($(GlobalRef(@__MODULE__, :_mark_kept))($mod, $argsig)))
        push!(out, Expr(:if, :(!$has), Expr(:function, sig, body)))
    end
    return out
end
const MARK_NAME = Symbol("#implement#")
_mark_kept(mod::Module, @nospecialize(argsig)) = ccall(:jl_generating_output, Cint, ()) != 0 && _mark_exists(mod, argsig)
function _mark_exists(mod::Module, @nospecialize(argsig))
    isdefined(mod, MARK_NAME) || return false
    f = getglobal(mod, MARK_NAME)
    b = Base.unwrap_unionall(argsig)::DataType
    full = Base.rewrap_unionall(Tuple{typeof(f), b.parameters...}, argsig)
    for m in methods(f)
        m.sig == full && return true
    end
    return false
end
_is_membership_mark(m::Method) = m.name === MARK_NAME

"""
A deleted mark takes back its membership (traits §5.13): the trait and the member from the mark's signature,
a variable that is the whole member one membership per type of its `Union`, as the declaration made them (lowering §3).
"""
function _delete_marked_membership(m::Method)
    _is_membership_mark(m) || return nothing
    b = Base.unwrap_unionall(m.sig)::DataType
    length(b.parameters) == 3 || return nothing
    X = (b.parameters[2]::DataType).parameters[1]
    body = (b.parameters[3]::DataType).parameters[1]
    tvs = Any[]
    s = m.sig
    while s isa UnionAll
        push!(tvs, s.var); s = s.body
    end
    # the deletion hook's code: its types are the mark's, known only when it runs
    _runtime_site(_delete_marked!, m.module, X, body, tvs)
    return nothing
end
function _delete_marked!(mod::Module, @nospecialize(X), @nospecialize(body), tvs::Vector{Any})
    if body isa TypeVar && body.ub isa Union
        rest = Any[tvs[j] for j in 1:length(tvs) if tvs[j] !== body]
        for t in Base.uniontypes(body.ub)
            _delete_marked!(mod, _subst_tv(X, body, t), t, rest)
        end
        return nothing
    end
    member = foldr((tv, acc) -> UnionAll(tv, acc), tvs; init = body)
    try
        delete_membership(X, member; by = mod)
    catch e
        # a membership that was refused, or taken back already, has nothing to take back
        e isa ImplementError || rethrow()
    end
    return nothing
end

# the library's errors of a check (traits §11.3): raised at the user's line
const _CheckError = Union{ImplementError,TraitUseError,OwnershipError,DeclarationError}

"`_implement_vars!`, with a check's error returned for the macro's code to raise at the caller's line."
function _implement_caught!(mod::Module, traits::Vector{Any}, @nospecialize(body), tvs::Vector{Any},
                            by::Union{Nothing,Symbol}, block)
    try
        # an interrupt is held until the declaration is made and checked, as the runtime holds it for a first use's check
        # (compiler §10.4): a `catch` of the check's would take it for "nothing known", and the member would stand unchecked
        Base.sigatomic_begin()
        _implement_vars!(mod, traits, body, tvs, by, block)
        Base.sigatomic_end()
        return nothing
    catch e
        (e isa _CheckError || e isa PirateError) || rethrow()
        return e
    end
end


# The member's pattern from its body and its `where` variables. A variable alone is no pattern: where it is the whole
# member and bounded by a `Union`, it declares one membership per type of the union (lowering §3):
# `@implement BoundedText I where {I <: Base.BitInteger}`. Inside a pattern the variable keeps its bound:
# `Vector{T} where {T <: Union{AbstractFloat, Int}}` names `Vector{Float64}`, which `Vector{AbstractFloat}` does not.
function _implement_vars!(mod::Module, traits::Vector{Any}, @nospecialize(body), tvs::Vector{Any},
                          by::Union{Nothing,Symbol}, block)
    if body isa TypeVar && body.ub isa Union
        rest = Any[]                    # (a loop: Base's filtered collect over `Vector{Any}`, W-167)
        for tv in tvs
            tv === body || push!(rest, tv)
        end
        parts = Base.uniontypes(body.ub)
        for t in parts, X in traits     # `P{T} T` at an abstract type names a set per subtype, which no membership says
            isconcretetype(t) || _subst_tv(X, body, t) === X ||
                throw(ArgumentError(_runtime_site(string, "@implement ", X, " ", body, ": the trait is at the member's own type, which is one membership per type, and ",
                                                  t, " in the bound of ", body, " is no concrete type")::String))
        end
        for t in parts
            _implement_vars!(mod, Any[_subst_tv(X, body, t) for X in traits], t, rest, by, block)
        end
        return nothing
    end
    body isa TypeVar && throw(ArgumentError("@implement: the member is a type or a family of types; got " * _runtime_site(string, body)::String))
    member = foldr((tv, acc) -> UnionAll(tv, acc), tvs; init = body)
    return _implement!(mod, traits, member, by, block)
end

function _implement!(mod::Module, traits::Vector{Any}, @nospecialize(member), by::Union{Nothing,Symbol}, block)
    if _in_by_identity(Core.Callable, traits)
        (length(traits) == 1 && by === nothing && block === nothing) ||
            throw(ArgumentError("@implement Callable T: alone, with no block and no forwarding field"))
        return _implement_callable!(mod, member)
    end
    if length(traits) == 1 && _is_declared_set(traits[1])
        (by === nothing && block === nothing) ||
            throw(ArgumentError("@implement $(traits[1]) T: alone, with no block and no forwarding field: its contract is the declared signatures that name it"))
        # (its check infers Base's functions at the member: code outside the library's class, behind a run-time site)
        _runtime_site(_implement_declared_set!, mod, traits[1], member)
        return nothing
    end
    how = How(by)
    pirates = Base.IdSet{Any}()                         # the traits this membership is a pirate's at
    for X in traits
        istrait(X) || throw(ArgumentError("@implement: $X is not a trait"))
        _check_membership_owner(mod, X, member) && push!(pirates, X)
    end
    for X in traits                                     # a redeclaration fixes them anew (traits §5.10, §5.11)
        _forget_records!(X, member)
    end
    was_written = _forget_written!(member)              # (its block may define what an earlier membership wrote)
    defined = block === nothing ? Method[] : _define_block!(mod, traits, member, block)
    added = Method[]
    try
        # what Base's sets state and neither the member nor Base's own methods give it, written at the member (derive.jl)
        if how.by === nothing
            for X in traits
                Base.invokelatest(_derive!, added, mod, X, member)
            end
        end
        for X in traits
            append!(added, Base.invokelatest(_implement_one!, mod, X, member, how, X in pirates))
        end
        # the forwarding's methods fix their calls once every trait's are defined: two traits forwarded
        # by one field may share an operation's method
        if how.by !== nothing
            for X in traits
                _record_forwarders!(X, member, how.by)
            end
        end
    catch
        # a refused membership takes its block's methods away; while an image is built a method cannot
        # be deleted, and the error fails the build
        if ccall(:jl_generating_output, Cint, ()) == 0
            for m in defined; Base.delete_method(m); end
            for m in added; Base.delete_method(m); end
        end
        _record_written!(was_written)
        rethrow()
    end
    _record_written!(was_written)                       # a later method at a written operation is refused (traits §5.11)
    _record_written!(added)
    return nothing
end

# A pattern member: a family (S{P} where P), a closed abstract type, a trait.
_is_pattern(@nospecialize(T)) = !(T isa DataType) || isabstracttype(T) || Base.has_free_typevars(T)

function _implement_one!(mod::Module, @nospecialize(X), @nospecialize(member), how::How, pirate::Bool = false)
    added = Method[]
    if _is_pattern(member)
        inst = _pattern_instance(X, member)
    else
        inst, receiver, problems = check_member(bare(X), member; stated = X, how)
        isempty(problems) || throw(ImplementError(X, member, problems))
    end
    receiver = how.by === nothing ? :self : :field
    if how.by !== nothing
        append!(added, _define_fwd!(mod, member, bare(X), how.by))
        lm = _define_like!(mod, member, how.by)       # `like`'s rebuilding of this member (lowering §8)
        lm === nothing || push!(added, lm)
    end
    # every membership is an entry, `struct S <: X` too (traits §5.2): the image keeps it, its records come
    # back from it, the member hook runs for an abstract member's subtypes, the ambiguity report sees it
    refusal = try
        # a pirate's membership under strict mode is refused where it would change code compiled by facts
        pirate && STRICT[] ? _declare_pirate!(member, inst, mod, how.by, receiver, X) :
                             _declare!(member, inst, mod, how.by, receiver)
        nothing
    catch err
        err isa ErrorException || rethrow()
        err.msg
    end
    _report_now!()                      # a pirate's membership that ended deep code (traits §12.2)
    # a member's check the membership changed (traits §5.10): the membership is taken back, then refused
    refusal === nothing && _judge_check_endings!((member, inst, mod, X))
    if refusal !== nothing              # raised outside the catch: the message prints once
        # a declared subtype stays a subtype of X: the module-end hook names the refusal, not a missing @implement
        member isa DataType && _declared_subtype(member, inst) &&
            (_REFUSED[(member.name, Base.unwrap_unionall(bare(X)).name)] = refusal)
        throw(ImplementError(X, member, refusal))
    end
    _is_pattern(member) && _pending!(member, inst, how)
    _is_pattern(member) || _record_checks!(X, member, _records_at(X, member, X, how)...)
    push!(_IMPLEMENTED, (Base.unwrap_unionall(member).name, Base.unwrap_unionall(bare(X)).name))
    _is_pattern(member) || Base.invokelatest(_compile_ahead!, inst, member, mod)   # compiling ahead (traits §16)
    _is_pattern(member) || _net_membership!(mod, inst, member)                # the second net (rule 19)
    return added
end

## What the hooks read (traits §5.2, §5.10, §5.11; lowering §11)

# every `@implement X S` of this session, as (S's TypeName, X's TypeName): the module-end hook
const _IMPLEMENTED = Set{Any}()
# a declared subtype's `@implement` the runtime refused (strict mode's ambiguity, another instance), with
# the reason: the module-end hook names it
const _REFUSED = Dict{Any,String}()

# The calls a membership fixed (traits §5.11): those a default serves at a member, and those its
# forwarding's methods serve. A later method that would take one is refused (the definition hook).
struct _FixedCall
    trait::Any       # the membership's trait
    source::Any      # the trait whose default serves the call, the forwarding field (a Symbol), or `Compiled` (its forwarding)
    member::Any
    sig::Any         # Tuple{typeof(f), argument types…}
end

# The results a membership's check inferred within the declared result (traits §5.10). A later method
# that would serve the call is inferred at it, and refused where its result leaves the declared one.
struct _CheckedResult
    trait::Any       # the membership's trait
    contract::Any    # the contract the check read: a redeclared trait's operation is looked up anew
    op::Any          # the operation (an OperationDecl)
    member::Any
    sig::Any         # Tuple{typeof(f), argument types…}, the call the check inferred
    env::Any         # the trait's parameters at the member
    receiver::Any    # the receiver type
end

# function => the records under it: made where a check passes in the session, and rebuilt for each
# membership an image activates (`_sync_image_records!`).
const _FIXED_CALLS = IdDict{Any,Vector{Any}}()
const _CHECKED_RESULTS = IdDict{Any,Vector{Any}}()
# the lists of each store, for the walks over all of them: Base's iteration of an `IdDict{Any}` is code outside the
# deep class (W-167), which a hook that walks the store would rest on. A list is never removed from its store.
const _FIXED_LISTS = Vector{Any}[]
const _CHECKED_LISTS = Vector{Any}[]
function _records_for!(d::IdDict{Any,Vector{Any}}, lists::Vector{Vector{Any}}, @nospecialize(f))
    v = get(d, f, nothing)
    v === nothing || return v::Vector{Any}
    v = Any[]
    d[f] = v
    push!(lists, v)
    return v
end

function _record_checks!(@nospecialize(X), @nospecialize(member), defaults::Vector{Any}, results::Vector{Any})
    Xb = bare(X)
    for (src, f, sig) in defaults
        push!(_records_for!(_FIXED_CALLS, _FIXED_LISTS, f), _FixedCall(Xb, src, member, sig))
    end
    for (c, op, sig, env, R) in results
        push!(_records_for!(_CHECKED_RESULTS, _CHECKED_LISTS, op.f), _CheckedResult(Xb, c, op, member, sig, env, R))
    end
    # the wrapper's forwarding methods at the member (lowering §2): each a call the membership fixes (traits §5.11)
    for (f, sig) in _kept_form_sigs(member, Xb)
        push!(_records_for!(_FIXED_CALLS, _FIXED_LISTS, f), _FixedCall(Xb, Compiled, member, sig))
    end
    return nothing
end

# The calls the wrapper's forwarding methods serve at `member` for `Xb` (lowering §2): for each operation without a
# default and arity, the receiver `Compiled{member}`, the further arguments untyped.
# The operations of a contract once per function and arity: whether (f, n, v) is new in `done`, added if so. A tuple
# that holds a function is typed by that function, so a generic call at it (a `Set`'s `in` and `push!`) is compiled
# again for each operation's function, at each load that makes a membership's records (E-564). The loop compares the
# parts and is compiled once.
# (with the receiver's position, and whether it is the member's type: `a / n::Int` and `n::Int / a` are two)
_op_shape(op::OperationDecl) = length(op.args) + 100 * op.receiver + (_at_type(op) ? 10_000 : 0)
function _first_op_key!(done::Vector{Any}, @nospecialize(f), n::Int, v::Bool)
    for i in 1:3:length(done)
        done[i] === f && done[i + 1]::Int == n && done[i + 2]::Bool == v && return false
    end
    push!(done, f); push!(done, n); push!(done, v)
    return true
end

function _kept_form_sigs(@nospecialize(member), @nospecialize(Xb))
    out = Tuple{Any,Any}[]
    c = contract(Xb)
    c === nothing && return out
    done = Any[]
    for op in c.operations
        (op.hasdefault || _at_type(op)) && continue
        _first_op_key!(done, op.f, _op_shape(op), op.vararg) || continue
        ps = Any[i == op.receiver ? Compiled{member} : _other_argument(c, op, i) for i in 1:length(op.args)]
        op.vararg && (ps[end] = Vararg{ps[end]})
        push!(out, (op.f, Tuple{Core.Typeof(op.f), ps...}))
    end
    return out
end

# the forwarding's methods, each a call the membership fixes
function _record_forwarders!(@nospecialize(X), @nospecialize(member), by::Symbol)
    Xb = bare(X)
    for (f, sig) in _fwd_sigs(member, Xb)
        push!(_records_for!(_FIXED_CALLS, _FIXED_LISTS, f), _FixedCall(Xb, by, member, sig))
    end
    return nothing
end

# The type a method made for an operation gives its argument `i`, not the receiver: `Any`, but a declared concrete type before a
# receiver that is not first (`n::Int / a`), where two operations of one function with the receiver on either side would meet, and
# at `==`, which other packages define at their own types beside any value
function _other_argument(c::Contract, op::OperationDecl, i::Int)
    ((i < op.receiver || op.f === (==)) && op.args[i][2] !== nothing) || return Any
    t = try _eval_in(c, op.args[i][2], Dict{Symbol,Any}(), Any) catch; Any end
    return t isa Type && isconcretetype(t) ? t : Any
end

# The signatures of the forwarding's methods `_define_fwd!` defines at `member` for `Xb`: for each
# required operation and arity, the receiver typed by the member, the further arguments untyped.
function _fwd_sigs(@nospecialize(member), @nospecialize(Xb))
    out = Tuple{Any,Any}[]
    c = contract(Xb)
    c === nothing && return out
    core = Base.unwrap_unionall(member)
    done = Any[]
    for op in c.operations
        op.hasdefault && continue
        _first_op_key!(done, op.f, _op_shape(op), op.vararg) || continue
        ps = Any[i == op.receiver ? (_at_type(op) ? Type{core} : core) : _other_argument(c, op, i) for i in 1:length(op.args)]
        op.vararg && (ps[end] = Vararg{ps[end]})
        push!(out, (op.f, Base.rewrap_unionall(Tuple{Core.Typeof(op.f), ps...}, member)))
    end
    return out
end

# a membership redeclared, or made again from an image's entry, fixes its calls and results anew
function _forget_records!(@nospecialize(X), @nospecialize(member))
    Xb = bare(X)
    for recs in _FIXED_LISTS
        _forget_in!(recs, member, Xb)
    end
    for recs in _CHECKED_LISTS
        _forget_in!(recs, member, Xb)
    end
    return nothing
end

# a loop, not `filter!` with a closure: a closure over the trait would be compiled per trait (E-322)
function _forget_in!(recs::Vector{Any}, @nospecialize(member), @nospecialize(Xb))
    j = 0
    for i in eachindex(recs)
        r = recs[i]
        (getfield(r, :member) === member && getfield(r, :trait) === Xb) && continue
        j += 1
        recs[j] = r
    end
    resize!(recs, j)
    return nothing
end

# The memberships images activated (compiler §9), read from the runtime's list up to the library's
# cursor: for each in force, at a concrete member and a set with a contract, its records are made again,
# without inference (`_records_at`), the member's old ones forgotten first, so that a membership's
# records come back however often it is met. The membership and the contract are the record; the
# dictionaries are a cache of them (traits §5.10). Run before a definition or an image's methods are
# checked. A failure here warns and refuses nothing.
const _ENTRY_CURSOR = Ref(0)
const _CHECK_CURSOR = Ref(0)

function _sync_image_records!()
    _sync_image_checks!()
    n = Int(ccall(:jl_activated_memberships_count, Csize_t, ()))
    n <= _ENTRY_CURSOR[] && return nothing
    list = ccall(:jl_activated_memberships, Any, ())::Core.SimpleVector
    from = _ENTRY_CURSOR[] + 1
    _ENTRY_CURSOR[] = length(list)
    for i in from:length(list)
        en = list[i]
        try
            _records_from_entry!(en)
        catch err
            _runtime_site(() -> @warn "TraitWorld: the records of an image's membership were not made" entry = en exception = err)
        end
    end
    # every record has a valid check instance: the image's own, found under its owner, else made again (traits §5.10)
    _take_loaded_check_instances!()
    world = Base.get_world_counter()
    for recs in _CHECKED_LISTS
        _ensure_check_instances!(recs, world)
    end
    return nothing
end

# The checks images kept (lowering §11): the runtime's list of (member type, trait) pairs, read up to
# the library's cursor. A failure here warns and refuses nothing.
function _sync_image_checks!()
    list = ccall(:jl_activated_member_checks, Any, ())::Vector{Any}
    n = length(list)
    n <= _CHECK_CURSOR[] && return nothing
    from = _CHECK_CURSOR[] + 1
    _CHECK_CURSOR[] = n
    for i in from:2:n-1
        T, X = list[i], list[i + 1]
        try
            _restore_checked!(T, X)
        catch err
            _runtime_site(() -> @warn "TraitWorld: the records of a member an image checked were not made" member = T trait = X exception = err)
        end
    end
    return nothing
end

function _records_from_entry!(@nospecialize(en))
    getfield(en, :max_world, :acquire) == typemax(UInt64) || return nothing
    S = getfield(en, :member)
    isconcretetype(S) || return nothing    # a pattern's members get their records at their first use
    inst = getfield(en, :instance)
    X = bare(inst)
    (istrait(X) && contract(X) !== nothing) || return nothing
    by = getfield(en, :by)
    how = How(by isa Symbol ? by : nothing)
    _forget_records!(X, S)
    _record_checks!(X, S, _records_at(X, S, inst, how)...)
    how.by === nothing || _record_forwarders!(X, S, how.by)
    return nothing
end

# The definition hook (compiler §10.1). Before a method is visible: the scope's pirates, strict
# mode's walk, then the membership's own checks. After: strict mode's log, the bounded check.
# A check's error is returned: the runtime raises it at the definition, whose line is then its first
# frame, not the library's (traits §11.3; compiler §10.1).
function _definition_hook(m::Method, after::Bool)
    try
        _definition_checks(m, after)
        return nothing
    catch e
        (e isa _CheckError || e isa PirateError || e isa PackageCheckError || e isa NamedPartError) || rethrow()
        return e
    end
end
function _definition_checks(m::Method, after::Bool)
    if after
        es = _take_endings()             # the deep code the definition ended (compiler §10.2)
        _strict_on_definition(m, true)   # strict mode's check after the definition (traits §12.3)
        STRICT[] || _report_endings!(es) # the pirate's report, by default (traits §12.2)
        _implicit_declaration!(m)        # a public method written with its result, in a fully typed module (traits §6.5)
        # the checks below compile the library's own machinery: kept out of the image of the package that defines
        # the method, as the end's checks are (traits §14.1, T-194)
        return _outside_the_image() do
            by_bounds = _by_bounds()        # (the engine's edit asks what follows from the result, so after it)
            by_bounds || _edit_needed(m) && _runtime_site(_package_check_edit, m)   # a method that changes a checked module's entries, defined after its end (traits §14.3)
            _rule10_after_needed(m) && _runtime_site(_rule10_after_definition, m)   # rule 10's result, where the module has ended or never ends (traits §6.8)
            by_bounds && _edit_needed(m) && _runtime_site(_package_check_edit, m)
            _in_ambiguity_scope(m) && _runtime_site(_ambiguities_at_definition!, m)  # rule 17: a method at a trait, against other packages'
            _named_parts_needed(m) && _runtime_site(_named_parts_after, m)           # a type a method names loses its calls to another (traits §6.3)
            _check_bounded(m)
        end
    end
    _check_pirate(m)                     # a scope that declares `no_pirates` (traits §12.2)
    _check_declared_method(m)            # a method of a declared function, against its declarations (traits §6.8)
    # a `where` variable only a `Callable`'s inputs name, used as a value (traits §9): read where the signature names
    # `Callable`, through a run-time site by intent (it reads the method's code)
    if _mentions_callable(m.sig)
        _runtime_site(_check_callable_unbound, m)
        _runtime_site(_check_at_entry!, m)   # a function given at `Callable{A, S}` is checked where it enters (traits §9)
    end
    _named_parts_asked_before(m) && _runtime_site(_named_parts_before, m)   # strict mode: a type a method names would lose its calls (traits §6.3)
    _strict_on_definition(m, false)      # strict mode: a pirate that would win at a fact (traits §12.3)
    try
        _check_membership_calls(m)
    catch
        STRICT[] && _strict_log_stop!()  # the after branch, which stops strict mode's log, will not run
        rethrow()
    end
    return nothing
end

# A method about to be defined, or an image's method about to be activated, that would take a call a
# membership fixed (traits §5.11), make it ambiguous at the member, or serve a checked call with a result
# outside the declared one (traits §5.10), is refused: an ImplementError.
function _check_membership_calls(m::Method)
    _sync_image_records!()
    sig = Base.unwrap_unionall(m.sig)
    (sig isa DataType && !isempty(sig.parameters)) || return nothing
    fT = sig.parameters[1]
    (fT isa DataType && isdefined(fT, :instance)) || return nothing
    fixed = get(_FIXED_CALLS, fT.instance, nothing)
    checked = get(_CHECKED_RESULTS, fT.instance, nothing)
    written = get(_WRITTEN, fT.instance, nothing)
    fixed === nothing && checked === nothing && written === nothing && return nothing
    world = Base.get_world_counter()
    written === nothing || _check_written(m, written, world)
    if fixed !== nothing
        for r in fixed
            r = r::_FixedCall
            s = typeintersect(r.sig, m.sig)      # the record's calls the method applies to
            (s === Union{} || !_would_win(m, s, world)) && continue
            r.source === Compiled && _outside_stated(r, fT.instance, s) && continue
            how = r.source === Compiled ? "the wrapper `Compiled{$(r.member)}`'s forwarding of $(r.trait)" :
                  r.source isa Symbol ? "the forwarding of $(r.trait) by the field $(r.source)" : "a default of $(bare(r.source))"
            fix = r.source === Compiled ? "the wrapper calls the member's own method: define it at $(r.member), not at its wrapper" :
                                          "define the method before `@implement`, or in its block"
            throw(_method_refused(r.trait, r.member, "$how serves $(nameof(fT.instance)) at $(r.member) since its membership: " * fix))
        end
    end
    checked === nothing && return nothing
    for r in checked
        r = r::_CheckedResult
        s = typeintersect(r.sig, m.sig)
        (s === Union{} || !_would_win(m, s, world)) && continue
        declared = _declared_result(r)
        declared === nothing && continue           # the trait no longer declares the operation
        f = nameof(fT.instance)
        cur = _current_method(s, world)
        if cur !== nothing && cur !== m && !(cur.sig == m.sig) &&
           ccall(:jl_type_morespecific, Cint, (Any, Any), m.sig, cur.sig) == 0
            throw(_method_refused(r.trait, r.member,
                "the method $m\n    would make $f ambiguous with $cur\n    at the member $(r.member)'s call of " *
                "$(bare(r.trait))'s $(_declared(r.op, r.contract))\n    fix: define it more specific than that method, or not at this member"))
        end
        rt = _infer_new_method(m, s, world)
        rt <: declared && continue
        throw(_method_refused(r.trait, r.member,
            "the method $m\n    would serve the member $(r.member)'s call of $(bare(r.trait))'s " *
            "$(_declared(r.op, r.contract))\n    and infers its result as $rt, outside the declared $declared\n" *
            "    fix: return within $declared, or do not define the method at this member"))
    end
    return nothing
end

# Whether the calls `s` of the wrapper's forwarding lie outside the arguments that the trait states: a package's `+(::Any, x::Own)` takes no
# call that `+(a::X, b::Self)` states, and stays its owner's to define. (Read where a method meets a record, not when the record is made: a load
# makes a record for each membership.)
function _outside_stated(r::_FixedCall, @nospecialize(f), @nospecialize(s))
    c = contract(r.trait)::Union{Contract,Nothing}
    c === nothing && return false
    ps = (Base.unwrap_unionall(s)::DataType).parameters
    found = false
    for op in c.operations
        (op.f === f && !op.hasdefault) || continue
        op.vararg && return false
        (length(op.args) + 1 == length(ps) && ps[op.receiver + 1] === Compiled{r.member}) || continue
        found = true
        outside = false
        for i in 1:length(op.args)
            ex = op.args[i][2]
            (i == op.receiver || ex === nothing) && continue
            t = ex === :Self ? Union{r.member, Compiled{r.member}, Core.Dynamic} : try _eval_in(c, ex, Dict{Symbol,Any}(), r.member) catch; Any end
            t isa Type && typeintersect(Base.rewrap_unionall(ps[i + 1], s), t) === Union{} && (outside = true; break)
        end
        outside || return false
    end
    return found
end

# the declared result at the record's call, from the trait's contract now: a redeclared contract's
# operation of the same name and arguments, or nothing where it has none. A trait whose name now
# holds another type (a redeclaration that made a new type) has no members of its own any more.
function _declared_result(r::_CheckedResult)
    # the trait the operation belongs to: the membership's trait, or a supertrait whose contract the check read
    t = (r.contract::Contract).trait
    tn = (Base.unwrap_unionall(t)::DataType).name
    Base.invokelatest(isdefinedglobal, tn.module, tn.name) &&
        Base.invokelatest(getglobal, tn.module, tn.name) === tn.wrapper || return nothing
    c = contract(t)::Union{Contract,Nothing}   # a run-time site (an untyped trait): its result typed here
    c === nothing && return nothing
    op = r.op
    if c !== r.contract
        # a loop, not `findfirst` with a closure: the closure is compiled where it first runs (a load under strict mode)
        k = 0
        ops = c.operations
        for j in 1:length(ops)
            o = ops[j]
            if o.name === op.name && length(o.args) == length(op.args) && o.receiver == op.receiver &&
               o.vararg == op.vararg && !o.hasdefault
                k = j
                break
            end
        end
        k == 0 && return nothing
        op = c.operations[k]
    end
    d = try _eval_in(c, op.result, r.env, r.receiver) catch; nothing end
    return d isa Type ? d : nothing
end

# the one method dispatch selects at `s` now, or nothing (no method, or ambiguous)
function _current_method(@nospecialize(s), world::UInt)
    ms = Base._methods_by_ftype(s, nothing, 1, world, false, Ref{UInt}(typemin(UInt)), Ref{UInt}(typemax(UInt)), Ptr{Int32}(C_NULL))
    (ms isa Vector && length(ms) == 1) || return nothing
    return (ms[1]::Core.MethodMatch).method
end

# The result of the method `m`, not yet in the table, at the call `s`: `m` itself inferred, without
# caching (the method may be refused). A call `m` makes to its own function sees the methods in force,
# so a self-recursive method's recursion is inferred at the method it replaces. Any on a failure.
function _infer_new_method(m::Method, @nospecialize(s), world::UInt; reach = nothing)
    try
        _, sparams = ccall(:jl_type_intersection_with_env, Any, (Any, Any), s, m.sig)::Core.SimpleVector
        mi = Base.specialize_method(m, s, sparams)
        frame = Base.invoke_in_typeinf_world(CC.typeinf_frame, _runtime_site(CC.NativeInterpreter, world), mi, false)   # the compiler's own world, as `_classify`; its constructor is code outside the class (W-167)
        frame === nothing && return Any
        # rule 10's reach (traits §6.8): the functions the result rested on, through the code its callees have cached
        reach === nothing || _note_edges!(reach[2], reach[1], frame.edges)
        return CC.widenconst(CC.ignorelimited(frame.result.result))
    catch
        return Any
    end
end
# the functions a frame's edges reach, through the edges of the code they hold, noted for `m`: only those a later method
# can change its verdict through (`_reach_key`: the package's own functions; the review of FT-S1, §4). A reach cut at its
# bound (2000 instances) notes `m` under `:any`: every later method judges it again (default deny)
function _note_edges!(reach::IdDict{Any,Vector{Method}}, m::Method, edges)
    root = _package_root(m.module)
    work = Any[e for e in edges]
    seen = IdSet{Any}()
    note(key) = (v = get!(() -> Method[], reach, key); any(x -> x === m, v) || push!(v, m))
    while !isempty(work)
        if length(seen) >= 2000
            note(:any)
            break
        end
        e = pop!(work)
        e isa Core.CodeInstance && (e = CC.get_ci_mi(e))
        e isa Core.MethodInstance || continue
        e in seen && continue
        push!(seen, e)
        d = e.def
        if d isa Method
            u = Base.unwrap_unionall(d.sig)
            if u isa DataType && !isempty(u.parameters)
                key = _reach_key(u.parameters[1], root)
                key === nothing || note(key)
            end
        end
        if isdefined(e, :cache)
            ci = e.cache
            while true
                isdefined(ci, :edges) && append!(work, ci.edges)
                isdefined(ci, :next) || break
                ci = ci.next
            end
        end
    end
    return reach
end

# The image hook (compiler §10.1): an image's method that the membership checks refuse stays inactive,
# with a warning (traits §5.10, §5.11); strict mode's winning pirates too (lowering §13).
function _image_methods_hook(ms::Vector{Any}, pkg::String)
    _ambiguities_pending!(ms)            # rule 17: reported after the load
    twice = _image_methods_seen!(ms)     # the named parts these methods hide (traits §6.3), and another package's method replaced (§12.2)
    drop = Any[]
    for m in ms
        m isa Method || continue
        try
            _check_membership_calls(m)
        catch e
            e isa ImplementError || rethrow()
            _runtime_site(() -> @warn "$pkg: a method left inactive" method = m exception = e)
            push!(drop, m)
        end
    end
    _record_written!(ms)                 # what the image's memberships wrote: its own methods were checked at its build
    for m in _strict_image_refusals(ms)
        m in drop || push!(drop, m)
    end
    isempty(twice) || _runtime_site(_warn_replaced_breakers, twice, drop)
    return drop
end

# The module-end hook (compiler §10.1): the methods that waited for later definitions are classified
# (compiler §6.7), and a type the module defines with a trait as its declared supertype, and no `@implement` for it,
# is refused at the module's end (traits §5.2).
function _module_end_hook(m::Module)
    _end_pending_bounded(m)
    _end_implicit_declarations(m)
    containers = Any[]                  # its own types under one of Julia's abstract containers
    for name in names(m; all = true)
        isdefined(m, name) || continue
        T = try getglobal(m, name) catch; continue end
        T isa Type || continue
        S = Base.unwrap_unionall(T)
        (S isa DataType && S.name.module === m && S.name.name === name) || continue
        istrait(S) && continue
        X = supertype(S)
        while X !== Any && !istrait(X)
            X = supertype(X)
        end
        X === Any && _module_mode(m) != 0 && !isabstracttype(S) && push!(containers, S.name.wrapper)
        X === Any && continue
        # a set whose contract no `@trait` declared (Base's `IO`, traits §9b): a declared subtype is a
        # member, as in Julia
        contract(X) === nothing && continue
        (S.name, X.name) in _IMPLEMENTED && continue
        kind = isabstracttype(S) ? "abstract type" : "struct"
        why = get(_REFUSED, (S.name, X.name), nothing)
        why === nothing || throw(ImplementError(X.name.wrapper, S.name.wrapper,
            "$kind $(S.name.name) <: $(X.name.name): its `@implement` was refused: $why"))
        throw(ImplementError(X.name.wrapper, S.name.wrapper,
            "$kind $(S.name.name) <: $(X.name.name) needs `@implement $(X.name.name) $(S.name.name)` before the end of module $m"))
    end
    # what its methods and memberships hide of a type another method names, where no later method decided it (traits §6.3)
    haskey(_NAMED_PENDING, m) && _runtime_site(_named_parts_at_end, m)
    # the ties of the packages it loads that it did not break (rule 17), at the end of the package being built
    isempty(_AMBIG_AT_END) || Base.moduleroot(m) !== m || _runtime_site(_ambiguities_at_end!)
    # a module in a fully typed mode: the package check, all its entries in one check (traits §14.3), rule 10's results
    # with them; any other module: rule 10's results at its end (traits §6.8)
    # (the check is the library's tool over any code: reached through a run-time site, W-167)
    # (the checks' own code, compiled where they first run, is the library's and is not recorded for the package's image:
    # the whole of the end's checks inside `_outside_the_image`, their compilation included; traits §14.1, T-194)
    _outside_the_image() do
        # a module restricted to a surface (traits §13): the names it uses outside it, at their lines
        haskey(_SURFACE, m) && _runtime_site(_surface_at_end, m)
        # its containers, each held to what is stated of every type under Julia's abstract one (traits §5.10)
        for T in containers
            _runtime_site(_check_container, T, m)
        end
        if _module_mode(m) != 0 || string(nameof(m)) in split(get(ENV, "JULIA_TW_PACKAGE_CHECK", ""), ',')
            _runtime_site(_package_check_at_end, m)
        else
            haskey(_RULE10_PENDING, m) && _runtime_site(_rule10_at_end, m)
        end
        # rule 19, the second net: the checked packages' code the module's methods and memberships change, at its types
        _net_on() && _runtime_site(_second_net_at_end, m)
        # where an image is written, the checks kept for a session's next call go with the end's (traits §14.1)
        ccall(:jl_generating_output, Cint, ()) == 0 || _runtime_site(_drop_kept_checks!)
        # and any code at a stand-in the end's checks left in Julia's caches goes with them (traits §14.1; T-194)
        _runtime_site(_drop_standin_code!)
    end
    isempty(_AHEAD_AT) || _runtime_site(_ahead_at_end!, m)
    return nothing
end

# whether S is a subtype of the trait instance by its declared supertypes alone
function _declared_subtype(S::DataType, @nospecialize(inst))
    tn = (Base.unwrap_unionall(inst)::DataType).name
    t = S
    while t !== Any
        t.name === tn && return t <: inst
        t = supertype(t)
    end
    return false
end

# A family states its trait's instance with its own variables (traits §5.8; lowering §4).
function _pattern_instance(@nospecialize(X), @nospecialize(member))
    c = contract(X)
    if X isa UnionAll && c !== nothing && !isempty(c.params)
        throw(ImplementError(X, member, "a family or abstract member states the trait's instance with its variables, as @implement $(bare(X)){…} S{T} where {T}"))
    end
    return X
end

# A member's forwarding (traits §5.5; lowering §2): _fwd(t::S, ::Type{X}) = t.f, and for each of X's
# required operations a method at the member that calls the operation on the field, so that the
# trait's method for a required operation serves no type that joins later (compiler §5.6). The
# methods are the membership's, as its declaration is: no block's owner rule. Returns the methods.
function _define_fwd!(mod::Module, @nospecialize(member), @nospecialize(Xb), by::Symbol)
    f = GlobalRef(@__MODULE__, :_fwd)
    Core.eval(mod, :($f(t::$member, ::Type{$Xb}) = getfield(t, $(QuoteNode(by)))))
    m = which(_fwd, Tuple{member isa UnionAll ? Base.unwrap_unionall(member) : member, Type{Xb}})
    _FWD_FIELDS[m] = by
    defined = Method[m]
    c = contract(Xb)
    c === nothing && return defined
    done = Any[]
    for op in c.operations
        op.hasdefault && continue
        _first_op_key!(done, op.f, _op_shape(op), op.vararg) || continue
        fref = GlobalRef(parentmodule(op.f), nameof(op.f))
        names = Symbol[nm for (nm, _) in op.args]
        rname = names[op.receiver]
        at = _at_type(op)               # at the type: called at the field's type
        sigargs = Any[i == op.receiver ? Expr(:(::), nm, at ? :(Type{<:$member}) : member) :
                      _other_argument(c, op, i) === Any ? nm : Expr(:(::), nm, _other_argument(c, op, i)) for (i, nm) in enumerate(names)]
        callargs = Any[i == op.receiver ? (at ? :($fieldtype($rname, $(QuoteNode(by)))) : :(getfield($rname, $(QuoteNode(by))))) : nm for (i, nm) in enumerate(names)]
        if op.vararg
            sigargs[end] = Expr(:..., sigargs[end])
            callargs[end] = Expr(:..., callargs[end])
        end
        before = Set{Method}(methods(op.f))
        Core.eval(mod, Expr(:function, Expr(:call, fref, sigargs...), Expr(:call, fref, callargs...)))
        for m2 in methods(op.f)
            m2 in before || push!(defined, m2)
        end
    end
    return defined
end

# The block's methods (traits §5.4): each a method of an operation of the traits, the
# receiver typed by the member, unannotated further arguments typed as declared.
function _define_block!(mod::Module, traits::Vector{Any}, @nospecialize(member), block::Expr)
    defined = Method[]
    try
        for item in block.args
            item isa LineNumberNode && continue
            (Meta.isexpr(item, :(=)) || Meta.isexpr(item, :function)) && Meta.isexpr(item.args[1], :call) ||
                error("@implement: a block holds the operations' methods, f(x, …) = …; got $item")
            call, body = item.args[1], item.args[2]
            fname = call.args[1]
            cargs = call.args[2:end]
            op, c, X = _find_op(traits, fname, cargs)
            env = _stated_env(c, X)
            newargs = Any[]
            for (i, a) in enumerate(cargs)
                if i == op.receiver && _at_type(op)
                    # an operation at the type: `Base.one(::Type{S}) = …`, or a name, typed by the member's type
                    nm = a isa Symbol ? a : Meta.isexpr(a, :(::), 2) ? a.args[1] : gensym(:T)
                    push!(newargs, Expr(:(::), nm, Type{member}))
                elseif i == op.receiver
                    nm = a isa Symbol ? a : Meta.isexpr(a, :(::)) ? a.args[1] : error("@implement: the receiver is a name: $a")
                    push!(newargs, Expr(:(::), nm, member))
                elseif a isa Symbol
                    ty = op.args[i][2]
                    t = ty === nothing ? nothing : try _eval_in(c, ty, env, member) catch; nothing end
                    push!(newargs, t isa Type && !Base.has_free_typevars(t) ? Expr(:(::), a, t) : a)
                else
                    push!(newargs, a)
                end
            end
            _check_block_owner(mod, op.f, member)
            fref = GlobalRef(parentmodule(op.f), nameof(op.f))
            before = Set{Method}(methods(op.f))
            sig = Expr(:call, fref, newargs...)
            # a family's variables are the method's static parameters: in scope in its body (`T` in
            # `@implement CoreIntegrator{Vector{T}, Float64} Tsit5Integrator{T, M} where {T, M}`)
            if member isa UnionAll && (wh = _where_exprs(member)) !== nothing
                k = nothing
                for i in 1:length(newargs)  # a loop: Base's `findfirst` over `Vector{Any}` is outside the deep class (W-167)
                    a = newargs[i]
                    Meta.isexpr(a, :(::), 2) && (a.args[2] === member || a.args[2] === Type{member}) && (k = i; break)
                end
                if k !== nothing
                    mex = _type_expr(Base.unwrap_unionall(member))
                    newargs[k] = Expr(:(::), newargs[k].args[1], newargs[k].args[2] === member ? mex : :(Type{$mex}))
                    sig = Expr(:where, Expr(:call, fref, newargs...), wh...)
                end
            end
            Core.eval(mod, Expr(:function, sig, body))
            for m in methods(op.f)
                m in before || push!(defined, m)
            end
        end
    catch
        if ccall(:jl_generating_output, Cint, ()) == 0
            for m in defined; Base.delete_method(m); end
        end
        rethrow()
    end
    return defined
end

# A pattern's variables as a `where` clause's expressions, `T` or `T <: ub` (nothing where a variable has a
# lower bound, which a method's `where` would have to state too)
function _where_exprs(@nospecialize(member))
    out = Any[]
    u = member
    while u isa UnionAll
        v = u.var
        v.lb === Union{} || return nothing
        push!(out, v.ub === Any ? v.name : Expr(:<:, v.name, _type_expr(v.ub)))
        u = u.body
    end
    return out
end
# A type as an expression, its free variables by their names (for a method's signature)
function _type_expr(@nospecialize(t))
    t isa TypeVar && return t.name
    t isa Symbol && return QuoteNode(t)
    t isa Union && return Expr(:curly, GlobalRef(Core, :Union), Any[_type_expr(x) for x in Base.uniontypes(t)]...)
    if t isa UnionAll
        return Expr(:where, _type_expr(Base.unwrap_unionall(t)), (_where_exprs(t)::Vector{Any})...)
    end
    t isa Core.TypeofVararg && return isdefined(t, :N) ? Expr(:curly, GlobalRef(Core, :Vararg), _type_expr(t.T), _type_expr(t.N)) :
                                       isdefined(t, :T) ? Expr(:curly, GlobalRef(Core, :Vararg), _type_expr(t.T)) : GlobalRef(Core, :Vararg)
    t isa DataType || return t
    Base.has_free_typevars(t) || return t
    ref = GlobalRef(t.name.module, t.name.name)
    return Expr(:curly, ref, Any[_type_expr(p) for p in t.parameters]...)
end

# (a trait may state a function twice at one count of arguments, `a / b::Self`, `a / n::Int`, `one(a)`, `one(::Type{Self})`:
# the arguments as written say which, and one written without a type is a value of the member where a statement has it so)
function _find_op(traits::Vector{Any}, fname, cargs)
    name = fname isa Symbol ? fname : Meta.isexpr(fname, :.) ? fname.args[end].value : fname
    n = length(cargs)
    best, found = typemax(Int), nothing
    for X in traits, (c, _) in _contracts_of(X isa DataType ? X : bare(X))
        for op in c.operations
            op.name === name && length(op.args) == n || continue
            p = _misfit(op, cargs)
            p < best && ((best, found) = (p, (op, c, X)))
        end
    end
    found === nothing && error("@implement: $name with $n arguments is not an operation of $(_runtime_site(join, traits, ", "))")
    return found
end
function _misfit(op::OperationDecl, cargs::Vector{Any})
    p = 0
    for i in 1:length(cargs)
        a, ty = cargs[i], op.args[i][2]
        t = a isa Expr && a.head === :(::) ? a.args[end] : nothing
        value = ty === nothing || ty === :Self          # a value of the member, or of any type
        if i == op.receiver
            p += (t isa Expr && t.head === :curly && t.args[1] === :Type) == _at_type(op) ? 0 : 100
        elseif t !== nothing
            p += value || _runtime_site(==, t, ty)::Bool ? 0 : 100
        else
            p += value ? 0 : 1
        end
    end
    return p
end

function _stated_env(c::Contract, @nospecialize(X))
    env = Dict{Symbol,Any}()
    X isa DataType || return env
    dt = Base.unwrap_unionall(X)::DataType
    dt.name === (Base.unwrap_unionall(c.trait)::DataType).name || return env
    for i in 1:length(c.params)                             # by index (W-170)
        p = c.params[i]
        v = dt.parameters[i]
        v isa TypeVar || (env[p] = v)
    end
    return env
end

## Members of a pattern, checked at their first use (lowering §4)

"A pattern's membership: the pattern, the trait's instance, how its members serve the trait. A record of one type, so
that code over it is compiled once, not per the types of a tuple of the three (W-170)."
struct _Pattern
    member::Any
    inst::Any
    how::How
end
"the patterns declared in this session whose members are checked at their first use"
const _PATTERNS = _Pattern[]
_pending!(@nospecialize(member), @nospecialize(inst), how::How) = push!(_PATTERNS, _Pattern(member, inst, how))

# a loop: a closure over the pattern would be compiled per pattern type (E-322)
function _has_pattern(out::Vector{_Pattern}, @nospecialize(pat), @nospecialize(inst))
    for p in out
        p.member == pat && p.inst == inst && return true
    end
    return false
end

# The patterns of `X` that may hold `T`: those declared in this session, and those on the runtime's
# entries of `T`'s TypeName and its supertypes', which a package image keeps (the library's table is
# this session's only: another package's additions to it are not in that package's image).
function _patterns_for(@nospecialize(T), @nospecialize(X))
    out = _Pattern[]
    for p in _PATTERNS
        bare(p.inst) === bare(X) && push!(out, p)
    end
    Xname = (Base.unwrap_unionall(bare(X))::DataType).name
    d = Base.unwrap_unionall(T)
    while d isa DataType && d !== Any
        for en in getfield(d.name, :memberships, :acquire)
            getfield(en, :set) === Xname || continue
            getfield(en, :max_world, :acquire) == typemax(UInt64) || continue
            pat, inst = getfield(en, :member), getfield(en, :instance)
            _is_pattern(pat) || continue
            # not a pattern `@implement` declared: `Dynamic{X}`'s and `Compiled`'s memberships, a trait's supertraits
            core = Base.unwrap_unionall(pat)
            (core isa DataType && (core.name === Base.unwrap_unionall(Dynamic).name ||
                                   core.name === Base.unwrap_unionall(Compiled).name || istrait(core))) && continue
            _has_pattern(out, pat, inst) && continue
            by = getfield(en, :by)
            push!(out, _Pattern(pat, inst, How(by isa Symbol ? by : nothing)))
        end
        d = d.super
    end
    return out
end

"the kept answers per (member type, trait): `nothing` for a member that passed, else the error; `InProgress(task)` while a task checks it"
const _CHECKED = IdDict{Any,Any}()
"the world a failed check was made in: the failure answers for that world alone, since a later method or declaration can make the check pass (compiler §10.4)"
const _FAILED_IN = IdDict{Any,UInt}()
# Checks run on several threads at once (compiler §10.4: a check is the task's state): the table is read and written
# under a lock held only for that, never across a check
const _CHECKED_LOCK = ReentrantLock()
function _checked_get(@nospecialize(key))
    lock(_CHECKED_LOCK)
    try
        return get(_CHECKED, key, missing)
    finally
        unlock(_CHECKED_LOCK)
    end
end
function _checked_set!(@nospecialize(key), @nospecialize(v), world::UInt)
    lock(_CHECKED_LOCK)
    try
        _CHECKED[key] = v
        v === nothing || (_FAILED_IN[key] = world)
    finally
        unlock(_CHECKED_LOCK)
    end
    return nothing
end
function _checked_delete!(@nospecialize(key))
    lock(_CHECKED_LOCK)
    try
        delete!(_CHECKED, key)
    finally
        unlock(_CHECKED_LOCK)
    end
    return nothing
end

"""
    check_first_use(T, X)

Check the member `T` of a pattern's membership in `X` (lowering §4), once: the answer is kept,
a failure too, and raised at every later use.
"""
function check_first_use(@nospecialize(T), @nospecialize(X))
    # `Callable` has no contract to check at a member: its signature is checked at the box (traits §9)
    bare(X) === Core.Callable && return nothing
    key = (T, bare(X))
    me = current_task()
    lock(_CHECKED_LOCK)
    r = try
        r0 = get(_CHECKED, key, missing)
        r0 isa ImplementError && get(_FAILED_IN, key, UInt(0)) != Base.get_world_counter() && (r0 = missing)
        r0 === missing && (_CHECKED[key] = InProgress(me))    # this task checks it
        r0
    finally
        unlock(_CHECKED_LOCK)
    end
    # another task's check of the same member: its answer, once it ends (the hook runs where no runtime lock is held,
    # compiler §10.4, so waiting may switch tasks)
    while r isa InProgress && (r::InProgress).task !== me
        yield()
        r = _checked_get(key)
        r === missing && return check_first_use(T, X)          # that check raised, and kept nothing: check it here
    end
    if r === missing
        # a member by its definition used before its `@implement` (traits §5.2): raised at each use,
        # and not kept, since the declaration may follow
        u = _undeclared_by_definition(T)
        u === nothing || (_checked_delete!(key); throw(u))
        world = Base.get_world_counter()
        r = try
            _check_pattern_member(T, X)
        catch err
            _checked_delete!(key)
            rethrow()
        end
        _checked_set!(key, r, world)
        # a checked member of a pattern joins its trait's candidates for the split (compiler §7.2)
        r === nothing && isconcretetype(T) && ccall(:jl_register_candidate, Cvoid, (Any, Any), X, T)
    elseif r isa InProgress
        # this task's own check reaches its member again
        throw(ImplementError(X, T, "the check of $T as a member of $(bare(X)) reaches $T again"))
    end
    r === nothing || throw(r)
    return nothing
end

# The type on `T`'s chain of declared supertypes whose supertype is a trait with a contract, where no
# membership entry in force declares it (traits §5.2): the error for a use before its `@implement`.
function _undeclared_by_definition(@nospecialize(T))
    d = Base.unwrap_unionall(T)
    while d isa DataType && d !== Any
        s = d.super
        if istrait(s)
            contract(s) === nothing && return nothing    # a set no `@trait` declared (traits §9b)
            for en in getfield(d.name, :memberships, :acquire)
                getfield(en, :set) === s.name && getfield(en, :max_world, :acquire) == typemax(UInt64) &&
                    return nothing
            end
            kind = isabstracttype(d) ? "abstract type" : "struct"
            return ImplementError(s.name.wrapper, d.name.wrapper,
                "$kind $(d.name.name) <: $(s.name.name) is used before its `@implement $(s.name.name) $(d.name.name)`")
        end
        d = s
    end
    return nothing
end

struct InProgress
    task::Task
end

# the runtime's member hook (compiler §10.4): called at a member's first use at dispatch
_member_hook(@nospecialize(T), @nospecialize(X)) = (check_first_use(T, X); nothing)

# The pattern's membership that makes `T` a member of `X`: the trait's instance at `T` (the pattern's
# variables matched against `T`) and how the member serves the trait; `nothing` where there is none.
function _member_instance_at(@nospecialize(T), @nospecialize(X))
    for p in _patterns_for(T, X)::Vector{_Pattern}
        pat, inst, how = p.member, p.inst, p.how
        T <: pat || continue
        Tinst = inst
        if Base.has_free_typevars(inst)
            ti, vals = ccall(:jl_type_intersection_with_env, Any, (Any, Any), T, pat)::Core.SimpleVector
            tvs = Any[]
            p = pat
            while p isa UnionAll
                push!(tvs, p.var)
                p = p.body
            end
            Tinst = inst
            for k in 1:length(tvs)      # by index: Base's `enumerate` over `Vector{Any}` is outside the deep class (W-167)
                tv = tvs[k]
                Tinst = _subst_tv(Tinst, tv, vals[k])
            end
        end
        return _MemberAt(Tinst, how)
    end
    return nothing
end
"A member's trait instance and how it serves the trait (`_member_instance_at`): a record, as `_Pattern`."
struct _MemberAt
    inst::Any
    how::How
end

function _check_pattern_member(@nospecialize(T), @nospecialize(X))
    r = _member_instance_at(T, X)::Union{Nothing,_MemberAt}
    r === nothing && return nothing
    Tinst, how = r.inst, r.how
    _, _, problems = check_member(bare(X), T; stated = Tinst, how)
    isempty(problems) || return ImplementError(Tinst, T, problems)
    # a member checked at its first use keeps its check while it is a member (traits §5.10, §5.11)
    _record_checks!(X, T, _records_at(X, T, Tinst, how)...)
    return nothing
end

# A pattern's member whose check passed while an image was built (lowering §11): the image keeps the
# answer, and the runtime does not ask the hook for it again. Its records are made again here, without
# inference, as an image's membership's are; the answer joins the library's own.
function _restore_checked!(@nospecialize(T), @nospecialize(X))
    key = (T, bare(X))
    _checked_get(key) === missing || return nothing
    r = _member_instance_at(T, X)::Union{Nothing,_MemberAt}
    r === nothing && return nothing
    Tinst, how = r.inst, r.how
    _forget_records!(X, T)
    _record_checks!(X, T, _records_at(X, T, Tinst, how)...)
    _checked_set!(key, nothing, UInt(0))
    isconcretetype(T) && ccall(:jl_register_candidate, Cvoid, (Any, Any), X, T)
    return nothing
end

_subst_tv(@nospecialize(t), tv::TypeVar, @nospecialize(v)) =
    Base.has_free_typevars(t) ? ccall(:jl_instantiate_type_in_env, Any, (Any, Any, Ptr{Any}), t, UnionAll(tv, t), Ref{Any}(v)) : t
