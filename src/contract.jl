# A trait's contract (traits §4; lowering §2), kept on the trait's TypeName (compiler §4.1).
# Type expressions are kept as written and evaluated in the declaring module, with the trait's
# parameters and `Self` bound to the values of the member being checked.

"An operation: a generic function with declared argument types and a declared result (traits §4.1)."
struct OperationDecl
    name::Symbol                  # the function's name, as written (`length` for `Base.length`)
    f::Any                        # the generic function
    args::Vector{Pair{Symbol,Any}}  # argument names => declared type expressions
    vararg::Bool                  # whether the last argument is a vararg
    receiver::Int                 # the receiver's position
    result::Any                   # the declared result's expression
    wherevars::Vector{Any}        # the operation's own `where` variables, as written
    hasdefault::Bool              # whether the trait gives a default (traits §4.2)
end

"A declared field (traits §4.3)."
struct FieldDecl
    name::Symbol
    type::Any                     # expression
    isconst::Bool                 # `@const`: read-only through the trait
end

"A trait's contract: what each membership is checked against (traits §5.10)."
struct Contract
    trait::Any                    # the trait, bare
    mod::Module                   # the declaring module
    params::Vector{Symbol}
    bounds::Vector{Any}           # each parameter's bound's expression, `nothing` if none
    inputs::Vector{Symbol}        # `@input` parameters
    supers::Vector{Any}           # the supertraits' instances, as expressions of the parameters
    operations::Vector{OperationDecl}
    fields::Vector{FieldDecl}
    equations::Vector{Pair{Symbol,Any}}  # a parameter => an expression of `Self`
    attribute::Symbol             # :none, or :dynamic for a trait that erases by default (traits §4.6)
    concrete::Vector{Pair{Symbol,Symbol}}  # a parameter or :Self => :enforce or :warn (traits §14)
end

"""
    contract(X) -> Contract or nothing

The contract of the trait `X`, from its TypeName's contract slot.
"""
function contract(@nospecialize(X))
    dt = Base.unwrap_unionall(X)
    dt isa DataType || return nothing
    tn = dt.name
    isdefined(tn, :contract) || return nothing
    c = getfield(tn, :contract)
    c isa Contract && return c
    c isa Core.SimpleVector && return _image_contract(tn, c)
    return nothing
end

# A set Base declares in its image (`Base.IntegerLike`, `Base.HasTLength`; traits §10.4, lowering §10) keeps its
# contract as data, in the layout `base/declared.jl` writes: `svec(:trait_contract, mod, params, bounds, inputs,
# supers, ops, fields, equations, attribute, concrete)`, each operation `svec(name, f, args, vararg, receiver, result,
# wherevars, hasdefault)` with `args` a `svec` of `svec(name, type)`. Read once per set into the library's `Contract`.
const _IMAGE_CONTRACTS = IdDict{Core.TypeName,Contract}()
const _IMAGE_CONTRACTS_LOCK = ReentrantLock()
function _image_contract(tn::Core.TypeName, c::Core.SimpleVector)
    (length(c) == 11 && c[1] === :trait_contract && ccall(:jl_is_open_set, Cint, (Any,), tn.wrapper) != 0) ||
        return nothing
    lock(_IMAGE_CONTRACTS_LOCK)
    try
        k = get(_IMAGE_CONTRACTS, tn, nothing)
        k === nothing || return k
        ops = OperationDecl[]
        for o in c[7]::Core.SimpleVector
            o = o::Core.SimpleVector
            args = Pair{Symbol,Any}[]
            for a in o[3]::Core.SimpleVector
                push!(args, (a::Core.SimpleVector)[1]::Symbol => a[2])
            end
            push!(ops, OperationDecl(o[1]::Symbol, o[2], args, o[4]::Bool, o[5]::Int, o[6], Any[(o[7]::Core.SimpleVector)...], o[8]::Bool))
        end
        fields = FieldDecl[FieldDecl((f::Core.SimpleVector)[1]::Symbol, f[2], f[3]::Bool) for f in c[8]::Core.SimpleVector]
        eqs = Pair{Symbol,Any}[(e::Core.SimpleVector)[1]::Symbol => e[2] for e in c[9]::Core.SimpleVector]
        conc = Pair{Symbol,Symbol}[(e::Core.SimpleVector)[1]::Symbol => e[2]::Symbol for e in c[11]::Core.SimpleVector]
        k = Contract(tn.wrapper, c[2]::Module, Symbol[(c[3]::Core.SimpleVector)...], Any[(c[4]::Core.SimpleVector)...],
                     Symbol[(c[5]::Core.SimpleVector)...], Any[(c[6]::Core.SimpleVector)...], ops, fields, eqs,
                     c[10]::Symbol, conc)
        _IMAGE_CONTRACTS[tn] = k
        return k
    finally
        unlock(_IMAGE_CONTRACTS_LOCK)
    end
end

# The type a signature's position is read at (traits §7.3). A `where` variable is read at its upper bound, and where the
# bound is a variable, at that one's, to the chain's end: `f(x::S) where {X<:Tr, S<:X}` is the signature `f(x::Tr)`. A
# lower bound asks nothing of a value: `f(x::S) where {T, S>:T}` is `f(x)`. Every reading of an argument's type, of a
# callee's type and of a type parameter in a signature goes through here; a type is its own upper bound.
function _upper(@nospecialize(p))
    while p isa TypeVar
        p = p.ub
    end
    return p
end

"the trait's bare type: `X` for `X{Int}`"
bare(@nospecialize(X)) = (Base.unwrap_unionall(X)::DataType).name.wrapper

# Evaluate a type expression of the contract with the parameters' values and `Self` bound. The
# forms contracts use (names, `X{…}`, calls such as `eltype(Self)`, `M.name`) are evaluated without
# `eval`: a membership checked while another package's image is built may not evaluate into the
# trait's module. Any other form falls back to `eval` there.
function _eval_in(c::Contract, @nospecialize(ex), env::AbstractDict{Symbol}, @nospecialize(self))
    v = _eval_pure(c.mod, ex, env, self)
    v isa _NotPure || return v
    binds = _runtime_site(_env_binds, env)::Vector{Any}    # a walk of the parameters' values: Base's iteration of a `Dict{Symbol,Any}` (W-167)
    self === nothing || push!(binds, Expr(:(=), :Self, QuoteNode(self)))
    return Core.eval(c.mod, Expr(:let, Expr(:block, binds...), ex))
end

struct _NotPure end
_env_binds(env) = Any[Expr(:(=), p, QuoteNode(v)) for (p, v) in env]

function _eval_pure(mod::Module, @nospecialize(ex), env::AbstractDict{Symbol}, @nospecialize(self))
    if ex isa Symbol
        ex === :Self && self !== nothing && return self
        haskey(env, ex) && return env[ex]
        return isdefined(mod, ex) ? getglobal(mod, ex) : _NotPure()
    elseif ex isa QuoteNode
        return ex.value
    elseif !(ex isa Expr)
        return ex
    elseif ex.head === :. && length(ex.args) == 2 && ex.args[2] isa QuoteNode
        m = _eval_pure(mod, ex.args[1], env, self)
        m isa _NotPure && return m
        return getproperty(m, ex.args[2].value)
    elseif ex.head === :curly || ex.head === :call
        args = Any[]
        for a in ex.args
            v = _eval_pure(mod, a, env, self)
            v isa _NotPure && return v
            push!(args, v)
        end
        return ex.head === :curly ? Core.apply_type(args...) : args[1](args[2:end]...)
    end
    return _NotPure()
end
