# Trait modules (traits §13; lowering §6).

"""
    @trait_module opts...

Before a module's first method: its methods are compiled by facts (`facts`), an unbounded method at a trait
argument is refused (`bounded`), a pirate is refused (`no_pirates`), and the functions the module neither
exports nor declares `public` take methods from it only (`owner_only`, traits §12.2), but for its traits' operations,
which members extend (`@owner_only op` closes one). All four are on unless
written otherwise (`@trait_module bounded = false`). No option decides how a trait argument is compiled: the
value's type does (traits §7.5, §13). The options are Julia's module options (compiler §2.1).

`surface = M` (off unless written): the module sees of Base, Core and the standard libraries only what the surface `M`
exports (`TraitBase`, traits §10.5), and the option binds those names in the module (`using M`); a name it uses outside
it is a fault at the module's end (`SurfaceError` in `@enforce_fully_typed`, a warning otherwise).

`check = bounds` (after `@enforce_fully_typed` or `@warn_not_fully_typed`): the mode is the bounds check's (`check_bounds`).
Where the library is compiled without that check, the module is a trait module like any other: the check that runs there
knows neither `@assume` nor what Base declares, and would refuse code that passes.
"""
macro trait_module(opts...)
    given = Dict{Symbol,Bool}()
    fully_typed = nothing
    surface = nothing
    by_bounds = false
    for o in opts
        if Meta.isexpr(o, :(=)) && o.args[1] === :surface
            surface = o.args[2]                # the fully typed surface the module sees (traits §13, §10.5)
            continue
        end
        if Meta.isexpr(o, :(=)) && o.args[1] === :fully_typed && o.args[2] isa QuoteNode
            fully_typed = o.args[2].value      # from @enforce_fully_typed or @warn_not_fully_typed (traits §14)
            continue
        end
        if Meta.isexpr(o, :(=)) && o.args[1] === :check
            o.args[2] === :bounds || error("@trait_module: the check to name is `check = bounds`; got $o")
            by_bounds = true
            continue
        end
        o isa Symbol && (o = Expr(:(=), o, true))        # `bounded` is `bounded = true` (traits §2)
        if Meta.isexpr(o, :(=)) && o.args[1] in (:dynamic, :first_seen)
            error("@trait_module: no option decides how a trait argument is compiled (traits §7.5, §13); got $o. ",
                  "The value's type decides: a library erases at its door, `f(m::Model) = _f(Dynamic{Model}(m))`; ",
                  "a trait whose methods erase every plain member declares `@default_dynamic`; ",
                  "a caller asks for code per type with `compiled_for(x)`")
        end
        (Meta.isexpr(o, :(=)) && o.args[1] isa Symbol && o.args[2] isa Bool &&
         o.args[1] in (:facts, :bounded, :no_pirates, :owner_only)) ||
            error("@trait_module: an option is facts, bounded, no_pirates or owner_only = true or false, or surface = M; got $o")
        given[o.args[1]] = o.args[2]
    end
    by_bounds && fully_typed === nothing && error("@trait_module check = bounds: write it after `@enforce_fully_typed` or `@warn_not_fully_typed`, whose check it names")
    by_bounds && !_BOUNDS_COMPILED && (fully_typed = nothing)
    # a fully typed module runs under `no_pirates` (the design of fully typed packages, rule 12): a pirate is refused,
    # not followed
    if fully_typed !== nothing && get(given, :no_pirates, true) == false
        msg = "@$(fully_typed === :enforce ? "enforce_fully_typed" : "warn_not_fully_typed") @trait_module: a fully typed " *
              "module runs under `no_pirates` (traits §14.2, rule 12): a pirate's method would change what its checked " *
              "code runs. Remove `no_pirates = false`"
        fully_typed === :enforce ? error(msg) : @warn(msg)
    end
    settings = Any[Expr(:(=), k, get(given, k, true)) for k in (:facts, :bounded, :no_pirates, :owner_only)]
    fully_typed === nothing || push!(settings, Expr(:(=), :fully_typed, fully_typed))
    opts_call = Expr(:macrocall, GlobalRef(Base.Experimental, Symbol("@compiler_options")), __source__, settings...)
    surface === nothing && return esc(opts_call)
    # the surface's names bound in the module, as `using M` would (traits §13): `TraitBase` or a path to it
    path = Any[]
    p = surface
    while Meta.isexpr(p, :.) && length(p.args) == 2 && p.args[2] isa QuoteNode
        pushfirst!(path, p.args[2].value)
        p = p.args[1]
    end
    p isa Symbol || error("@trait_module surface = $surface: the surface is a module's name or a path to it (`TraitBase`)")
    pushfirst!(path, p)
    use = Expr(:using, Expr(:., :., path...))
    return esc(Expr(:toplevel, opts_call, use, :($(GlobalRef(@__MODULE__, :_set_surface!))(@__MODULE__, $surface))))
end

# a trait argument's type, as the compiler reads it (compiler §6.3): a set, or an intersection of sets
_is_trait_arg(@nospecialize(t)) = ccall(:jl_is_trait_arg_type, Cint, (Any,), t) != 0

