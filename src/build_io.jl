# What a built program prints, and the lines it reads (traits §16; compiler §7.6): the replacements of Base's methods by which
# arrays, dictionaries, tuples and tables print, and `eachline` and `readlines` read, in a program built by `make_executable` or
# `make_library`. Included by `build_errors.jl` in the
# build, and read by the check after it. A session's methods are not touched.
#
# The rule: a property of an `IOContext` is read at the type of the default its reader gives. The dictionary of properties
# holds `Any`; a reader says with its default what it expects. The rest is what Base leaves to run time to spare a session's
# compiler: a build knows the types, and compiles the printing of each.

@eval Core begin
    # `:typeinfo => T`: a type is a value of one of four types, so the pair is one of four
    function Pair(a, b::Type)
        @inline
        b isa DataType && return Pair{typeof(a), DataType}(a, b)
        b isa UnionAll && return Pair{typeof(a), UnionAll}(a, b)
        b isa Union && return Pair{typeof(a), Union}(a, b)
        return Pair{typeof(a), typeof(Union{})}(a, b)
    end
end

@eval Base begin
    # ---- the properties of an `IOContext` ----
    # At a default `nothing` the reader expects anything, and gets it untyped. A value of another type than the default's is
    # an error that names the property: a session would go on with it
    get(io::IOContext, key, default) = _built_property(key, get(io.dict, key, default), default)
    _built_property(key, @nospecialize(v), ::Nothing) = v
    _built_property(key, @nospecialize(v), ::Type) = v isa Type ? v : _built_no_property(key, v, Type)
    _built_property(key, @nospecialize(v), ::T) where {T} = v isa T ? v : _built_no_property(key, v, T)
    @noinline function _built_no_property(key, @nospecialize(v), @nospecialize(T))
        io = IOBuffer()
        print(io, "the property "); _built_show(io, key); print(io, " of an IOContext is read as a "); _built_type(io, T)
        print(io, " in this program, and holds a "); _built_type(io, typeof(v))
        throw(ArgumentError(String(_unsafe_take!(io))))
    end
    # The same where only `IO` is known of the stream: Base's two operations there, by declared signatures (traits §10.4)
    _built_declared(f) = isdefined(typeof(f).name, :declared) ? getfield(typeof(f).name, :declared, :monotonic) : Core.svec()
    setfield!(typeof(haskey).name, :declared, Core.svec(_built_declared(haskey)..., Core.svec(Tuple{typeof(haskey),IO,Any}, Bool, nothing, Base, :build_io, 0)), :release)
    setfield!(typeof(get).name, :declared, Core.svec(_built_declared(get)..., Core.svec(Tuple{typeof(get),IO,Any,Type}, Type, nothing, Base, :build_io, 0),
        $(let T = TypeVar(:T, Union{Number,AbstractString,AbstractChar,Symbol,Module,Tuple,NamedTuple})
            Core.svec(UnionAll(T, Tuple{typeof(get),IO,Any,T}), T, nothing, Base, :build_io, 0)
        end)), :release)
    # `io` with `:typeinfo => T`
    _built_typeinfo(io::IO, @nospecialize(T::Type)) = IOContext(io, ImmutableDict{Symbol,Any}(ioproperties(io), :typeinfo, T))

    # ---- what a session hides from its compiler ----
    # Printing hides an array's type (`inferencebarrier(X)`): the functions below pass it as it is. (Not `inferencebarrier`
    # itself: Base's `collect` asks inference with it for the type of an iterator's elements.)
    # Base compiles these once for every array; a build compiles each at its array's type
    setfield!(only(methods(_print_matrix)), :nospecialize, Int32(0))
    setfield!(which(print_matrix_row, Tuple{IO,AbstractVecOrMat,Vector,Int,AbstractVector,String,Int}), :nospecialize, Int32(0))
    setfield!(only(methods(_show_nd)), :nospecialize, Int32(0))
    setfield!(which(alignment, Tuple{IO,AbstractVecOrMat,UnitRange{Int},UnitRange{Int},Int,Int,Int,Int}), :nospecialize, Int32(0))
    setfield!(which(_show_nonempty, Tuple{IO,AbstractMatrix,String,Bool,Tuple{OneTo{Int},OneTo{Int}}}), :nospecialize, Int32(0))
    # (Dates adds methods; the latest world is the build's)
    _typeinfo_implicit(::Type{T}) where {T} = typeinfo_implicit(T)::Bool
    function typeinfo_implicit(::Type{T}) where {T}
        if T === Float64 || T === Int || T === Char || T === String || T === Symbol || issingletontype(T)
            return true
        end
        isconcretetype(T) || return false
        T <: Array && return _typeinfo_implicit(eltype(T))
        (T <: Tuple || T <: NamedTuple || T <: Pair) && return _built_implicit(T)
        T <: AbstractDict && return _typeinfo_implicit(keytype(T)) && _typeinfo_implicit(valtype(T))
        return false
    end
    @generated function _built_implicit(::Type{T}) where {T}
        ex = true
        for k in fieldcount(T):-1:1
            ex = :(_typeinfo_implicit($(fieldtype(T, k))) && $ex)
        end
        return ex
    end
    # a MIME type named by its text, as a matrix's cells are asked for
    show(io::IO, m::AbstractString, x) = m === "text/plain" ? show(io, MIME"text/plain"(), x) : show(io, MIME(m), x)
    # (a string with annotations prints its text)
    _join_preserve_annotations(iterator, args...) = sprint(join, iterator, args...)

    function textwidth(I::ANSIIterator)
        w = 0
        for (_, c) in I
            c isa ANSIDelimiter || (w += textwidth(c))
        end
        return w
    end

    # ---- a type that the context already prints ----
    # the element type of the array, dictionary or set type `T`, read from the type itself, which a call cannot take apart
    # when it is known only as the program runs; `nothing` where it has none
    function _built_eltype(@nospecialize(T::Type))
        T === Union{} && return nothing
        if T isa Union
            a = _built_eltype(T.a)
            return a === nothing || !(a === _built_eltype(T.b)) ? nothing : a
        end
        x = unwrap_unionall(T)
        while x isa DataType && x !== Any
            n = x.name
            if n === AbstractArray.body.body.name || n === AbstractSet.body.name
                E = x.parameters[1]
                return E isa Type && !has_free_typevars(E) ? E : nothing
            elseif n === AbstractDict.body.body.name
                K, V = x.parameters[1], x.parameters[2]
                return K isa Type && V isa Type && !has_free_typevars(K) && !has_free_typevars(V) ? Pair{K,V} : nothing
            end
            x = x.super
        end
        return nothing
    end
    function typeinfo_prefix(io::IO, X)
        info = io_typeinfo(io)
        known = _built_eltype(X isa info ? info : Any)
        E = eltype(X)
        same = known isa Type && known == E
        if X isa AbstractDict
            same && return _built_type_name(X), false
            !isempty(X) && _typeinfo_implicit(keytype(X)) && _typeinfo_implicit(valtype(X)) && return _built_type_name(X), true
            return _built_type_string(io, typeof(X)), false
        end
        same && return "", false
        !isempty(X) && _typeinfo_implicit(E) && return "", true
        return _built_type_string(io, E), false
    end
    # the type of field `k` that the context's type says of `t`, a tuple, named tuple or pair within it
    function _built_fieldtype(@nospecialize(info::Type), k::Int)
        F = fieldtype(info, k)
        return F isa Type ? F : Any
    end
    # (two types as a tuple: a `Pair` of two would be one of sixteen)
    function gettypeinfos(io::IO, p::Pair)
        info = io_typeinfo(io)
        return p isa info && info <: Pair ? (_built_fieldtype(info, 1), _built_fieldtype(info, 2)) : (Any, Any)
    end

    # ---- a type's name ----
    # The text of a type known when the program is built is made then, by the session's own printer: Base's methods in the
    # world before the build replaced any (`closed_verify_world!`: the build's script says it, trimmed or not). The text of
    # another is made as the program runs (`_built_type`)
    _built_known(@nospecialize(x)) = x isa DataType && x.name === Type.body.name && !(x.parameters[1] isa TypeVar) ? x.parameters[1] : nothing
    function _built_session(f, @nospecialize(args...); context...)
        w = ccall(:jl_generating_output, Cint, ()) != 0 ? Compiler.closed_build_state().mode.verify_world : get_world_counter()
        # (`_call_in_world` keeps a generator in its own world)
        return Core._call_in_world_total(w, Core.kwcall, (; context = (context...,)), sprint, f, args...)::String
    end
    # an expression for the text of `f(io, args...)`, where `compact` says what the stream's `:compact` is: 0 unset, 1 `false`, 2 `true`
    function _built_texts(f, @nospecialize(args...); context...)
        a, b, c = _built_session(f, args...; context...), _built_session(f, args...; compact = false, context...), _built_session(f, args...; compact = true, context...)
        return a == b == c ? a : :(compact == 0 ? $a : compact == 1 ? $b : $c)
    end
    _built_compact(io::IO) = haskey(io, :compact) ? (get(io, :compact, false) ? 2 : 1) : 0
    # (inlined, for a type passed to a function that is not is known there as a `DataType`)
    @inline print(io::IO, x::Type) = show(io, x)
    @inline show(io::IO, x::Type) = (_built_type_text(io, _built_compact(io), x); nothing)
    @inline show(io::IO, ::MIME"text/plain", x::Type) = (_built_type_plain(io, _built_compact(io), x); nothing)
    @inline _built_type_string(io::IO, x::Type) = _built_type_string(_built_compact(io), x)
    function _built_type_text(io::IO, compact::Int, x::Type)
        if @generated
            T = _built_known(x)
            return T === nothing ? :(_built_type(io, x)) : :(print(io, $(_built_texts(show, T))))
        else
            _built_type(io, x)
        end
    end
    function _built_type_string(compact::Int, x::Type)
        if @generated
            T = _built_known(x)
            return T === nothing ? :(sprint(_built_type, x)) : _built_texts(show, T)
        else
            sprint(_built_type, x)
        end
    end
    # as a prompt shows a type: what its short name stands for, a function's name, an enum's values
    function _built_type_plain(io::IO, compact::Int, x::Type)
        if @generated
            T = _built_known(x)
            T === nothing && return :(_built_type(io, x))
            a, b = _built_texts(show, MIME"text/plain"(), T), _built_texts(show, MIME"text/plain"(), T; color = true)
            return a == b ? :(print(io, $a)) : :(print(io, get(io, :color, false) ? $b : $a))
        else
            _built_type(io, x)
        end
    end
    # a function is a type's one value: its name is known with the type. (A closure that holds something shows it)
    function show(io::IO, f::Function)
        if @generated
            issingletontype(f) || return :(show_default(io, f))
            return :(compact = _built_compact(io); print(io, $(_built_texts(show, f.instance))); nothing)
        else
            _built_function(io, f)
        end
    end
    show(io::IO, ::MIME"text/plain", f::Function) = show(io, f)     # (not how many methods it has: a program has those it calls)
    # the name of a value's type, without its parameters
    @generated _built_type_name(x) = _built_session(show_type_name, x.name)

    # ---- the parts of a tuple, a named tuple and a struct, each at its own type ----
    # An element or a field of unknown type prints by the errors' printer (`_built_show`): Base's plain types as in a
    # session, any other by its type's name
    _built_open(::Type{E}) where {E} = E === Any || (isabstracttype(E) && E <: Number)
    _built_part(io::IO, ::Type{E}, x) where {E} = _built_open(E) ? _built_show(io, x) : show(io, x)
    function show(io::IO, t::Tuple)
        print(io, '(')
        show_circular(io, t) || _built_parts(IOContext(io, :SHOWN_SET => t), io_typeinfo(io), t)
        print(io, ')')
        return nothing
    end
    @generated function _built_parts(io::IO, info::Type, t::Tuple)
        n = fieldcount(t)
        ex = Expr(:block, :(within = t isa info && info <: Tuple))
        for k in 1:n
            push!(ex.args, :(show(_built_typeinfo(io, within ? _built_fieldtype(info, $k) : info), getfield(t, $k))))
            k < n ? push!(ex.args, :(print(io, ", "))) : n == 1 && push!(ex.args, :(print(io, ',')))
        end
        push!(ex.args, nothing)
        return ex
    end
    @generated function show(io::IO, t::NamedTuple)
        n = fieldcount(t)
        n == 0 && return :(print(io, "NamedTuple()"))
        ex = Expr(:block)
        for k in 1:n
            isconcretetype(fieldtype(t, k)) ||
                push!(ex.args, :(typeof(getfield(t, $k)) === $(fieldtype(t, k)) || return _built_typed(io, t)))
        end
        push!(ex.args, :(info = io_typeinfo(io)), :(within = t isa info && info <: NamedTuple), :(print(io, '(')))
        for k in 1:n
            push!(ex.args, :(print(io, $(sprint(show_sym, fieldname(t, k)) * " = "))),
                  :(_built_part(_built_typeinfo(io, within ? _built_fieldtype(info, $k) : Any), $(fieldtype(t, k)), getfield(t, $k))))
            k < n ? push!(ex.args, :(print(io, ", "))) : n == 1 && push!(ex.args, :(print(io, ',')))
        end
        push!(ex.args, :(print(io, ')')), nothing)
        return ex
    end
    # a named tuple whose fields are declared wider than their values are
    function _built_typed(io::IO, t::NamedTuple)
        show(io, typeof(t)); print(io, '(')
        _built_wide(io, t)
        print(io, ')')
        return nothing
    end
    @generated function _built_wide(io::IO, t)
        n = fieldcount(t)
        ex = Expr(:block, :(print(io, '(')))
        for k in 1:n
            push!(ex.args, :(_built_part(io, $(fieldtype(t, k)), getfield(t, $k))))
            k < n ? push!(ex.args, :(print(io, ", "))) : n == 1 && push!(ex.args, :(print(io, ',')))
        end
        push!(ex.args, :(print(io, ')')), nothing)
        return ex
    end
    @generated function _show_fields_typed(io::IO, recur_io::IO, x)
        n = fieldcount(x)
        ex = Expr(:block)
        for i in 1:n
            push!(ex.args, :(isdefined(x, $i) ? _built_part(recur_io, $(fieldtype(x, i)), getfield(x, $i)) : print(io, undef_ref_str)))
            i < n && push!(ex.args, :(print(io, ", ")))
        end
        push!(ex.args, nothing)
        return ex
    end

    # ---- the elements of an array and what iterates ----
    function show_delim_array(io::IO, itr::Union{AbstractArray,SimpleVector}, op, delim, cl, delim_one,
                              i1 = first(LinearIndices(itr)), l = last(LinearIndices(itr)))
        print(io, op)
        if !show_circular(io, itr)
            recur_io = IOContext(io, :SHOWN_SET => itr)
            for i in i1:l
                i > i1 && (print(io, delim); print(io, ' '))
                isassigned(itr, i) ? _built_part(recur_io, eltype(itr), itr[i]) : print(io, undef_ref_str)
            end
            delim_one && i1 == l && print(io, delim)
        end
        print(io, cl)
    end
    function show_delim_array(io::IO, itr, op, delim, cl, delim_one, i1 = 1, n = typemax(Int))
        print(io, op)
        if !show_circular(io, itr)
            recur_io = _built_typeinfo(IOContext(io, :SHOWN_SET => itr), io_typeinfo(io))
            k = shown = 0
            for x in itr
                k += 1
                k < i1 && continue
                k > n && break
                shown > 0 && (print(io, delim); print(io, ' '))
                _built_part(recur_io, eltype(itr), x)
                shown += 1
            end
            delim_one && shown == 1 && print(io, delim)
        end
        print(io, cl)
    end
    # an array of unknown elements is one of boxes that print by the errors' printer
    struct _BuiltOpen
        x::Any
    end
    struct _BuiltOpenArray{N,A} <: AbstractArray{_BuiltOpen,N}
        a::A
    end
    size(a::_BuiltOpenArray) = size(a.a)
    axes(a::_BuiltOpenArray) = axes(a.a)
    isassigned(a::_BuiltOpenArray, i::Int...) = isassigned(a.a, i...)
    getindex(a::_BuiltOpenArray, i::Int...) = _BuiltOpen(a.a[i...])
    show(io::IO, o::_BuiltOpen) = _built_show(io, o.x)
    show(io::IO, ::MIME"text/plain", o::_BuiltOpen) = (x = o.x; x isa Char ? show(io, MIME"text/plain"(), x) : _built_show(io, x))
    function alignment(io::IO, o::_BuiltOpen)
        s = sprint(_built_show, o.x; context = io)
        w = textwidth(s)
        x = o.x
        x isa Number || return (0, w)
        x isa Integer && return (w, 0)
        k = findfirst(c -> c in ".eEfF", s)
        return k === nothing ? (w, 0) : (k - 1, w - k + 1)
    end
    _built_opened(X::AbstractArray) = _built_open(eltype(X)) ? _BuiltOpenArray{ndims(X),typeof(X)}(X) : X
    print_matrix(io::IO, X::AbstractVecOrMat, pre::AbstractString = " ", sep::AbstractString = "  ", post::AbstractString = "",
                 hdots::AbstractString = "  \u2026  ", vdots::AbstractString = "\u22ee", ddots::AbstractString = "  \u22f1  ",
                 hmod::Integer = 5, vmod::Integer = 5) =
        _print_matrix(io, _built_opened(X), pre, sep, post, hdots, vdots, ddots, hmod, vmod, unitrange(axes(X, 1)), unitrange(axes(X, 2)))
    show_nd(io::IO, a::AbstractArray, print_matrix::Function, show_full::Bool) = _show_nd(io, a, print_matrix, show_full, map(unitrange, axes(a)))
    _show_nonempty(io::IO, X::AbstractMatrix, prefix::String) = _show_nonempty(io, _built_opened(X), prefix, false, axes(X))
    function _show_nonempty(io::IO, X::AbstractArray, prefix::String)
        print(io, prefix)
        show_nd(io, _built_opened(X), (io, slice) -> _show_nonempty(io, slice, prefix, true, axes(slice)), false)
    end
    # a pair, and a dictionary with a line for each pair
    function show(io::IO, p::Pair{K,V}) where {K,V}
        isdelimited(io, p) && return show_pairtyped(io, p)
        a, b = gettypeinfos(io, p)
        _built_side(_built_typeinfo(io, a), K, p.first)
        print(io, get(io, :compact, false) ? "=>" : " => ")
        _built_side(_built_typeinfo(io, b), V, p.second)
        return nothing
    end
    function _built_side(io::IO, ::Type{E}, x) where {E}
        _built_open(E) && return _built_show(io, x)
        isdelimited(io, x) || print(io, '(')
        show(io, x)
        isdelimited(io, x) || print(io, ')')
        return nothing
    end
    show_pairtyped(io::IO, p::Pair{K,V}) where {K,V} = (show(io, typeof(p)); _built_wide(io, p))
    struct _BuiltOpenDict{K,V,D} <: AbstractDict{K,V}
        d::D
    end
    length(d::_BuiltOpenDict) = length(d.d)
    summary(io::IO, d::_BuiltOpenDict) = summary(io, d.d)
    function iterate(d::_BuiltOpenDict{K,V}, st...) where {K,V}
        y = iterate(d.d, st...)
        y === nothing && return nothing
        k, v = y[1]
        return Pair{K,V}(K === _BuiltOpen ? _BuiltOpen(k) : k, V === _BuiltOpen ? _BuiltOpen(v) : v), y[2]
    end
    _built_openness(::Type{E}) where {E} = _built_open(E) ? _BuiltOpen : E
    function _built_open_dict(io::IO, t::AbstractDict{K,V}) where {K,V}
        isempty(t) && return show(io, t)
        return show(io, MIME"text/plain"(), _BuiltOpenDict{_built_openness(K),_built_openness(V),typeof(t)}(t))
    end
    show(io::IO, ::MIME"text/plain", t::AbstractDict{K,Any}) where {K} = _built_open_dict(io, t)
    show(io::IO, ::MIME"text/plain", t::AbstractDict{Any,Any}) = _built_open_dict(io, t)

    function join(io::IO, iterator, delim, last)
        n = 0
        local prev
        for item in iterator
            if n > 0
                n > 1 && print(io, delim)
                _built_print_part(io, eltype(iterator), prev)
            end
            prev = item
            n += 1
        end
        n == 0 && return nothing
        n > 1 && print(io, last)
        _built_print_part(io, eltype(iterator), prev)
        return nothing
    end
    function join(io::IO, iterator, delim = "")
        first = true
        for item in iterator
            first ? (first = false) : print(io, delim)
            _built_print_part(io, eltype(iterator), item)
        end
        return nothing
    end
    # a tuple's elements, each at its own type where they share none
    join(io::IO, t::Tuple, delim, last) = eltype(t) === Any ? _built_join(io, t, delim, last) :
        invoke(join, Tuple{IO,Any,Any,Any}, io, t, delim, last)
    @generated function _built_join(io::IO, t::Tuple, delim, last)
        n = fieldcount(t)
        ex = Expr(:block)
        for k in 1:n
            k > 1 && push!(ex.args, :(print(io, $(k < n ? :delim : :last))))
            push!(ex.args, :(_built_print_part(io, $(fieldtype(t, k)), getfield(t, $k))))
        end
        push!(ex.args, nothing)
        return ex
    end
    join(io::IO, t::Tuple, delim = "") = join(io, t, delim, delim)
    join(io::IO, t::NamedTuple, delim, last) = join(io, values(t), delim, last)
    join(io::IO, t::NamedTuple, delim = "") = join(io, values(t), delim, delim)
    _built_print_part(io::IO, ::Type{E}, x) where {E} = _built_open(E) ? _built_print(io, x) : print(io, x)

    # ---- the lines of a file ----
    # `EachLine` keeps what to do at its end in a field typed `Function`, a call nobody can follow. Base stores one of two
    # there: nothing to do, or the file it opened to close. A build stores a mark for each, and reads the field as a callable
    # that knows its stream; a function of the program's own goes with the stream, whose type the `EachLine` says.
    _built_keep() = nothing
    _built_close() = nothing
    struct _BuiltDone{S}
        stream::S
        close::Bool
    end
    (d::_BuiltDone)() = d.close ? close(d.stream) : nothing
    struct _BuiltEnds{S<:IO,F} <: IO
        stream::S
        ondone::F
    end
    _built_done(s::IO, @nospecialize(mark)) = _BuiltDone(s, mark === _built_close)
    _built_done(s::_BuiltEnds, @nospecialize(mark)) = s.ondone
    _built_stream(s::IO) = s
    _built_stream(s::_BuiltEnds) = s.stream
    getproperty(x::EachLine, f::Symbol) = f === :ondone ? _built_done(getfield(x, :stream), getfield(x, :ondone)) :
        f === :stream ? _built_stream(getfield(x, :stream)) : getfield(x, f)
    EachLine(stream::IO = stdin; ondone::F = _built_keep, keep::Bool = false) where {F<:Function} =
        ondone isa Union{typeof(_built_keep),typeof(_built_close)} ? _built_lines(stream, ondone, keep) :
        _built_lines(_BuiltEnds(stream, ondone), _built_keep, keep)
    _built_lines(stream::IO, mark::Function, keep::Bool) = $(Expr(:new, :(EachLine{typeof(stream)}), :stream, :mark, :keep))
    eachline(filename::AbstractString; keep::Bool = false) = EachLine(open(filename); ondone = _built_close, keep)
end

@eval Base.Enums begin
    # (its method would be asked for every type a program shows)
    @inline Base.show(io::IO, ::MIME"text/plain", t::Type{<:Enum}) = (Base._built_type_plain(io, Base._built_compact(io), t); nothing)
end
