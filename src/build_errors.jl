# A built program's errors and logging (traits §16; compiler §7.6). The replacements of Base's methods that a program built by
# `make_executable` or `make_library` has beside those of Julia's build script: `showerror` of Base's own errors, the text of
# a message built late, and `@error`, `@warn` and `@info`. The build's driver loads this file (`Base.Compiler.trim_errors!`),
# and the check that answers for the build reads it into its overlay (buildbase.jl). A session's methods are not touched, nor
# a `--trim` build that does not ask.
#
# Base's errors keep values in fields typed `Any` (`KeyError.key`, `DomainError.val`), and their text is a session's: it asks
# methods the build does not have. Here such a value prints by tests of its type, once for every type: what a session prints
# for Base's plain types, and `Name(…)`, never its fields, for any other.

@eval Base begin
    # a type's name as a session writes it: `Vector{Int64}`, not `Array{Int64, 1}`
    # (this printer and `_built_show` print their parts to a stream that says what it shows: they start with one, or their
    # recursion is at another stream's type than its start and inference limits it, compiler §7.6)
    _built_type(io::IO, @nospecialize(T)) = _built_type(IOContext(io), T)
    function _built_type(io::IOContext, @nospecialize(T))
        if T isa DataType
            ps = T.parameters
            n = length(ps)
            name = T.name
            if n == 2 && (ps[2] === 1 || ps[2] === 2) && (name === Array.body.body.name || name === AbstractArray.body.body.name)
                name === Array.body.body.name || print(io, "Abstract")
                print(io, ps[2] === 1 ? "Vector" : "Matrix")
                ps[1] isa TypeVar && return nothing
                print(io, '{'); _built_type(io, ps[1]); print(io, '}')
            elseif T === BitVector || T === BitMatrix
                print(io, T === BitVector ? "BitVector" : "BitMatrix")
            elseif T === ComplexF64 || T === ComplexF32
                print(io, T === ComplexF64 ? "ComplexF64" : "ComplexF32")
            elseif name === NamedTuple.body.body.name && n == 2 && ps[1] isa Tuple && ps[2] isa DataType
                print(io, "@NamedTuple{")
                fs = (ps[2]::DataType).parameters
                for i in 1:length(fs)
                    i > 1 && print(io, ", ")
                    print(io, getfield(ps[1]::Tuple, i)::Symbol)
                    fs[i] === Any || (print(io, "::"); _built_type(io, fs[i]))
                end
                print(io, '}')
            elseif T <: Function && isdefined(T.name, :singletonname) && T.name.singletonname !== T.name.name && n == 0
                print(io, "typeof("); print(io, T.name.singletonname::Symbol); print(io, ')')
            else
                print(io, T.name.name::Symbol)
                (n == 0 || T === T.name.wrapper) && return nothing
                print(io, '{')
                for i in 1:n
                    i > 1 && print(io, ", ")
                    _built_type(io, ps[i])
                end
                print(io, '}')
            end
        elseif T isa Union
            print(io, "Union{")
            _built_type(io, T.a)
            b = T.b
            while b isa Union
                print(io, ", "); _built_type(io, b.a)
                b = b.b
            end
            print(io, ", "); _built_type(io, b); print(io, '}')
        elseif T isa UnionAll
            if T === Array.body
                print(io, "Array")
            else
                _built_type(io, T.body)
            end
        elseif T isa TypeVar
            print(io, T.name)
        elseif T isa Core.TypeofVararg
            print(io, "Vararg{")
            isdefined(T, :T) ? _built_type(io, T.T) : print(io, "Any")
            isdefined(T, :N) && (print(io, ", "); _built_type(io, T.N))
            print(io, '}')
        else
            _built_show(io, T)
        end
        return nothing
    end

    # whether `x` is a number of Base's own, printed: one test and one call per type
    function _built_number(io::IO, @nospecialize(x))
        if x isa Int; show(io, x)
        elseif x isa Float64; show(io, x)
        elseif x isa Bool; print(io, x ? "true" : "false")
        elseif x isa Union{Int8,Int16,Int32}; show(io, (x % Int)::Int)
        elseif x isa UInt8; show(io, x)
        elseif x isa UInt16; show(io, x)
        elseif x isa UInt32; show(io, x)
        elseif x isa UInt64; show(io, x)
        elseif x isa Float32; _built_float(io, x)
        elseif x isa Int128; show(io, x)
        elseif x isa UInt128; show(io, x)
        elseif x isa Float16; _built_float(io, x)
        else; return false
        end
        return true
    end

    # a `Float32` or `Float16`: the shortest decimal that reads back as it, found with the `Float64` printer every program
    # has. `typed`: as `show` writes it, with its type; not in a compact text, nor printed
    function _built_float(io::IO, v::Union{Float32,Float16}, printed::Bool = false)
        compact = get(io, :compact, false)::Bool
        typed = !printed && !compact
        x = y = Float64(v)
        if isfinite(x) && x != 0.0
            m = 1.0                                 # a power of ten: `m * |x|` in 1 to 10
            while abs(x) * m < 1.0; m *= 10.0; end
            while abs(x) * m >= 10.0; m /= 10.0; end
            for _ in 1:(compact ? 6 : v isa Float32 ? 9 : 5)
                y = round(x * m) / m
                (v isa Float32 ? Float64(Float32(y)) : Float64(Float16(y))) == x && break
                m *= 10.0
            end
        end
        s = string(y)
        if v isa Float16
            typed ? (print(io, "Float16("); print(io, s); print(io, ')')) : print(io, s)
        elseif !isfinite(x)
            print(io, s); typed && print(io, "32")
        else
            k = 0
            for i in 1:ncodeunits(s); codeunit(s, i) === UInt8('e') && (k = i); end
            if k == 0 || printed
                print(io, s); k == 0 && typed && print(io, "f0")
            else
                print(io, unsafe_string(pointer(s), k - 1)); print(io, 'f'); print(io, unsafe_string(pointer(s) + k, ncodeunits(s) - k))
            end
        end
        return nothing
    end

    # as `show` for a value whose type the build may not know
    _built_show(io::IO, @nospecialize(x)) = _built_show(IOContext(io), x)
    function _built_show(io::IOContext, @nospecialize(x))
        if x isa String; show(io, x)
        elseif x isa Symbol; show(io, x)
        elseif x isa Char; show(io, x)
        elseif _built_number(io, x)
        elseif x === nothing; print(io, "nothing")
        elseif x isa Missing; print(io, "missing")
        elseif x isa Type; _built_type(io, x)
        elseif x isa Module; print(io, nameof(x))
        elseif x isa Function; _built_function(io, x)
        elseif x isa AbstractString; show(io, String(x)::String)
        elseif x isa Tuple
            print(io, '(')
            n = nfields(x)
            for i in 1:n
                i > 1 && print(io, ", ")
                _built_show(io, getfield(x, i))
            end
            print(io, n == 1 ? ",)" : ")")
        elseif x isa Vector{Int}; _built_vector(io, isempty(x) ? "Int64[" : "[", x)
        elseif x isa Vector{Float64}; _built_vector(io, isempty(x) ? "Float64[" : "[", x)
        elseif x isa Vector{String}; _built_vector(io, isempty(x) ? "String[" : "[", x)
        elseif x isa Vector{Any}
            print(io, "Any[")
            show_circular(io, x) ? print(io, ']') : _built_vector(IOContext(io, :SHOWN_SET => x), "", x)
        elseif x isa UnitRange{Int}; show(io, first(x)); print(io, ':'); show(io, last(x))
        elseif x isa OneTo{Int}; print(io, "Base.OneTo("); show(io, last(x)); print(io, ')')
        else
            _built_type(io, typeof(x)); print(io, "(…)")
        end
        return nothing
    end
    function _built_vector(io::IO, open::String, x::Vector{T}) where {T}
        n = length(x)
        some = n > 20 && get(io, :limit, !haskey(io, :SHOWN_SET))::Bool     # an error's text is short; a value's where asked
        print(io, open)
        for i in 1:n
            if some && i == 11
                print(io, "  …  ")
            elseif !some || i < 11 || i > n - 10
                i > 1 && !(some && i == n - 9) && print(io, ", ")
                T === Any ? (isassigned(x, i) ? _built_show(io, x[i]) : print(io, "#undef")) : show(io, x[i])
            end
        end
        print(io, ']')
        return nothing
    end
    # as `print`
    function _built_print(io::IO, @nospecialize(x))
        if x isa String; print(io, x)
        elseif x isa Symbol; print(io, x)
        elseif x isa Char; print(io, x)
        elseif x isa Union{UInt8,UInt16,UInt32,UInt64}; print(io, string(UInt64(x)))
        elseif x isa Union{Float32,Float16}; _built_float(io, x, true)
        elseif x isa AbstractString; print(io, String(x)::String)
        elseif x isa Exception; showerror(io, x)
        else; _built_show(io, x)
        end
        return nothing
    end
    # as `summary`: "3-element Vector{Int64}"
    function _built_summary(io::IO, @nospecialize(x))
        if x isa Array
            d = getfield(x, :size)::Tuple{Vararg{Int}}
            if nfields(d) == 1
                print(io, getfield(d, 1)::Int); print(io, "-element ")
            else
                nfields(d) == 0 && print(io, "0-dimensional")
                for i in 1:nfields(d)
                    i > 1 && print(io, '×')
                    print(io, getfield(d, i)::Int)
                end
                print(io, ' ')
            end
        elseif x isa GenericMemory
            print(io, getfield(x, :length)::Int); print(io, "-element ")
        elseif x isa UnitRange{Int}
            print(io, length(x)); print(io, "-element ")
        elseif x isa OneTo{Int}
            print(io, length(x)); print(io, "-element ")
        elseif x isa String
            print(io, ncodeunits(x)); print(io, "-codeunit ")
        end
        _built_type(io, typeof(x))
        return nothing
    end

    # ---- the text of a message built late: its parts, printed when it is read ----
    function String(l::LazyString)
        old = @atomic :acquire l.str
        old === nothing || return old
        io = IOBuffer()
        ps = l.parts
        for i in 1:nfields(ps)
            _built_print(io, getfield(ps, i))
        end
        str = String(_unsafe_take!(io))
        @atomic :release l.str = str
        return str
    end

    # a string with annotations prints its text: its styles are a terminal's, printed by code loaded late (`StyledStrings`)
    write(io::IO, s::Union{<:AnnotatedString, SubString{<:AnnotatedString}}) = write(io, String(s))
    write(io::IO, c::AnnotatedChar) = write(io, c.char)
    write(io::IO, aio::AnnotatedIOBuffer) = write(io, aio.io)
    print(io::IO, s::Union{<:AnnotatedString, SubString{<:AnnotatedString}}) = (write(io, String(s)); nothing)
    print(io::IO, s::AnnotatedChar) = (write(io, s.char); nothing)

    # ---- `showerror` of Base's errors ----
    # a value that is no error, raised; and an error with no `showerror` of its own
    showerror(io::IO, @nospecialize(ex)) = ex isa Exception ? show(io, ex) : _built_show(io, ex)
    # hints are functions registered for a session, called with values of any type
    # (a binary prints an error without them)
    showerror(io::IO, ex, bt; backtrace = true) = showerror(io, ex)
    function showerror(io::IO, ex::BoundsError)
        print(io, "BoundsError")
        isdefined(ex, :a) || return nothing
        print(io, ": attempt to access ")
        _built_summary(io, ex.a)
        isdefined(ex, :i) || return nothing
        print(io, " at index [")
        i = ex.i
        if i isa Tuple
            for k in 1:nfields(i)
                k > 1 && print(io, ", ")
                j = getfield(i, k)
                j isa Colon ? print(io, ':') : _built_show(io, j)
            end
        else
            _built_show(io, i)
        end
        print(io, ']')
        return nothing
    end
    function showerror(io::IO, ex::TypeError)
        print(io, "TypeError: ")
        got = ex.got
        if ex.expected === Bool
            print(io, "non-boolean ("); _built_type(io, typeof(got)); print(io, ") used in boolean context")
            return nothing
        elseif ex.func === Symbol("dict key")
            _built_show(io, got); print(io, " is not a valid key for type "); _built_type(io, ex.expected)
            return nothing
        end
        ctx = ex.context
        if ex.func === Symbol("keyword argument")
            print(io, "in keyword argument "); _built_print(io, ctx)
        elseif ex.func === :declared
            print(io, "in the declared result: "); _built_print(io, ctx)
        else
            print(io, "in "); print(io, ex.func)
            if ctx isa Core.GlobalRef
                print(io, " of global binding `"); print(io, nameof(ctx.mod)); print(io, '.'); print(io, ctx.name); print(io, '`')
            elseif !(ctx isa String && isempty(ctx))
                print(io, ", in "); _built_print(io, ctx)
            end
        end
        print(io, ", expected "); _built_type(io, ex.expected); print(io, ", got ")
        if got isa Type
            print(io, "Type{"); _built_type(io, got); print(io, '}')
        else
            print(io, "a value of type "); _built_type(io, typeof(got))
        end
        return nothing
    end
    function showerror(io::IO, ex::DomainError)
        print(io, "DomainError with "); _built_print(io, ex.val)
        isdefined(ex, :msg) && (print(io, ":\n"); print(io, ex.msg))
        return nothing
    end
    function showerror(io::IO, ex::SystemError)
        print(io, "SystemError")
        ex.extrainfo === nothing || (print(io, " (with "); _built_print(io, ex.extrainfo); print(io, ')'))
        print(io, ": "); print(io, ex.prefix); print(io, ": "); print(io, Libc.strerror(ex.errnum))
        return nothing
    end
    function showerror(io::IO, ex::KeyError)
        print(io, "KeyError: key "); _built_show(io, ex.key); print(io, " not found")
        return nothing
    end
    function showerror(io::IO, ex::InexactError)
        print(io, "InexactError: "); print(io, ex.func); print(io, '(')
        as = ex.args
        for k in 1:nfields(as)
            a = getfield(as, k)
            k == 1 && a isa DataType && a.name.name === ex.func && continue
            _built_show(io, a)
            k < nfields(as) && print(io, ", ")
        end
        print(io, ')')
        return nothing
    end
    function showerror(io::IO, ex::UndefVarError)
        print(io, "UndefVarError: `"); print(io, ex.var); print(io, "` not defined")
        isdefined(ex, :scope) || return nothing
        s = ex.scope
        if s isa Module
            print(io, " in `"); print(io, nameof(s)); print(io, '`')
        elseif s === :static_parameter
            print(io, " in static parameter matching")
        else
            print(io, " in "); _built_print(io, s); print(io, " scope")
        end
        return nothing
    end
    function showerror(io::IO, ex::FieldError)
        T = ex.type
        print(io, "FieldError: type "); print(io, T.name.name::Symbol); print(io, " has no field `"); print(io, ex.field); print(io, '`')
        ns = (getfield(T, :name)::Core.TypeName).names
        for k in 1:length(ns)
            print(io, k == 1 ? ", available fields: `" : ", `"); _built_print(io, ns[k]); print(io, '`')
        end
        return nothing
    end
    function showerror(io::IO, ex::CanonicalIndexError)
        print(io, "CanonicalIndexError: "); print(io, ex.func); print(io, " not defined for "); _built_print(io, ex.type)
        return nothing
    end
    function showerror(io::IO, ex::MethodError)
        print(io, "MethodError: no method matching ")
        f, as = ex.f, ex.args
        k0 = 1
        if f === Core.kwcall && as isa Tuple && nfields(as) >= 2
            f = getfield(as, 2)
            k0 = 3
        end
        if f isa Type
            _built_type(io, f)
        elseif f isa Function
            _built_function(io, f)
        else
            print(io, "(::"); _built_type(io, typeof(f)); print(io, ')')
        end
        print(io, '(')
        if as isa Tuple
            for k in k0:nfields(as)
                k > k0 && print(io, ", ")
                a = getfield(as, k)
                print(io, "::")
                a isa Type ? (print(io, "Type{"); _built_type(io, a); print(io, '}')) : _built_type(io, typeof(a))
            end
            if k0 == 3
                kw = getfield(as, 1)
                kw isa NamedTuple && (print(io, "; "); _built_print_names(io, typeof(kw)))
            end
        end
        print(io, ')')
        return nothing
    end
    _built_function(io::IO, @nospecialize(f)) = print(io, (getfield(typeof(f)::DataType, :name)::Core.TypeName).singletonname)
    function _built_print_names(io::IO, T::DataType)
        ns = T.parameters[1]
        ns isa Tuple || return nothing
        for k in 1:nfields(ns)
            k > 1 && print(io, ", ")
            _built_print(io, getfield(ns, k))
        end
        return nothing
    end
    showerror(io::IO, ex::CapturedException) = _built_print(io, ex.ex)
    function showerror(io::IO, ex::CompositeException)
        es = ex.exceptions
        isempty(es) && (print(io, "CompositeException()\n"); return nothing)
        _built_print(io, es[1])
        n = length(es) - 1
        n > 0 && (print(io, "\n\n...and "); print(io, n); print(io, n > 1 ? " more exceptions.\n" : " more exception.\n"))
        return nothing
    end
    function showerror(io::IO, ex::TaskFailedException, bt = nothing; backtrace = true)
        print(io, "TaskFailedException\n\n    nested task error: ")
        _built_print(io, ex.task.result)
        return nothing
    end
    function showerror(io::IO, ex::StringIndexError)
        s = String(ex.string)::String
        print(io, "StringIndexError: invalid index ["); print(io, ex.index); print(io, ']')
        if 1 <= ex.index <= ncodeunits(s)
            i = thisind(s, ex.index)
            j = nextind(s, i)
            print(io, j <= ncodeunits(s) ? ", valid nearby indices [" : ", valid nearby index ["); print(io, i); print(io, "]=>'")
            print(io, escape_string(s[i:i])); print(io, '\'')
            j <= ncodeunits(s) && (print(io, ", ["); print(io, j); print(io, "]=>'"); print(io, escape_string(s[j:j])); print(io, '\''))
        end
        return nothing
    end
    function showerror(io::IO, ex::Core.ConcurrencyViolationError)
        print(io, "ConcurrencyViolationError: "); _built_print(io, ex.msg)
        return nothing
    end
    function showerror(io::IO, ex::Core.MissingCodeError)
        print(io, "MissingCodeError: the program reached code its build did not compile")
        return nothing
    end
    # an exception printed as a value: `ArgumentError("…")`, its fields as above
    function show(io::IO, @nospecialize(e::Exception))
        _built_type(io, typeof(e))
        print(io, '(')
        for i in 1:nfields(e)
            i > 1 && print(io, ", ")
            isdefined(e, i) ? _built_show(io, getfield(e, i)) : print(io, "#undef")
        end
        print(io, ')')
        return nothing
    end
    # An error's text, made in one place: it branches over every error the program can raise, so a caller hands it the error in
    # a `Ref`, whose type is one for all of them
    @noinline function _built_message(r::RefValue{Exception})
        io = IOBuffer()
        showerror(io, r[])
        return String(_unsafe_take!(io))
    end
    @inline sprint(f::typeof(showerror), e::Exception; context = nothing, sizehint::Integer = 0) = _built_message(RefValue{Exception}(e))
    function showerror_nostdio(@nospecialize(err), msg::AbstractString)
        text = err isa Exception ? _built_message(RefValue{Exception}(err)) : _built_text(err)
        Core.println(Core.stderr, String(msg)::String, ": ", text)
        return nothing
    end
    function _built_text(@nospecialize(x))
        io = IOBuffer()
        _built_show(io, x)
        return String(_unsafe_take!(io))
    end

    # ---- the program's entry: an error that leaves `main` is one line on stderr, and the program ends with 1 ----
    function _built_main(main::F, args::Vector{String}) where {F}
        try
            r = main(args)
            return r === nothing ? Cint(0) : Cint(r)
        catch e
            e isa Exception ? _built_report(RefValue{Exception}(e)) : _built_leave(_built_text(e))
        end
        return Cint(1)
    end
    @noinline function _built_report(r::RefValue{Exception})
        text = try
            _built_message(r)
        catch
            _built_named(r)
        end
        return _built_leave(text)
    end
    function _built_leave(text::String)
        flush(stdout)
        println(stderr, "ERROR: ", text)
        p = ccall(:getenv, Cstring, (Cstring,), "JULIA_BACKTRACE")
        if p != C_NULL && unsafe_string(p) != "0"
            flush(stderr)
            ccall(:jl_print_backtrace, Cvoid, ())
        end
        return nothing
    end
    # an error by its type and its message: of one the build cannot print by its `showerror`
    @inline _built_name(e::Exception) = _built_named(RefValue{Exception}(e))
    @noinline function _built_named(r::RefValue{Exception})
        e = getfield(r, :x)
        io = IOBuffer()
        _built_type(io, typeof(e))
        ns = (getfield(typeof(e)::DataType, :name)::Core.TypeName).names
        for k in 1:length(ns)
            n = ns[k]
            (n === :msg || n === :message) && isdefined(e, k) || continue
            m = getfield(e, k)
            m isa AbstractString && (print(io, ": "); print(io, String(m)::String))
        end
        return String(_unsafe_take!(io))
    end

    # a task that is given an error to raise is given an `Exception`; another value is raised with its text. (Last, for the
    # build's own process switches tasks while it reads this file.)
    function try_yieldto(undo)
        try
            ccall(:jl_switch, Cvoid, ())
        catch
            undo(ccall(:jl_get_next_task, Ref{Task}, ()))
            rethrow()
        end
        ct = current_task()
        if ct.metrics_enabled
            @atomic :monotonic ct.last_started_running_at = time_ns()
        end
        if ct._isexception
            exc = ct.result
            ct.result = nothing
            ct._isexception = false
            exc isa Exception && throw(exc)
            throw(ErrorException(_built_text(exc)))
        end
        result = ct.result
        ct.result = nothing
        return result
    end
    function yieldto(t::Task, @nospecialize(x = nothing))
        ct = current_task()
        if t._state === task_state_done
            return x
        elseif t._state === task_state_failed
            exc = t.result
            exc isa Exception && throw(exc)
            throw(ErrorException(_built_text(exc)))
        end
        record_running_time!(ct)
        maybe_record_enqueued!(t)
        setfield!(t, :result, x)
        set_next_task(t)
        return try_yieldto(identity)
    end
end

# ---- logging: one line on stderr ----
@eval Base.CoreLogging begin
    # Base's own messages stay off, as in Julia's trimmed programs; a program's and its packages' print from `Info` up, or as
    # the logger's level says; `NullLogger` prints none
    Base.@assume_effects :foldable function _built_logs(m::Module)
        while true
            (m === Base || m === Core) && return false
            p = parentmodule(m)
            p === m && return true
            m = p
        end
    end
    @inline current_logger_for_env(std_level::LogLevel, group, _module) =
        (_module isa Module && _built_logs(_module) && _built_enabled(std_level)) ? :line : nothing
    @noinline function _built_enabled(std_level::LogLevel)
        s = current_logstate()
        return std_level >= Info && std_level >= s.min_enabled_level && !(s.logger isa NullLogger)
    end
    shouldlog(::Symbol, level, _module, group, id) = true
    function logging_error(logger::Symbol, @nospecialize(level), @nospecialize(_module), @nospecialize(group), @nospecialize(id),
                           @nospecialize(file), @nospecialize(line), @nospecialize(err), real::Bool)
        println(stderr, "Error: a log message could not be made")
        return nothing
    end
    # (the values go by their names' tuple, of any types: `exception = (e, catch_backtrace())`)
    function handle_message_nothrow(logger::Symbol, level, @nospecialize(msg), _module, group, id, file, line)
        return _built_message(level, msg, (;))
    end
    function Core.kwcall(@nospecialize(kw::NamedTuple), ::typeof(handle_message_nothrow), logger::Symbol, level, @nospecialize(msg),
                         _module, group, id, file, line)
        return _built_message(level, msg, kw)
    end
    @noinline function _built_message(level, @nospecialize(msg), @nospecialize(kw::NamedTuple))
        io = IOBuffer()
        print(io, level >= Error ? "Error: " : level >= Warn ? "Warning: " : "Info: ")
        Base._built_print(io, msg)
        _built_values(io, kw)
        println(stderr, String(Base._unsafe_take!(io)))
        return nothing
    end
    function _built_values(io::IO, @nospecialize(kw::NamedTuple))
        ns = typeof(kw).parameters[1]
        for i in 1:nfields(kw)
            print(io, i == 1 ? " (" : ", ")
            Base._built_print(io, getfield(ns, i))
            print(io, " = ")
            v = getfield(kw, i)
            v isa Tuple && nfields(v) == 2 && getfield(v, 1) isa Exception && (v = getfield(v, 1))
            v isa Exception ? Base._built_print(io, v) : Base._built_show(io, v)
        end
        nfields(kw) > 0 && print(io, ')')
        return nothing
    end
end

# what a program prints of its values, and the lines it reads
include(joinpath(@__DIR__, "build_io.jl"))
