# A program to give away (traits §16): `make_executable(main, path; bundle = true)` and `make_library(…; bundle = true)`
# write a directory that holds the program and every library and artifact it uses, each found by a path relative to the
# program. The layout is JuliaC's and Julia's own (`bin`, `lib`, `lib/julia`, `share/julia/artifacts`), so Julia's loader
# finds its parts as in an installed Julia, and does without its code generator where that file is not there.
#
# What the program uses is read from the program: its image holds, as text, the name of each library it opens and the
# `Artifacts.toml` of each artifact, and as 20 bytes the hash of each artifact chosen when it was compiled. Each library
# names those it needs in turn. What cannot be found, or is chosen only when the program runs, is refused by its name.

# glibc's libraries: the target system's own, as in every Linux program (the C library cannot be carried along: its
# loader and its modules belong to one another)
const _SYSTEM_LIBRARIES = ("libc.so.6", "libm.so.6", "libdl.so.2", "libpthread.so.0", "librt.so.1", "libresolv.so.2",
                           "libutil.so.1", "libanl.so.1", "ld-linux-x86-64.so.2", "ld-linux-aarch64.so.1")

# the parts of a JLL package's artifact that serve building against it or reading about it, not running it (message
# catalogues too: a library looks for them where it was built)
const _DEVELOPMENT_PARTS = ("include", "man", "lib/pkgconfig", "lib/cmake", "share/pkgconfig", "share/aclocal", "share/man",
                            "share/doc", "share/info", "share/gtk-doc", "share/locale", "share/bash-completion", "share/gdb")

# the bundle's list of its own files, itself among them
const _BUNDLE_LIST = joinpath("share", "julia", "bundle.txt")
_files_of(dir::String) = sort!(String[relpath(joinpath(d, f), dir) for (d, ds, fs) in walkdir(dir) for f in Iterators.flatten((fs, filter(x -> islink(joinpath(d, x)), ds)))])

# ---- where the bundle goes -------------------------------------------------------------------------

# the product's path: `path` itself, or its place in the directory `path`; refused before the build where that directory
# holds anything but an earlier bundle's own files
function _product_path(path::AbstractString, kind::Symbol, bundle::Bool)
    p = abspath(path)
    if !bundle
        isdir(p) && throw(ArgumentError("$path is a directory; the program needs a path of its own"))
        return p
    end
    Sys.islinux() && Sys.WORD_SIZE == 64 || throw(ArgumentError("`bundle = true` is built for 64-bit Linux only"))
    p = String(rstrip(p, '/'))
    if ispath(p)
        isdir(p) || throw(ArgumentError("$path is a file; `bundle = true` writes a directory"))
        # (a program may write its results beside itself: a file the bundle does not list is somebody's)
        list = joinpath(p, _BUNDLE_LIST)
        listed = isfile(list) ? Set(eachline(list)) : Set{String}()
        for f in _files_of(p)
            f in listed || throw(ArgumentError("$path holds $f, which is no part of a bundle; `bundle = true` replaces only a bundle"))
        end
    end
    name = basename(p)
    kind === :exe && return joinpath(p, "bin", name)
    return joinpath(p, "lib", endswith(name, ".so") ? name : string(name, ".so"))
end

# ---- what the program asks of the build ------------------------------------------------------------

# The driver's lines of a bundle. The program looks for its artifacts beside its own libraries and nowhere else: whatever
# `JULIA_DEPOT_PATH` says on the other machine is about that machine's Julia.
_bundle_lines() = String[
    "Base.init_depot_path() = (Base.empty!(Base.DEPOT_PATH); Base.push!(Base.DEPOT_PATH, Base.joinpath(" *
        "Base.dirname(Base.unsafe_string(ccall(:jl_get_libdir, Cstring, ()))), \"share\", \"julia\")); nothing)"]

# The processors a bundle runs on are those this Julia's own system image runs on: a released Julia's, any of its
# architecture; a Julia built for the machine it was built on, that machine's.
_bundle_target() = String["-C", "sysimage"]
function _bundle_processor()
    # (asked of a new process: a package's image changes the value in this one)
    target = readchomp(`$(joinpath(Sys.BINDIR, Base.julia_exename())) --startup-file=no -E 'Sys.sysimage_target()'`)
    return target == "\"native\"" ? ", on processors with the instructions of $(Sys.CPU_NAME), for which this Julia is built" : ""
end

# `julia-config`'s flags hold this Julia's library directories as run paths; a bundle's are relative. `DT_RPATH`, not
# `DT_RUNPATH`: the program's own libraries come before those of an `LD_LIBRARY_PATH`. A library says its name, so that
# a program linked against it asks for it by that name and not by the path it had here.
function _bundle_link(cc, obj::String, out::String, kind::Symbol, lib::String, flags)
    own = filter(!startswith("-Wl,-rpath"), flags)
    paths = kind === :exe ? "\$ORIGIN/../lib:\$ORIGIN/../lib/julia" : "\$ORIGIN:\$ORIGIN/julia"
    return `$cc $(kind === :exe ? String[] : ["-shared", "-Wl,-soname,$(basename(out))"]) -o $out -Wl,--whole-archive $obj -Wl,--no-whole-archive -lm
            -L$lib -L$(joinpath(lib, "julia")) -Wl,--disable-new-dtags -Wl,-rpath,$paths $own -ljulia-internal`
end

# ---- reading files ---------------------------------------------------------------------------------

# the texts of a file: its runs of printable bytes that end with a zero byte. A string of the image is one exactly: its
# length, eight bytes of which the last are zero, is in front of it.
function _texts(b::Vector{UInt8})
    out = Set{String}()
    start = 1
    for i in eachindex(b)
        c = b[i]
        (0x20 <= c <= 0x7e || c >= 0x80) && continue
        c == 0x00 && i - start >= 4 && push!(out, String(b[start:i-1]))
        start = i + 1
    end
    return out
end

_read(::Type{T}, b::Vector{UInt8}, at::Integer) where {T} = ltoh(only(reinterpret(T, b[at+1:at+sizeof(T)])))
_ctext(b::Vector{UInt8}, at::Integer) = String(b[at+1:something(findnext(==(0x00), b, at + 1), length(b) + 1)-1])

"What a shared library or program says of itself: its name, the libraries it needs, the glibc it needs, where its run path is."
struct _ELF
    soname::String
    needed::Vector{String}
    glibc::VersionNumber
    runpath::Vector{Int}                    # the offsets of its `DT_RUNPATH` tags
end

# the dynamic section of a 64-bit ELF file; nothing for any other file, and for one that is linked statically
function _elf(b::Vector{UInt8})
    length(b) > 64 && b[1:4] == UInt8[0x7f, 'E', 'L', 'F'] && b[5] == 0x02 && b[6] == 0x01 || return nothing
    phoff, phsize, phnum = _read(UInt64, b, 32), _read(UInt16, b, 54), _read(UInt16, b, 56)
    segments = [(_read(UInt32, b, p), _read(UInt64, b, p + 8), _read(UInt64, b, p + 16), _read(UInt64, b, p + 32))
                for p in (phoff + k * phsize for k in 0:Int(phnum)-1)]
    dynamic = findfirst(s -> s[1] == 2, segments)
    dynamic === nothing && return nothing
    tags = Tuple{Int64,UInt64,Int}[]
    for at in segments[dynamic][2]:16:segments[dynamic][2]+segments[dynamic][4]-16
        tag = _read(Int64, b, at)
        tag == 0 && break
        push!(tags, (tag, _read(UInt64, b, at + 8), at))
    end
    value(tag) = (i = findfirst(t -> t[1] == tag, tags); i === nothing ? UInt64(0) : tags[i][2])
    v = value(5)                            # the string table's address, in the segment that holds it
    s = findfirst(s -> s[1] == 1 && s[3] <= v < s[3] + s[4], segments)
    s === nothing && return nothing
    str = v - segments[s][3] + segments[s][2]
    text(x) = _ctext(b, str + x)
    glibc = v"0"
    for t in eachsplit(String(b[str+1:str+value(10)]), '\0')
        m = match(r"^GLIBC_(\d+)\.(\d+)", t)
        m === nothing || (glibc = max(glibc, VersionNumber(parse(Int, m[1]), parse(Int, m[2]))))
    end
    return _ELF(value(14) == 0 ? "" : text(value(14)), String[text(t[2]) for t in tags if t[1] == 1], glibc, Int[t[3] for t in tags if t[1] == 29])
end

# ---- libraries and artifacts into a directory ------------------------------------------------------
#
# This part knows nothing of how the program was built: it is given the names of libraries and the directories of
# artifacts, and copies them with all they need (`_collect_files`).

"What a program uses of this machine. What finds it out depends on the kind of program (`_uses_of_image`)."
struct _Uses
    libraries::Vector{Tuple{String,String}} # the names of the libraries it opens or needs, each with who asks
    artifacts::Vector{Tuple{String,Bool}}   # the directories of its artifacts, each with whether it is a JLL package's
    refused::Vector{String}                 # what it uses and no bundle can hold
    certificates::Bool                      # whether it reads Julia's list of certificate authorities
end

mutable struct _Bundle
    const root::String                      # the directory as it is built
    const strip::Union{Nothing,String}
    const libdir::String                    # this Julia's: where `libjulia` is
    const have::Set{String}                 # the names by which the bundle's libraries are found
    const asked::Vector{Tuple{String,String}} # the names still to be found, each with who asks
    const refused::Vector{String}           # what is to be found nowhere
    glibc::VersionNumber
end

# this Julia's library of that name, or nothing
function _julia_library(b::_Bundle, name::String)
    for dir in (b.libdir, joinpath(b.libdir, "julia"))
        f = joinpath(dir, name)
        isfile(f) && return f
    end
    return nothing
end

# A file into the bundle: a library without its debug information, with its own directory before `LD_LIBRARY_PATH`. The
# libraries it needs are asked for. Gives the name it says of itself.
function _add_file!(b::_Bundle, src::String, dest::String)
    mkpath(dirname(dest))
    cp(src, dest; follow_symlinks = true)
    chmod(dest, uperm(src) & 0x01 == 0x01 ? 0o755 : 0o644)
    open(io -> read(io, 4), dest) == UInt8[0x7f, 'E', 'L', 'F'] || return ""
    b.strip === nothing || success(pipeline(`$(b.strip) --strip-unneeded $dest`; stderr = devnull)) || cp(src, dest; force = true, follow_symlinks = true)
    bytes = read(dest)
    e = _elf(bytes)
    e === nothing && return ""
    _own_libraries_first!(dest, e)
    b.glibc = max(b.glibc, e.glibc)
    append!(b.asked, ((n, basename(src)) for n in e.needed))
    return e.soname
end

_own_libraries_first!(file::String, e::_ELF = _elf(read(file))::_ELF) =
    isempty(e.runpath) || open(io -> foreach(at -> (seek(io, at); write(io, htol(Int64(15)))), e.runpath), file, "r+")

# this Julia's library `f`, at its place relative to `libjulia`; a link stays a link beside its file
function _add_julia_library!(b::_Bundle, f::String)
    dest = joinpath(b.root, "lib", relpath(f, b.libdir))
    push!(b.have, basename(f))
    ispath(dest) && return nothing
    if islink(f)
        to = basename(readlink(f))
        _add_julia_library!(b, joinpath(dirname(f), to))
        symlink(to, dest)
    else
        _add_file!(b, f, dest)
    end
    return nothing
end

function _add_artifact!(b::_Bundle, src::String, jll::Bool)
    dest = joinpath(b.root, "share", "julia", "artifacts", basename(src))
    ispath(dest) && return nothing
    skip(rel) = jll && (rel in _DEVELOPMENT_PARTS || endswith(rel, ".a") || endswith(rel, ".la"))
    mkpath(dest)
    for (dir, dirs, files) in walkdir(src)
        filter!(d -> !skip(relpath(joinpath(dir, d), src)), dirs)
        for name in Iterators.flatten((files, filter(d -> islink(joinpath(dir, d)), dirs)))
            f = joinpath(dir, name)
            rel = relpath(f, src)
            skip(rel) && continue
            if islink(f)
                to = readlink(f)
                target = relpath(normpath(joinpath(dir, to)), src)
                (isabspath(to) || startswith(target, "..") || !ispath(f) || any(p -> target == p || startswith(target, p * "/"), jll ? _DEVELOPMENT_PARTS : ())) && continue
                mkpath(dirname(joinpath(dest, rel)))
                symlink(to, joinpath(dest, rel))
                push!(b.have, name)
            else
                # (a JLL package opens the libraries that its own needs first: they are found by the name they say)
                push!(b.have, name, _add_file!(b, f, joinpath(dest, rel)))
            end
        end
    end
    return nothing
end

# Julia's own libraries without its code generator, those of `uses` with all they need, and its artifacts, into the
# directory `root`. Gives the glibc they ask for. What cannot be found is refused by its name.
function _collect_files(root::String, uses::_Uses, strip::Union{Nothing,String})
    b = _Bundle(root, strip, unsafe_string(ccall(:jl_get_libdir, Cstring, ())), Set{String}(), Tuple{String,String}[], copy(uses.refused), v"0")
    libjulia = _julia_library(b, "libjulia.so.$(VERSION.major).$(VERSION.minor)")
    _add_julia_library!(b, libjulia)
    opened = only(Iterators.filter(contains(":@"), _texts(read(libjulia))))
    for part in eachsplit(opened, ':'; keepempty = false)
        lib = basename(lstrip(part, '@'))
        contains(lib, "libjulia-codegen") || _add_julia_library!(b, something(_julia_library(b, lib)))
    end
    # a library it names is this Julia's, or one that an artifact must hold
    for (l, by) in uses.libraries
        f = something(_julia_library(b, l), _julia_library(b, l * ".so"), Some(nothing))
        f === nothing || isabspath(l) ? push!(b.asked, (l, by)) : _add_julia_library!(b, f)
    end
    uses.certificates && _add_file!(b, joinpath(Sys.BINDIR, Base.DATAROOTDIR, "julia", "cert.pem"), joinpath(root, "share", "julia", "cert.pem"))
    foreach(((dir, jll),) -> _add_artifact!(b, dir, jll), uses.artifacts)
    while !isempty(b.asked)
        lib, by = popfirst!(b.asked)
        (lib in b.have || basename(lib) in _SYSTEM_LIBRARIES) && continue
        f = isabspath(lib) ? nothing : _julia_library(b, lib)
        f === nothing || _add_julia_library!(b, f)
        f === nothing && push!(b.refused, isabspath(lib) ? "the library $lib, which $by opens at a path of this machine" :
                               "the library $lib, which $by needs and which is neither this Julia's nor an artifact's")
        push!(b.have, lib)
    end
    isempty(b.refused) || throw(BuildError("the program cannot be bundled: it uses what would be missing on another machine", join(("  " * r for r in unique(b.refused)), "\n")))
    return b.glibc
end

# ---- what a trimmed program uses -------------------------------------------------------------------

# The artifacts the program names. Its image holds the path of the `Artifacts.toml` it reads one from, and the hash of the
# one it takes; a table without a hash means that the name or the platform is chosen when the program runs.
function _artifacts_of_image!(uses::_Uses, image::Vector{UInt8}, texts::Set{String})
    for toml in sort!(String[t for t in texts if endswith(t, "Artifacts.toml") && isabspath(t) && isfile(t)])
        package = basename(dirname(toml))
        project = joinpath(dirname(toml), "Project.toml")
        isfile(project) && (package = get(Base.parsed_toml(project), "name", package)::String)
        entries = Tuple{String,String,Bool}[]
        for (name, v) in Base.parsed_toml(toml), e in (v isa Vector ? v : Any[v])
            e isa Dict && haskey(e, "git-tree-sha1") && push!(entries, (name, e["git-tree-sha1"], get(e, "lazy", false)::Bool))
        end
        installed(hash) = (i = findfirst(d -> isdir(joinpath(d, "artifacts", hash)), DEPOT_PATH); i === nothing ? nothing : joinpath(DEPOT_PATH[i], "artifacts", hash))
        inimage(hash) = findfirst(hex2bytes(hash), image) !== nothing
        taken = filter(e -> installed(e[2]) !== nothing && inimage(e[2]), entries)
        if isempty(taken)
            missing_ = filter(e -> inimage(e[2]), entries)
            if isempty(missing_)
                push!(uses.refused, "an artifact of $package, which the program chooses when it runs (one of $(join(sort!(unique(first.(entries))), ", ")))")
            else
                foreach(e -> push!(uses.refused, "the artifact $(e[1]) of $package, which is $(e[3] ? "lazy and " : "")not installed here"), missing_)
            end
        end
        foreach(e -> push!(uses.artifacts, (installed(e[2])::String, endswith(package, "_jll"))), taken)
    end
    return nothing
end

# The names of the libraries that the program's `ccall`s give, from the symbols the compiler makes for them:
# `ccalllib_<name><a number>`, with some characters written as words. The number follows the name without a mark, and the
# name is a text of the image too: it is the longest such text.
function _ccall_libraries(texts::Set{String})
    out = Set{String}()
    for t in texts
        startswith(t, "ccalllib_") && ncodeunits(t) > 9 || continue
        s = replace(chopprefix(t, "ccalllib_"), "DOT." => ".", "SUB." => "-", "ADD." => "+")
        stem = rstrip(isdigit, s)
        names = filter!(!=(s), String[s[1:k] for k in ncodeunits(s)-1:-1:max(ncodeunits(stem), 1)])
        i = findfirst(in(texts), names)
        push!(out, i === nothing ? String(stem) : names[i])
    end
    return sort!(collect(out))
end

# What the linked, trimmed program `image` uses, read from the texts of its image.
function _uses_of_image(image::Vector{UInt8}, name::String)
    texts = _texts(image)
    opens = String[t for t in texts if contains(t, r"^lib[\w.+-]+\.so(\.\d+)*$") || (isabspath(t) && contains(t, r"\.so(\.\d+)*$") && isfile(t))]
    libraries = sort!(append!(opens, _ccall_libraries(texts), _elf(image).needed))
    uses = _Uses([(l, name) for l in libraries], Tuple{String,Bool}[], String[], "cert.pem" in texts)
    _artifacts_of_image!(uses, image, texts)
    return uses
end

# ---- the bundle ------------------------------------------------------------------------------------

_megabytes(n) = string(round(Int, n / 1e6), " MB")

# the bundle of the linked program or library `product`, at its place `out`
function _make_bundle(product::String, out::String, cc)
    root = dirname(dirname(out))
    strip = try readchomp(`$cc -print-prog-name=strip`) catch; "strip" end
    image = read(product)
    name = basename(out)
    _write_bundle(root, relpath(out, root), _uses_of_image(image, name), Sys.which(strip), _bundle_processor()) do tmp
        # (the program keeps its symbols and lines: an error's trace names them)
        cp(product, mkpath(dirname(joinpath(tmp, relpath(out, root)))) * "/" * name)
        _elf(image).glibc
    end
    return out
end

# A bundle in the directory `root`: the files of `uses`, and the program's own, which `own(directory)` writes; it gives the
# glibc they ask for. The directory is written beside its place and then moved there.
function _write_bundle(own, root::String, program::String, uses::_Uses, strip::Union{Nothing,String}, processor::String)
    tmp = mktempdir(mkpath(dirname(root)); prefix = ".bundle-", cleanup = true)
    local glibc
    try
        glibc = _collect_files(tmp, uses, strip)
        glibc = max(glibc, own(tmp))
        list = joinpath(tmp, _BUNDLE_LIST)
        touch(joinpath(mkpath(dirname(list)), basename(list)))
        write(list, join(_files_of(tmp), "\n"), "\n")
        chmod(tmp, 0o755)
        rm(root; recursive = true, force = true)
        mv(tmp, root)
    finally
        rm(tmp; recursive = true, force = true)
    end
    size = 0
    for f in _files_of(root)
        islink(joinpath(root, f)) || (size += filesize(joinpath(root, f)))
    end
    _runtime_site(() -> @info "$(basename(root))/ holds $program and all it uses, $(_megabytes(size)); it runs on $(Sys.ARCH) Linux with glibc $(glibc.major).$(glibc.minor) or later$processor")
    return nothing
end

# without a bundle: what the product needs to run
function _say_needs(out::String)
    depots = filter(d -> isdir(joinpath(d, "artifacts")), DEPOT_PATH)
    with = isempty(depots) ? "" : " and the depot $(join(depots, ", "))"
    _runtime_site(() -> @info "$(basename(out)) runs only with this Julia, $(dirname(Sys.BINDIR))$with; `bundle = true` writes a directory that runs without them")
end
