#!/usr/bin/env bash
# Install SciPy 1.18.1 from its wheel, and build the module scipy.ndimage._nd_image of SciPy
# main at 37167666: unchanged (main), with lanes.patch (pass), and with that at another place
# in memory (pass-alt). Flags are those of SciPy's release build, for plain x86-64, with GCC 14.
# The wheel's own module is stock. Main differs from 1.18.1 in coordinates far outside of the
# input and in those that are not finite. Needs the network once. The sources are checked
# against their sha256.
set -euo pipefail
here=benchmarks/scipy_zoom out=build/ndimage-zoom
unset NIX_ENFORCE_NO_NATIVE
# The compiler of Nix hardens the code by default, and a release has none of that. The variable
# must be empty here and not where this script is started, or its modules depend on the place.
export NIX_HARDENING_ENABLE=
# GCC14 may name the compiler, for a tree without the flake.
cc=${GCC14:-$(nix build --no-link --print-out-paths --inputs-from . nixpkgs#gcc14.out)/bin/gcc}
mkdir -p "$out"
rm -f "$out/stamp"
lines=benchmarks/scipy_ndimage # the tools of ndimage-lines.md
shift=$lines/shift.py
sources=$(sha256sum "$here"/{build.sh,lanes.patch,main.sha256,plain.py,requirements.txt} "$lines"/{shift,unchanged,unchanged_addresses}.py)
[ -x "$out/venv/bin/python" ] || uv venv --no-project --python "$(command -v python3)" "$out/venv"
uv pip install --only-binary :all: --python "$out/venv/bin/python" -r "$here/requirements.txt"
py=$out/venv/bin/python
tar=$out/scipy-1.18.1.tar.gz
[ -f "$tar" ] || curl -fsSL -o "$tar" https://files.pythonhosted.org/packages/source/s/scipy/scipy-1.18.1.tar.gz
echo "52c4b7422442aba924d03ad4019852b08a92e64ea187b933135687bfe2747307  $tar" | sha256sum -c -

# Three headers of SciPy's build are the same for main.
rm -rf "$out"/{include,tree-*,obj-*,release}
mkdir -p "$out/release" "$out/include" "$out/tree-main/scipy/ndimage/src"
tar -xzf "$tar" -C "$out/release" --strip-components=1 --wildcards '*/ccallback.h' '*/npy_2_c*compat.h'
cp "$out"/release/scipy/{_lib/src/ccallback.h,_build_utils/src/*.h} "$out/include"
rm -r "$out/release"
# What SciPy's build writes into this header for GCC on Linux
printf '#define HAVE__THREAD_LOCAL 1\n#define SCIPY_TLS _Thread_local\n' >"$out/include/scipy_config.h"
# SciPy's build exports one function. Without that a module calls its own functions through a table.
echo '{global: PyInit_*; local: *; };' >"$out/exports.map"
# The wheels link the versions of these functions that old systems have.
printf '__asm__(".symver %s,%s@GLIBC_2.2.5");\n' exp exp fmod fmod pow pow >"$out/include/libm.h"
while read -r _ name; do
    curl -fsSL --retry 5 -o "$out/tree-main/scipy/ndimage/$name" \
        "https://raw.githubusercontent.com/scipy/scipy/371676668f0dcb2869f1bea9bad88151b4df39bc/scipy/ndimage/$name"
done <"$here/main.sha256"
(cd "$out/tree-main/scipy/ndimage" && sha256sum --quiet -c -) <"$here/main.sha256"
cp -r "$out/tree-main" "$out/tree-pass"
patch -d "$out/tree-pass" -p1 --fuzz=0 --quiet <"$here/lanes.patch"
{
    # The wrapper of Nix always sets the opposite of the last three. GCC alone has them so.
    echo "-std=c17 -O3 -DNDEBUG -fPIC"
    echo "-fomit-frame-pointer -momit-leaf-frame-pointer -mtls-dialect=gnu"
    echo "-I$PWD/$out/include -include $PWD/$out/include/libm.h"
    "$py" -c 'import numpy, sysconfig; print("-I" + numpy.get_include(), "-I" + sysconfig.get_path("include"))'
} >"$out/flags"

for arm in main pass; do
    src=$out/tree-$arm/scipy/ndimage/src
    mkdir "$out/obj-$arm"
    # shellcheck disable=SC2046
    (cd "$src" && basename -s .c *.c) |
        xargs -P "${JOBS:-2}" -I{} "$cc" $(cat "$out/flags") -I"$src" -c "$src/{}.c" -o "$out/obj-$arm/{}.o"
done
link() { # link OBJECTS as nd_image-$1.so
    local name=$1
    shift
    "$cc" -shared -Wl,--version-script="$out/exports.map" "$@" -lm -o "$out/nd_image-$name.so"
}
cp "$("$py" -c 'import scipy.ndimage._nd_image as m; print(m.__file__)')" "$out/nd_image-stock.so"
link main "$out"/obj-main/*.o
link pass "$out"/obj-pass/*.o
# The same code, but every function begins 16 bytes later in its cache line
mkdir "$out/obj-pass-alt"
for object in "$out"/obj-pass/*.o; do
    name=$(basename "$object" .o)
    # shellcheck disable=SC2046
    "$cc" $(cat "$out/flags") -I"$out/tree-pass/scipy/ndimage/src" -S "$out/tree-pass/scipy/ndimage/src/$name.c" -o - |
        python3 -B "$shift" "$object" >"$out/obj-pass-alt/$name.s"
    "$cc" -c "$out/obj-pass-alt/$name.s" -o "$out/obj-pass-alt/$name.o"
done
link pass-alt "$out"/obj-pass-alt/*.o
python3 -B "$shift" check "$out"/nd_image-{pass,pass-alt}.so "$out"/obj-pass/*.o
python3 -B "$here/plain.py" "$out"/nd_image-{stock,main,pass,pass-alt}.so
# The functions of the module that run the same machine code with the patch
python3 -B "$lines/unchanged_addresses.py" "$out/obj-main" "$out/obj-pass" "$out/tree-pass/scipy/ndimage/src/nd_image.c" >"$out/unchanged"
for name in correlate1d spline_filter1d uniform_filter1d; do # those of the controls
    grep -qx "$name" "$out/unchanged" || { echo "$name is not among the functions with the same code"; exit 1; }
done

"$cc" --version | head -n 1 >"$out/compiler"
# The driver refuses modules or sources that differ from this list. The hashes of the
# sources are from the start, and the sources must still have them.
sha256sum --quiet -c - <<<"$sources"
{
    echo "$sources"
    sha256sum "$out"/{compiler,unchanged} "$out"/nd_image-{stock,main,pass,pass-alt}.so
} >"$out/stamp.new"
mv "$out/stamp.new" "$out/stamp"
cat "$out/unchanged" "$out/stamp"
