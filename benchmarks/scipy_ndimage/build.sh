#!/usr/bin/env bash
# Install SciPy 1.18.1 from its wheel, and build its module scipy.ndimage._nd_image again:
# unchanged (again), with lines.patch (pass), and with that at another place in memory (pass-alt).
# Flags are those of SciPy's release build, for plain x86-64. Its wheels come from GCC 14.2.1.
# This uses GCC 14. `build.sh main` also builds the module from SciPy main at 37167666, without
# and with the same patch, for the tests. Needs the network once. The sources are checked
# against their sha256.
set -euo pipefail
here=benchmarks/scipy_ndimage out=build/ndimage
unset NIX_ENFORCE_NO_NATIVE
# GCC14 may name the compiler, for a tree without the flake.
cc=${GCC14:-$(nix build --no-link --print-out-paths --inputs-from . nixpkgs#gcc14.out)/bin/gcc}
mkdir -p "$out"
rm -f "$out/stamp"
sources=$(sha256sum "$here"/{build.sh,lines.patch,main.sha256,requirements.txt,shift.py,unchanged.py})
[ -x "$out/venv/bin/python" ] || uv venv --no-project --python "$(command -v python3)" "$out/venv"
uv pip install --only-binary :all: --python "$out/venv/bin/python" -r "$here/requirements.txt"
py=$out/venv/bin/python
tar=$out/scipy-1.18.1.tar.gz
[ -f "$tar" ] || curl -fsSL -o "$tar" https://files.pythonhosted.org/packages/source/s/scipy/scipy-1.18.1.tar.gz
echo "52c4b7422442aba924d03ad4019852b08a92e64ea187b933135687bfe2747307  $tar" | sha256sum -c -

rm -rf "$out"/{include,src-*,obj-*,tree}
mkdir "$out/tree" "$out/include"
tar -xzf "$tar" -C "$out/tree" --strip-components=1 --wildcards \
    '*/scipy/ndimage/src/*' '*/ccallback.h' '*/npy_2_c*compat.h'
mv "$out/tree/scipy/ndimage/src" "$out/src-again"
cp "$out"/tree/scipy/{_lib/src/ccallback.h,_build_utils/src/*.h} "$out/include"
rm -r "$out/tree"
# What SciPy's build writes into this header for GCC on Linux
printf '#define HAVE__THREAD_LOCAL 1\n#define SCIPY_TLS _Thread_local\n' >"$out/include/scipy_config.h"
{
    echo "-std=c17 -O3 -DNDEBUG -fPIC -I$PWD/$out/include"
    "$py" -c 'import numpy, sysconfig; print("-I" + numpy.get_include(), "-I" + sysconfig.get_path("include"))'
} >"$out/flags"

arm() { # compile src-$1
    mkdir "$out/obj-$1"
    # shellcheck disable=SC2046
    printf '%s\n' nd_image ni_{filters,fourier,interpolation,measure,morphology,splines,support} |
        xargs -P "${JOBS:-2}" -I{} "$cc" $(cat "$out/flags") -I"$out/src-$1" -c "$out/src-$1/{}.c" -o "$out/obj-$1/{}.o"
}
link() { # link OBJECTS as nd_image-$1.so
    local name=$1
    shift
    "$cc" -shared "$@" -lm -o "$out/nd_image-$name.so"
}
patched() { # src-$1 with the patch as src-$2
    cp -r "$out/src-$1" "$out/src-$2"
    patch -d "$out/src-$2" -p4 --fuzz=0 --quiet <"$here/lines.patch"
}
patched again pass
arm again
arm pass
cp "$("$py" -c 'import scipy.ndimage._nd_image as m; print(m.__file__)')" "$out/nd_image-stock.so"
link again "$out"/obj-again/*.o
link pass "$out"/obj-pass/*.o
# The same code, but every function begins 16 bytes later in its cache line
mkdir "$out/obj-pass-alt"
for object in "$out"/obj-pass/*.o; do
    name=$(basename "$object" .o)
    # shellcheck disable=SC2046
    "$cc" $(cat "$out/flags") -I"$out/src-pass" -S "$out/src-pass/$name.c" -o - |
        python3 -B "$here/shift.py" "$object" >"$out/obj-pass-alt/$name.s"
    "$cc" -c "$out/obj-pass-alt/$name.s" -o "$out/obj-pass-alt/$name.o"
done
link pass-alt "$out"/obj-pass-alt/*.o
python3 -B "$here/shift.py" check "$out"/nd_image-{pass,pass-alt}.so "$out"/obj-pass/*.o
# The functions of the module that run the same machine code with the patch
python3 -B "$here/unchanged.py" "$out/obj-again" "$out/obj-pass" "$out/src-pass/nd_image.c" >"$out/unchanged"

if [ "${1:-}" = main ]; then
    mkdir "$out/src-main"
    while read -r _ name; do
        curl -fsSL -o "$out/src-main/$name" \
            "https://raw.githubusercontent.com/scipy/scipy/371676668f0dcb2869f1bea9bad88151b4df39bc/scipy/ndimage/src/$name"
    done <"$here/main.sha256"
    (cd "$out/src-main" && sha256sum --quiet -c -) <"$here/main.sha256"
    patched main main-pass
    arm main
    arm main-pass
    link main "$out"/obj-main/*.o
    link main-pass "$out"/obj-main-pass/*.o
fi

"$cc" --version | head -n 1 >"$out/compiler"
# The driver refuses modules or sources that differ from this list. The hashes of the
# sources are from the start, and the sources must still have them.
sha256sum --quiet -c - <<<"$sources"
{
    echo "$sources"
    sha256sum "$out"/{compiler,unchanged} "$out"/nd_image-{stock,again,pass,pass-alt}.so
} >"$out/stamp.new"
mv "$out/stamp.new" "$out/stamp"
cat "$out/unchanged" "$out/stamp"
