#!/usr/bin/env bash
# Build the C code of scipy.ndimage from SciPy main at 37167666 for morphology-bits-plan.md:
#   main      as it is, for the tests
#   again     with documented.patch
#   pass      with bits.patch on top, and pass-alt the same at another place in memory
#   bits      pass that packs images of any size, for the tests
#   bytes     the same with the loops that only big-endian machines take
# Main has two repairs that SciPy 1.18.1 lacks and that both patches need for equal results.
# The rest of SciPy is the wheel of 1.18.1, in the environment that build.sh uses too.
# Flags are those of SciPy's release build, for plain x86-64, and the compiler is GCC 14.
# Needs the network once. All sources are checked against their sha256.
set -euo pipefail
here=benchmarks/scipy_ndimage shared=build/ndimage out=build/morphology
unset NIX_ENFORCE_NO_NATIVE
# In a Nix shell the compiler adds options that SciPy's wheels do not have: a stack protector,
# probes of the stack, _FORTIFY_SOURCE, wrapping signed integers and registers cleared before each
# return. This turns them off. Nix's compiler also keeps frame pointers, in and outside of a
# shell, and another way to reach thread-local variables, which only the flags below turn off.
# All of them cost time in every small function.
export NIX_HARDENING_ENABLE=
# GCC14 may name the compiler, for a tree without the flake.
cc=${GCC14:-$(nix build --no-link --print-out-paths --inputs-from . nixpkgs#gcc14.out)/bin/gcc}
mkdir -p "$shared" "$out"
rm -f "$out/stamp"
sources=$(sha256sum "$here"/{morphology.sh,documented.patch,bits.patch,others.txt,main.sha256,requirements.txt,shift_half.py,unchanged.py,unchanged_addresses.py})

# An environment that already holds these versions is not touched.
py=$shared/venv/bin/python
[ -x "$py" ] || uv venv --no-project --python "$(command -v python3)" "$shared/venv"
"$py" - "$here/requirements.txt" <<'END' || uv pip install --only-binary :all: --python "$py" -r "$here/requirements.txt"
import sys
from importlib.metadata import PackageNotFoundError, version
try:
    sys.exit(any(version(n) != v for n, v in (line.split("==") for line in open(sys.argv[1]).read().split())))
except PackageNotFoundError:
    sys.exit(1)
END
rm -rf "$out"/{include,others,tar,main,again,pass,obj-*}
uv pip install --only-binary :all: --no-deps --python "$py" --target "$out/others" -r "$here/others.txt"

tar=$shared/scipy-1.18.1.tar.gz
[ -f "$tar" ] || curl -fsSL -o "$tar" https://files.pythonhosted.org/packages/source/s/scipy/scipy-1.18.1.tar.gz
echo "52c4b7422442aba924d03ad4019852b08a92e64ea187b933135687bfe2747307  $tar" | sha256sum -c -
mkdir "$out/tar" "$out/include"
tar -xzf "$tar" -C "$out/tar" --strip-components=1 --wildcards \
    '*/ccallback.h' '*/npy_2_c*compat.h' '*/link-version-pyinit.map'
cp "$out"/tar/scipy/{_lib/src/ccallback.h,_build_utils/src/*.h} "$out/include"
# As in SciPy's build a module exports nothing but its PyInit function. Without this it would call
# its own functions through a table. Meson also compiles its modules with hidden symbols.
cp "$out/tar/scipy/_build_utils/link-version-pyinit.map" "$out/exports.map"
rm -r "$out/tar"
# What SciPy's build writes into this header for GCC on Linux
printf '#define HAVE__THREAD_LOCAL 1\n#define SCIPY_TLS _Thread_local\n' >"$out/include/scipy_config.h"
{
    echo "-std=c17 -O3 -DNDEBUG -fPIC -fvisibility=hidden -I$PWD/$out/include"
    echo "-fomit-frame-pointer -momit-leaf-frame-pointer -mtls-dialect=gnu"
    "$py" -c 'import numpy, sysconfig; print("-I" + numpy.get_include(), "-I" + sysconfig.get_path("include"))'
} >"$out/flags"

src=scipy/ndimage/src
mkdir -p "$out/main/$src"
while read -r _ name; do
    curl -fsSL -o "$out/main/$src/$name" \
        "https://raw.githubusercontent.com/scipy/scipy/371676668f0dcb2869f1bea9bad88151b4df39bc/$src/$name"
done <"$here/main.sha256"
(cd "$out/main/$src" && sha256sum --quiet -c -) <"$here/main.sha256"
tests=scipy/ndimage/tests/test_morphology.py
mkdir "$out/main/scipy/ndimage/tests"
curl -fsSL -o "$out/main/$tests" \
    "https://raw.githubusercontent.com/scipy/scipy/371676668f0dcb2869f1bea9bad88151b4df39bc/$tests"
echo "142fbfeeaddffc90ae140f5c11cef770fdc2bfa73956f16229c70100866b138b  $out/main/$tests" | sha256sum --quiet -c -
"$py" -c 'import scipy.ndimage as m, shutil, sys
shutil.copy(m._nd_image.__file__, sys.argv[1]); shutil.copy(m._morphology.__file__, sys.argv[2])' \
    "$out/nd_image-stock.so" "$out/morphology-stock.py"
# This file is the same in 1.18.1 and on main.
echo "5361c28977347a3bc4ba1240aea0b341a72a803498a5600506c9964a61eeb9ad  $out/morphology-stock.py" | sha256sum -c -
cp "$out/morphology-stock.py" "$out/main/scipy/ndimage/_morphology.py"

patched() { # tree $1 with patch $3 as tree $2
    cp -r "$out/$1" "$out/$2"
    patch -d "$out/$2" -p1 --fuzz=0 --quiet <"$here/$3"
    cp "$out/$2/scipy/ndimage/_morphology.py" "$out/morphology-$2.py"
}
arm() { # compile tree $1 into obj-$2, with more flags
    local tree=$1 name=$2
    shift 2
    mkdir "$out/obj-$name"
    # shellcheck disable=SC2046
    printf '%s\n' nd_image ni_{filters,fourier,interpolation,measure,morphology,splines,support} |
        xargs -P "${JOBS:-2}" -I{} "$cc" $(cat "$out/flags") "$@" -I"$out/$tree/$src" -c "$out/$tree/$src/{}.c" -o "$out/obj-$name/{}.o"
}
link() { # link OBJECTS as nd_image-$1.so
    local name=$1
    shift
    "$cc" -shared -Wl,--version-script="$out/exports.map" "$@" -lm -o "$out/nd_image-$name.so"
}
patched main again documented.patch
patched again pass bits.patch
arm main main
arm again again
arm pass pass
arm pass bits -DNI_FEWEST_ELEMENTS=0
arm pass bytes -DNI_FEWEST_ELEMENTS=0 -DNI_PACK_BY_WORDS=0
for name in main again pass bits bytes; do link "$name" "$out/obj-$name"/*.o; done
# The second layout: each function of ni_morphology.c begins 32 bytes further inside its cache line.
cp -r "$out/obj-pass" "$out/obj-pass-alt"
(
    alt=$out/obj-pass-alt
    # shellcheck disable=SC2046
    "$cc" $(cat "$out/flags") -I"$out/pass/$src" -S "$out/pass/$src/ni_morphology.c" -o "$alt/ni_morphology.s"
    python3 -B "$here/shift_half.py" "$out/obj-pass/ni_morphology.o" "$alt/ni_morphology.s" >"$alt/moved.s"
    "$cc" -c "$alt/moved.s" -o "$alt/ni_morphology.o"
)
link pass-alt "$out"/obj-pass-alt/*.o
# None of these modules may show the options that Nix's compiler adds. The wheel has none of them.
python3 -B - "$out" <<'END'
import re
import subprocess
import sys

SIGNS = {
    "a stack protector": r"%fs:0x28|__stack_chk_fail",
    "a frame pointer": r"\tpushq?\t%rbp\n(?:.*\n){0,2}?.*\tmovq?\t%rsp, %rbp\n",
    "registers cleared before a return": r"(?:\txorl?\t%(\w+), %\1\n.*){3}\tretq?\b",
    "a call of an own function through a table": r"<NI_\w+@plt>",
}
# The compiler's own start and end of a module, which our flags do not reach
OWN = "_init", "_fini", "register_tm_clones", "deregister_tm_clones", "__do_global_dtors_aux"
for arm in ("main", "again", "pass", "pass-alt", "bits", "bytes"):
    path = f"{sys.argv[1]}/nd_image-{arm}.so"
    text = subprocess.check_output(["llvm-objdump", "-d", "--no-show-raw-insn", path], text=True)
    for name, code in re.findall(r"^[0-9a-f]+ <(.+)>:\n((?:.+\n)+)", text, re.M):
        for words, sign in SIGNS.items():
            if name not in OWN and re.search(sign, code):
                sys.exit(f"{path}: {name} has {words}, which the wheel does not have")
    called = subprocess.check_output(["llvm-nm", "-D", "--undefined-only", path], text=True)
    if found := re.search(r"__\w+_chk\b|__stack_chk_fail", called):
        sys.exit(f"{path} calls {found[0]}, which the wheel does not call")
    exported = subprocess.check_output(["llvm-nm", "-D", "--defined-only", path], text=True)
    if len(exported.splitlines()) != 1 or "PyInit__nd_image" not in exported:
        sys.exit(f"{path} exports more than its PyInit function")
END
# Where these functions begin in the linked modules. The build stops if one is not at its place.
python3 -B - "$here" "$out" >"$out/offsets" <<'END'
import subprocess
import sys

here, out = sys.argv[1:]
sys.path.insert(0, here)
from shift_half import LINE, check, offsets

def linked(arm, names):
    path = f"{out}/nd_image-{arm}.so"
    lines = subprocess.check_output(["llvm-nm", "--defined-only", path], text=True).splitlines()
    return {n: int(at, 16) % LINE for at, _, n in map(str.split, lines) if n in names}

arms = {}
for arm in ("again", "pass", "pass-alt"):
    arms[arm] = linked(arm, offsets(f"{out}/obj-{arm}/ni_morphology.o"))
    print(*(f"{arm} {n} {at}" for n, at in sorted(arms[arm].items())), sep="\n")
check(arms["pass"], arms["pass-alt"])
END
# The functions of the module that run the same machine code with bits.patch
python3 -B "$here/unchanged_addresses.py" "$out/obj-again" "$out/obj-pass" "$out/pass/$src/nd_image.c" >"$out/unchanged"
grep -qx distance_transform_op "$out/unchanged" || { echo "the function of the controls is not among those with the same code"; exit 1; }

"$cc" --version | head -n 1 >"$out/compiler"
# The driver refuses modules or sources that differ from this list. The hashes of the
# sources are from the start, and the sources must still have them.
sha256sum --quiet -c - <<<"$sources"
{
    echo "$sources"
    sha256sum "$out"/{compiler,unchanged,offsets} "$out"/morphology-{stock,again,pass}.py "$out"/nd_image-{stock,again,pass,pass-alt}.so
} >"$out/stamp.new"
mv "$out/stamp.new" "$out/stamp"
cat "$out/unchanged" "$out/offsets" "$out/stamp"
