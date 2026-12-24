#!/usr/bin/env bash
# Build NumPy main at 5515fbb2, then its core library once per arm and in two layouts.
#   benchmarks/numpy_argsort/build.sh SRC
# SRC is a git checkout of that revision with its submodules. It is copied, not changed.
# pandas, scikit-learn, SciPy and Polars are the wheels in requirements.txt, because pandas
# 3.1 is the first that hands numbers to numpy.lexsort. Needs the network once. OUT
# overrides build/numpy-argsort, and GCC14 the compiler, for a tree without the flake.
set -euo pipefail
src=$(realpath "$1") here=$PWD/benchmarks/numpy_argsort out=$(realpath -m "${OUT:-build/numpy-argsort}")
rev=5515fbb2f501cd4874fec539f539813f473d349f
[ "$(git -C "$src" rev-parse HEAD)" = $rev ]
[ -z "$(git -C "$src" status --porcelain --untracked-files=no)" ]
unset NIX_ENFORCE_NO_NATIVE _PYTHON_HOST_PLATFORM _PYTHON_SYSCONFIGDATA_NAME PYTHONPATH
# NumPy's own wheels come from GCC 14 too
gcc=${GCC14:-$(nix build --no-link --print-out-paths --inputs-from . nixpkgs#gcc14.out)/bin/gcc}
mkdir -p "$out"
rm -rf "$out/tree" "$out/site" "$out/sums"
[ -x "$out/venv/bin/python" ] || uv venv --no-project --python "$(command -v python3)" "$out/venv"
uv pip install --quiet --only-binary :all: --python "$out/venv/bin/python" -r "$here/requirements.txt"
mkdir "$out/tree"
(cd "$src" && git ls-files --recurse-submodules -z | tar --null -T - -c) | tar -x -C "$out/tree"
cp "$here"/{argsort.patch,bytesort.patch,build.sh,layout.py,requirements.txt} "$out"
cd "$out/tree"
export PATH="$out/venv/bin:$PATH" CC=$gcc CXX=${gcc%gcc}g++
python vendored-meson/meson/meson.py setup build --prefix=/usr -Dbuildtype=release \
    -Dallow-noblas=true -Dblas=none -Dlapack=none >"$out/setup.log" 2>&1
name=$(python -c 'import sysconfig; print("_multiarray_umath" + sysconfig.get_config_var("EXT_SUFFIX"))')
# The second layout links another object first, which moves the code.
printf '__attribute__((used, aligned(64))) static int first(int x) { return x * 3 + 1; }\n' >"$out/first.c"
"$CC" -O2 -fPIC -c "$out/first.c" -o "$out/first.o"
made() { # the full command for a file, also if ninja passes it in another file
    ninja -C build -t compdb -x | python -c 'import json, sys
print(*(e["command"] for e in json.load(sys.stdin) if e["output"] == sys.argv[1]))' "$1"
}
# In each layout the functions of the sort's file begin at a fixed place in a cache line, the same
# in both arms. layout.py says why.
sort=numpy/_core/$name.p/src_npysort_npysort_methods.cpp.o
library() { # ARM OFFSET SUFFIX [OBJECT]
    local command
    python "$out/layout.py" "$2" <"$out/$1.s" >"$out/$1$3.place.s"
    "$CXX" -c "$out/$1$3.place.s" -o "$out/$1$3.o"
    command=$(made "numpy/_core/$name")
    command=${command/-o numpy\/_core\/$name /-o $out/numpy-$1$3.so ${4-} }
    (cd build && bash -c "${command/ $sort / $out/$1$3.o }")
    [ -s "$out/numpy-$1$3.so" ]
}
arm() {
    local command
    ninja -C build -j"${JOBS:-2}" >"$out/$1.log" 2>&1
    command=$(made "$sort")
    command=${command/ -c / -S }
    command=${command/-o $sort /-o $out/$1.s }
    (cd build && bash -c "${command/-MF $sort.d/-MF $out/$1.d}")
    library "$1" 48 ""
    library "$1" 16 -alt "$out/first.o"
}
arm stock
patch -p1 --quiet <"$out/argsort.patch"
patch -p1 --quiet <"$out/bytesort.patch"
arm radix
for alt in "" -alt; do
    python "$out/layout.py" check "$out"/numpy-{stock,radix}$alt.so "$out"/{stock,radix}.s
done
# The package has the tests of the patch. The driver puts an arm's library into it.
python vendored-meson/meson/meson.py install -C build --no-rebuild --quiet --destdir "$out/dest" >/dev/null
mv "$out"/dest/usr/lib*/python3.*/site-packages "$out/site"
rm -r "$out/dest"
cd "$out"
"$CC" --version | head -n 1 >compiler
sha256sum numpy-*.so argsort.patch bytesort.patch build.sh layout.py requirements.txt compiler >sums  # last. The driver and the tests need it
cat sums
