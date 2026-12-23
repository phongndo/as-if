#!/usr/bin/env bash
# Build CPython main at dd30705c, then its _statistics extension from the stock and from
# the patched source, with the flags of that build and in two layouts.
#   benchmarks/cpython/build.sh SRC
# SRC is an unpacked source archive of revision dd30705c61a7. It is copied, not changed.
# The drivers need ctypes, so libffi comes from the nixpkgs that flake.lock pins.
set -euo pipefail
src=$(realpath "$1") root=$PWD
grep -q 'PY_VERSION .*"3.16.0a3+dev"' "$src/Include/patchlevel.h"
(cd "$src" && sha256sum --check --quiet) <"$root/benchmarks/cpython/SHA256SUMS"
# The development shell describes its own Python, which the new one must not read.
unset NIX_ENFORCE_NO_NATIVE PYTHONPATH _PYTHON_SYSCONFIGDATA_NAME _PYTHON_HOST_PLATFORM
out=$root/build/cpython tree=$root/build/cpython/tree
# What this build reads, hashed before it is read.
sources=$(sha256sum benchmarks/cpython/{build.sh,SHA256SUMS,exact_sums.h,statistics.patch})
rm -rf "$out"
mkdir -p "$out"
cp -r "$src" "$tree"
chmod -R u+w "$tree"
cd "$tree"
ffi() { nix build --no-link --print-out-paths --inputs-from "${FLAKE:-$root}" "nixpkgs#libffi.$1"; }
dev=$(ffi dev) lib=$(ffi out)
LIBFFI_CFLAGS="-I$dev/include" LIBFFI_LIBS="-L$lib/lib -Wl,-rpath,$lib/lib -lffi" \
    ./configure -q CC=gcc >"$out/configure.log" 2>&1
make -j2 >"$out/make.log" 2>&1
compile=$(make -s --eval='show: ; @echo $(CC) $(PY_STDMODULE_CFLAGS) $(CCSHARED)' show)
# The second layout links another object first, which moves the code.
printf '__attribute__((used, aligned(64))) static int first(int x) { return x * 3 + 1; }\n' >"$out/first.c"
$compile -c "$out/first.c" -o "$out/first.o"
arm() {
    mkdir -p "$out/$1"
    cp Lib/statistics.py "$out/$1/"
    $compile -c Modules/_statisticsmodule.c -o "$out/$1/_statistics.o"
    gcc -shared "$out/$1/_statistics.o" -lm -o "$out/$1/_statistics-$1.so"
    gcc -shared "$out/first.o" "$out/$1/_statistics.o" -lm -o "$out/$1/_statistics-$1-alt.so"
}
arm stock
patch -p1 --quiet <"$root/benchmarks/cpython/statistics.patch"
arm patch
make -j2 >>"$out/make.log" 2>&1
./python -c 'import ctypes'
./python -m test test_statistics
# The tree keeps the stock module, so that both arms run in the same interpreter.
patch -p1 -R --quiet <"$root/benchmarks/cpython/statistics.patch"
make -j2 >>"$out/make.log" 2>&1
# The driver times nothing else than the files of this stamp: see stamp() in exact_moments.py.
# It comes last, so that a build that stopped has none.
cd "$root"
{
    echo "$sources"
    sha256sum build/cpython/tree/python build/cpython/{stock,patch}/{statistics.py,_statistics-*.so}
    find build/cpython/tree/build/lib.* -name '*.so' | LC_ALL=C sort | xargs sha256sum
} >"$out/stamp.new"
mv "$out/stamp.new" "$out/stamp"
echo "$(wc -l <"$out/stamp") files in $out/stamp"
