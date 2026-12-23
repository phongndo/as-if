#!/usr/bin/env bash
# Build NumPy main at 5515fbb2, then its core library once per arm and in two layouts.
#   benchmarks/numpy_accumulate/build.sh SRC
# SRC is a git checkout of that revision with its submodules. It is copied, not changed. It
# also needs the commit of pull request 33591: git fetch origin pull/33591/head
# Python, SciPy, pandas, xarray, scikit-image and Cython come from the nixpkgs that
# flake.lock pins. They are not rebuilt. OUT overrides build/numpy.
set -euo pipefail
src=$(realpath "$1") root=$PWD out=$(realpath -m "${OUT:-build/numpy}")
rev=5515fbb2f501cd4874fec539f539813f473d349f
pull=4e3d187f55ce31ffaf8583a9de781a2bb0d4e40e  # the open pull request, and where it left main
base=c8fa8d8b9a58d4286e5d6d8865da6011c46d45cf
[ "$(git -C "$src" rev-parse HEAD)" = $rev ]
[ -z "$(git -C "$src" status --porcelain --untracked-files=no)" ]
unset NIX_ENFORCE_NO_NATIVE
env=$(nix build --no-link --print-out-paths --impure --expr "with (builtins.getFlake \"${FLAKE:-$root}\").inputs.nixpkgs.legacyPackages.\${builtins.currentSystem};
  python3.withPackages (p: with p; [ numpy scipy pandas xarray scikit-image cython pytest hypothesis ])")
rm -rf "$out"
mkdir -p "$out/tree"
(cd "$src" && git ls-files --recurse-submodules -z | tar --null -T - -c) | tar -x -C "$out/tree"
ln -s "$env/bin/python3" "$out/python"
git -C "$src" diff $base $pull -- numpy/_core/src >"$out/register.patch"
cp benchmarks/numpy_accumulate/{accumulate.patch,build.sh} "$out"
cd "$out/tree"
export PATH="$env/bin:$PATH" CC=gcc CXX=g++
python3 vendored-meson/meson/meson.py setup build --prefix=/usr -Dbuildtype=release \
    -Dallow-noblas=true -Dblas=none -Dlapack=none >"$out/setup.log" 2>&1
name=$(python3 -c 'import sysconfig; print("_multiarray_umath" + sysconfig.get_config_var("EXT_SUFFIX"))')
# The second layout links another object first, which moves the code.
printf '__attribute__((used, aligned(64))) static int first(int x) { return x * 3 + 1; }\n' >"$out/first.c"
gcc -O2 -fPIC -c "$out/first.c" -o "$out/first.o"
link() { # the full link command, which ninja passes in a file
    ninja -C build -t compdb -x | python3 -c 'import json, sys
print(*(e["command"] for e in json.load(sys.stdin) if e["output"] == sys.argv[1]))' "$1"
}
arm() {
    local command
    ninja -C build -j"${JOBS:-2}" >"$out/$1.log" 2>&1
    cp "build/numpy/_core/$name" "$out/numpy-$1.so"
    command=$(link "numpy/_core/$name")
    command=${command/-o numpy\/_core\/$name /-o $out/numpy-$1-alt.so $out/first.o }
    (cd build && bash -c "$command")
    [ -s "$out/numpy-$1-alt.so" ]
}
arm stock
python3 vendored-meson/meson/meson.py install -C build --no-rebuild --quiet --destdir "$out/dest" >/dev/null
mv "$out"/dest/usr/lib*/python3.*/site-packages "$out/site"
rm -r "$out/dest"
patch -p1 --quiet <"$out/register.patch"
arm register
patch -p1 --quiet <"$out/accumulate.patch"
arm both
patch -p1 -R --quiet <"$out/register.patch"
arm lanes  # last, so that the tests find its source and objects
cd "$out"
sha256sum numpy-*.so -- *.patch build.sh >sums  # last. The driver and the tests need it
cat sums
