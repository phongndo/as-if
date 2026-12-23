#!/usr/bin/env bash
# Install pandas 3.1.2 from its wheel, and build its module pandas._libs.algos again,
# unchanged (algos-again), and shared_corr.pyx beside it (corr-pass). The -alt modules are
# the same with every function aligned to 64 bytes. Flags are those of pandas' own release build,
# for plain x86-64. Its wheels come from GCC 14.2.1 and Cython 3.3.2. This uses GCC 14.
# Needs the network once. The source is checked against its sha256.
set -euo pipefail
here=$PWD/benchmarks/pandas out=$PWD/build/pandas
unset NIX_ENFORCE_NO_NATIVE
# GCC14 may name the compiler, for a tree without the flake.
cc=${GCC14:-$(nix build --no-link --print-out-paths --inputs-from . nixpkgs#gcc14.out)/bin/gcc}
mkdir -p "$out"
rm -f "$out/stamp"
sources=$(sha256sum benchmarks/pandas/{build.sh,requirements.txt,shared_corr.pyx})
[ -x "$out/venv/bin/python" ] || uv venv --no-project --python "$(command -v python3)" "$out/venv"
uv pip install --only-binary :all: --python "$out/venv/bin/python" -r "$here/requirements.txt"
py=$out/venv/bin/python
tar=$out/pandas-3.1.2.tar.gz
[ -f "$tar" ] || curl -fsSL -o "$tar" https://files.pythonhosted.org/packages/source/p/pandas/pandas-3.1.2.tar.gz
echo "66c6613dbc2b5e47c1e716d8b74e78849e19ec8ef61b60d4752e725bf61e758b  $tar" | sha256sum -c -
rm -rf "$out/tree" && mkdir "$out/tree"
tar -xzf "$tar" -C "$out/tree" --strip-components=1

suffix=$("$py" -c 'import sysconfig; print(sysconfig.get_config_var("EXT_SUFFIX"))')
includes=$("$py" -c 'import numpy, sysconfig; print("-I" + numpy.get_include(), "-I" + sysconfig.get_path("include"))')
libs=$out/tree/pandas/_libs
mkdir "$out/tree/gen"
for f in algos_take_helper algos_common_helper khash_for_primitive_helper; do
    "$py" "$out/tree/generate_pxi.py" "$libs/$f.pxi.in" -o "$out/tree/gen"
done
cp "$("$py" -c 'import pandas._libs.algos as a; print(a.__file__)')" "$out/algos-stock.so"
# The wheel links a version of moments_reduce that needs xsimd. corr does not call it.
"$(dirname "$cc")/g++" -std=c++20 -O3 -DNDEBUG -fPIC -I"$libs/include" -c "$libs/simd/moments_scalar.cpp" -o "$out/moments.o"
cythonize=("$py" -m cython -3 -X always_allow_keywords=true)
(cd "$out/tree" && "${cythonize[@]}" --include-dir gen pandas/_libs/algos.pyx -o "$out/algos-again.c")
"${cythonize[@]}" --module-name corr "$here/shared_corr.pyx" -o "$out/corr-pass.c"
# shellcheck disable=SC2206
compile=("$cc" -std=c17 -O3 -DNDEBUG -DNPY_NO_DEPRECATED_API=0 -DCYTHON_USE_TYPE_SPECS=1
    -DNPY_TARGET_VERSION=NPY_1_21_API_VERSION -fPIC -shared $includes -I"$libs/include")
for place in "" -alt; do
    align=${place:+-falign-functions=64}
    "${compile[@]}" ${align:+"$align"} "$out/algos-again.c" "$out/moments.o" -lm -o "$out/algos-again$place.so"
    "${compile[@]}" ${align:+"$align"} "$out/corr-pass.c" -lm -o "$out/corr-pass$place.so"
done
# The two places of a loop must differ modulo 64, or the second would show nothing new.
start() {
    local at
    at=$(nm "$out/$1.so" | awk -v name="$2" '$3 ~ "^__pyx_pw_.*" name "$" { print $1 }')
    echo $((0x$at % 64))
}
for pair in "algos-again _9nancorr" "corr-pass nancorr_many" "corr-pass nancorr_spearman"; do
    read -r module name <<< "$pair"
    first=$(start "$module" "$name") second=$(start "$module-alt" "$name")
    echo "$module $name starts at $first and $second modulo 64"
    [ "$first" != "$second" ]
done
rm -rf "$out/tree"
modules=("$out"/{algos-again,algos-again-alt,corr-pass,corr-pass-alt}.so)
for module in "${modules[@]}"; do "$py" -c "import ctypes, os, sys; ctypes.CDLL(sys.argv[1], os.RTLD_NOW)" "$module"; done
"$cc" --version | head -n 1 > "$out/compiler"
# The driver refuses modules or sources that differ from this list. The hashes of the
# sources are from the start, and the sources must still have them.
sha256sum --quiet -c - <<< "$sources"
{
    echo "$sources"
    sha256sum build/pandas/{compiler,algos-stock.so,algos-again.so,algos-again-alt.so,corr-pass.so,corr-pass-alt.so}
} > "$out/stamp.new"
mv "$out/stamp.new" "$out/stamp"
echo "built for $suffix"
cat "$out/stamp"
