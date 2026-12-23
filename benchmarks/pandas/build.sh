#!/usr/bin/env bash
# Install pandas 3.1.2 from its wheel, and build its module pandas._libs.algos again:
# unchanged (again), with the functions of shared_corr.pyx (pass), and with them at
# another place in the module (pass-alt). Flags are those of pandas' own release build,
# for plain x86-64. Its wheels come from GCC 14.2.1 and Cython 3.3.2. This uses GCC 14.
# Needs the network once. The source is checked against its sha256.
set -euo pipefail
here=$PWD/benchmarks/pandas out=$PWD/build/pandas
unset NIX_ENFORCE_NO_NATIVE
# GCC14 may name the compiler, for a tree without the flake.
cc=${GCC14:-$(nix build --no-link --print-out-paths --inputs-from . nixpkgs#gcc14)/bin/gcc}
mkdir -p "$out"
rm -f "$out/stamp"
sources=$(sha256sum benchmarks/pandas/{build.sh,graft.py,requirements.txt,shared_corr.pyx})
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
cp "$libs/algos.pyx" "$out/algos-again.pyx"
python3 -B "$here/graft.py" "$out/algos-again.pyx" "$out/algos-pass.pyx"
python3 -B "$here/graft.py" "$out/algos-again.pyx" "$out/algos-pass-alt.pyx" end
mkdir "$out/tree/gen"
for f in algos_take_helper algos_common_helper khash_for_primitive_helper; do
    "$py" "$out/tree/generate_pxi.py" "$libs/$f.pxi.in" -o "$out/tree/gen"
done
cp "$("$py" -c 'import pandas._libs.algos as a; print(a.__file__)')" "$out/algos-stock.so"
# The wheel links a version of moments_reduce that needs xsimd. corr does not call it.
"$(dirname "$cc")/g++" -std=c++20 -O3 -DNDEBUG -fPIC -I"$libs/include" -c "$libs/simd/moments_scalar.cpp" -o "$out/moments.o"
for arm in again pass pass-alt; do
    cp "$out/algos-$arm.pyx" "$libs/algos.pyx"
    (cd "$out/tree" && "$py" -m cython -3 --include-dir gen -X always_allow_keywords=true \
        pandas/_libs/algos.pyx -o "$out/algos-$arm.c")
    # shellcheck disable=SC2086
    "$cc" -std=c17 -O3 -DNDEBUG -DNPY_NO_DEPRECATED_API=0 -DCYTHON_USE_TYPE_SPECS=1 \
        -DNPY_TARGET_VERSION=NPY_1_21_API_VERSION -fPIC -shared $includes -I"$libs/include" \
        "$out/algos-$arm.c" "$out/moments.o" -lm -o "$out/algos-$arm.so"
done
rm -rf "$out/tree"
for arm in again pass pass-alt; do "$py" -c "import ctypes, os, sys; ctypes.CDLL(sys.argv[1], os.RTLD_NOW)" "$out/algos-$arm.so"; done
"$cc" --version | head -n 1 > "$out/compiler"
# The driver refuses modules or sources that differ from this list. The hashes of the
# sources are from the start, and the sources must still have them.
sha256sum --quiet -c - <<< "$sources"
{
    echo "$sources"
    sha256sum build/pandas/compiler build/pandas/algos-{stock,again,pass,pass-alt}.so
} > "$out/stamp.new"
mv "$out/stamp.new" "$out/stamp"
echo "built for $suffix"
cat "$out/stamp"
