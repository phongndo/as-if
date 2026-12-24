#!/usr/bin/env bash
# Install LightGBM 4.7.0 from its wheel, and build its library again from the source of the
# release: unchanged (again) and with blocks.patch (pass). The -alt libraries have the same objects
# at other places in memory. trap is pass with an error at the start of the new code. Then
# train the models. Flags are those of the release, for plain x86-64. Its wheel comes from GCC 12.2.1. This
# uses GCC 14. `build.sh main` also builds LightGBM main at cb69ca3e, without and with the same patch,
# and fetches the tests of 4.7.0, for tests/lightgbm_predict.py. `build.sh lleaves` adds
# lleaves and treelite for compilers.py. Needs the network once. An interrupted build goes on when repeated.
set -euo pipefail
here=benchmarks/lightgbm out=build/lightgbm jobs=${JOBS:-2}
unset NIX_ENFORCE_NO_NATIVE
# GCC14 may name the compiler, for a tree without the flake.
cc=${GCC14:-$(nix build --no-link --print-out-paths --inputs-from . nixpkgs#gcc14.out)/bin/gcc}
cxx=$(dirname "$cc")/g++
mkdir -p "$out"
rm -f "$out/stamp"
sources=$(sha256sum "$here"/{build.sh,blocks.patch,changed.py,jumps.py,models.py,models.sha256,requirements.txt})
inputs="$(sha256sum "$here"/{build.sh,blocks.patch}) $cc"
if [ "$(cat "$out/inputs" 2>/dev/null)" != "$inputs" ]; then
    rm -rf "$out"/{tree,objects}-*
    echo "$inputs" >"$out/inputs"
fi
[ -x "$out/venv/bin/python" ] || uv venv --no-project --python "$(command -v python3)" "$out/venv"
uv pip install --only-binary :all: --python "$out/venv/bin/python" -r "$here/requirements.txt"
py=$out/venv/bin/python
tar=$out/lightgbm-4.7.0.tar.gz
[ -f "$tar" ] || curl -fsSL -o "$tar" https://files.pythonhosted.org/packages/source/l/lightgbm/lightgbm-4.7.0.tar.gz
echo "f8e20f682c9aabd000bcf4a7ed8aa6f473c1adfecccae34ec24e823d156f4af0  $tar" | sha256sum -c -

tree() { # tree-$1 from a function that fills the folder, complete or not there
    [ -d "$out/tree-$1" ] && return
    rm -rf "$out/part" && mkdir "$out/part"
    "${@:2}" "$out/part"
    mv "$out/part" "$out/tree-$1"
}
release() { tar -xzf "$tar" -C "$1" --strip-components=1; }
revision() { # a commit names its files, so git checks them
    git -C "$2" init -q
    git -C "$2" fetch -q --depth 1 https://github.com/lightgbm-org/LightGBM "$1"
    git -C "$2" checkout -q FETCH_HEAD
    rm -rf "$2"/{.git,external_libs}
    cp -r "$out/tree-again/external_libs" "$2/"
}
patched() {
    cp -r "$1/." "$2"
    patch -d "$2" -p1 --fuzz=0 --quiet <"$here/blocks.patch"
}
objects() { # of tree-$1. Error messages name files, so their names must not depend on the arm.
    local flags=-fmacro-prefix-map=$PWD/$out/tree-$1/=
    [ -f "$out/objects-$1/build.ninja" ] || cmake -G Ninja -S "$out/tree-$1" -B "$out/objects-$1" \
        -DCMAKE_BUILD_TYPE=Release -D__BUILD_FOR_PYTHON=ON -DBUILD_CLI=OFF -DCMAKE_EXPORT_COMPILE_COMMANDS=ON \
        -DCMAKE_C_COMPILER="$cc" -DCMAKE_CXX_COMPILER="$cxx" -DCMAKE_CXX_FLAGS="$flags" >"$out/cmake-$1.log"
    ninja -C "$out/objects-$1" -j "$jobs" --quiet lightgbm_objs lightgbm_capi_objs nanoarrow_static
}
link() { # link NAME ARM: the objects of ARM as lib-NAME.so, those of a new file last
    local list
    list=$(cd "$out/objects-$2" && find . -name '*.cpp.o' | sort)
    list=$(grep -v block_predictor <<<"$list"; grep block_predictor <<<"$list" || true)
    if [[ $1 = *-alt ]]; then
        list=$(sed 's|^.*/gbdt_prediction.cpp.o$|../fill32.o\n&|; 1s|^|../fill2112.o\n|' <<<"$list")
    fi
    mapfile -t list <<<"$list"
    (cd "$out/objects-$2" && "$cxx" -shared -fopenmp "${list[@]}" \
        "$(find . -name 'libnanoarrow_static.a')" -o "../lib-$1.so")
}
tree again release
tree pass patched "$out/tree-again"
objects again
objects pass
# Most objects ask for a multiple of 64 bytes, so modulo 64 their functions have one place only. In the -alt
# libraries everything moves by 2112 bytes, to another place in its page, and the old walk by 32 more.
for size in 32 2112; do
    echo ".text; .balign $((size == 32 ? 32 : 64)); .fill $size, 1, 0xcc; .section .note.GNU-stack" >"$out/fill$size.s"
    "$cc" -c "$out/fill$size.s" -o "$out/fill$size.o"
done
cp "$("$py" -c 'import lightgbm.libpath as p; print(p._find_lib_path()[0])')" "$out/lib-stock.so"
for arm in again pass; do
    link "$arm" "$arm"
    link "$arm-alt" "$arm"
done
# The same file twice shows the noise of a comparison.
cp "$out/lib-again.so" "$out/lib-twin.so"
cp "$out/lib-again-alt.so" "$out/lib-twin-alt.so"
start() { echo $((0x$(nm -C "$out/lib-$1.so" | grep -F "$2" | grep -v "\.cold" | head -n 1 | cut -d ' ' -f 1) % $3)); }
for place in "again 64 GBDT::PredictRaw(" "pass 64 GBDT::PredictRaw(" "again 4096 Booster::Predict(" \
    "pass 4096 Booster::Predict(" "pass 4096 BlockPredictor::Descend<false, false>("; do
    read -r arm size name <<<"$place"
    first=$(start "$arm" "$name" "$size") second=$(start "$arm-alt" "$name" "$size")
    echo "$arm: $name starts at $first, in the other library at $second, modulo $size"
    [ "$first" != "$second" ]
done
# GCC turned an earlier form of the walk into a branch on the data, and half of the gain was gone.
python3 -B "$here/jumps.py" objdump "$(find "$out/objects-pass" -name block_predictor.cpp.o)"
# An error instead of the new code shows which calls reach it.
rm -rf "$out/objects-trap" && cp -r "$out/objects-pass" "$out/objects-trap"
python3 -B - "$out" <<'EOF'
import json, shlex, subprocess, sys
from pathlib import Path

out = Path(sys.argv[1])
[entry] = [e for e in json.loads((out / "objects-pass/compile_commands.json").read_text())
           if e["file"].endswith("block_predictor.cpp")]
source = Path(entry["file"])
start = "  const int num_shares = OMP_NUM_THREADS();\n"
text = source.read_text()
if text.count(start) != 1:
    raise ValueError("no place for the trap")
trap = source.with_name("trap.cpp")
trap.write_text(text.replace(start, '  Log::Fatal("trap");\n' + start))
command = shlex.split(entry["command"])
command = [str(trap) if part == entry["file"] else part for part in command]
subprocess.run(command, check=True, cwd=(out / "objects-trap").resolve())
trap.unlink()
EOF
link trap trap
rm -rf "$out/objects-trap"
python3 -B "$here/changed.py" "$out/objects-again" "$out/objects-pass" >"$out/changed"

if [[ " $* " = *" lleaves "* ]]; then # its last release, 1.3.0, does not run with this llvmlite
    uv pip install --python "$py" --target "$out/compilers" --no-deps llvmlite==0.47.0 treelite==5.0.0 \
        "lleaves @ git+https://github.com/siboehm/lleaves@9ef0721283af6bf57b38380ab9af9553fa237bb3"
fi
if [[ " $* " = *" main "* ]]; then
    tree main revision cb69ca3e41bd68336eac76bc87e9a854455db515
    tree main-pass patched "$out/tree-main"
    tree tests revision 8f7036f03627054d5a54a6f965b13f4b9ff2cb63
    for arm in main main-pass; do
        objects "$arm"
        link "$arm" "$arm"
    done
fi
mkdir -p "$out/models"
while read -r name number; do # models.py checks them
    [ -f "$out/models/$name" ] && continue
    curl -fsSL -o "$out/models/part" "https://ndownloader.figshare.com/files/$number"
    mv "$out/models/part" "$out/models/$name"
done <<<"covtype.data.gz 5976039
cal_housing.tgz 5976036"
"$py" -B "$here/models.py" "$out/models" "$jobs"
(cd "$out/models" && sha256sum --quiet -c -) <"$here/models.sha256"

"$cc" --version | head -n 1 >"$out/compiler"
# The stamp: which sources, compiler, libraries and models belong together. The hashes of the
# sources are from the start, and the sources must still have them.
sha256sum --quiet -c - <<<"$sources"
{
    echo "$sources"
    sha256sum "$out"/{changed,compiler} "$out"/lib-{stock,again,again-alt,pass,pass-alt,twin,twin-alt,trap}.so "$out"/models/{*.txt,rows-*.npy}
} >"$out/stamp.new"
mv "$out/stamp.new" "$out/stamp"
cat "$out/changed" "$out/stamp"
