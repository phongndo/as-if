#!/usr/bin/env bash
# Install the unmodified PyTorch CPU wheel into build/torch-rng and compile its patched random kernels
# next to it as a Python module, in two link orders. The module also holds PyTorch's own source, compiled
# in the same way, as a second baseline. Needs uv, Nix, and network access on the first run:
#   direnv exec . benchmarks/pytorch/build-rng.sh
# The flags are those that torch.__config__.show() prints for the wheel. Nix's compiler adds others, for
# example a check of the stack and cleared registers. They are taken back here, and plain.py looks at
# the finished modules. The one warning turned off comes from PyTorch's SmallVector.h. The wheel is built with
# GCC 13, and another version gives other loops. GXX13 may name the compiler, for a tree without the flake.
# OUT overrides build/torch-rng. For the tests, HEADERS overrides the patched headers, EXTRA adds flags, MODULES is
# where the modules go, and REUSE names objects of the real build that are linked again as they are.
# The last step writes rng.sha256 with the hashes of the sources and modules. The driver refuses to run
# without it or if a file differs. A build for a test gets none.
set -euo pipefail
here=$(realpath "$(dirname "$0")") out=$(realpath -m "${OUT:-build/torch-rng}")
wheel="https://download-r2.pytorch.org/whl/cpu/torch-2.16.0%2Bcpu-cp313-cp313-manylinux_2_28_x86_64.whl"
sha=fc57e4c0ab24a187090e631e778c9519cdd3ed2ebf8950444e3daa8648ee2595
python=$out/venv/bin/python to=${MODULES:-$out}
export NIX_HARDENING_ENABLE=
unset NIX_CFLAGS_COMPILE NIX_CFLAGS_LINK NIX_LDFLAGS NIX_ENFORCE_NO_NATIVE
# Not CXX: the shell sets it to Clang, which refuses the two flags about split loads and stores.
cxx=${GXX13:-$(nix build --no-link --print-out-paths --inputs-from "$here/../.." nixpkgs#gcc13.out)/bin/g++}
rm -f "$to/rng.sha256"
sources=$(cd "$here" && sha256sum BlockRandom.h block_random.patch build-rng.sh plain.py rng_kernels.cpp rng_kernels.h rng_module.cpp)
if [ ! -x "$python" ]; then
    mkdir -p "$out"
    uv venv --python 3.13 "$out/venv"
    uv pip install --python "$python" "torch @ $wheel#sha256=$sha" numpy==2.5.5 transformers==5.27.1
fi
torch=$("$python" -c 'import torch, pathlib; print(pathlib.Path(torch.__file__).parent)')
headers=${HEADERS:-$out/headers}
if [ -z "${HEADERS:-}" ]; then
    rm -rf "$headers"
    for f in ATen/CPUGeneratorImpl.h ATen/core/MT19937RNGEngine.h ATen/native/cpu/DistributionTemplates.h; do
        install -D -m 644 "$torch/include/$f" "$headers/$f"
    done
    patch -s -p1 --fuzz=0 -d "$headers" <"$here/block_random.patch"
    cp "$here/BlockRandom.h" "$headers/ATen/native/cpu/"
fi
flags=(-std=gnu++20 -DNDEBUG -O2 -fPIC -faligned-new -fno-math-errno -fno-trapping-math -O3 -fopenmp
    -fvisibility=hidden -fvisibility-inlines-hidden -fomit-frame-pointer -momit-leaf-frame-pointer -mtls-dialect=gnu
    -Wall -Wextra -Wno-unknown-pragmas -Wno-maybe-uninitialized -DHAVE_AVX2_CPU_DEFINITION -DHAVE_AVX512_CPU_DEFINITION
    "-ffile-prefix-map=$headers=headers" "-ffile-prefix-map=$here=." "-ffile-prefix-map=$torch/include=torch"
    "-I$here" -isystem "$torch/include"
    -isystem "$("$python" -c 'import sysconfig; print(sysconfig.get_path("include"))')")
objects=$(mktemp -d "$out/objects.XXXX")
trap 'rm -rf "$objects"' EXIT
compile() { # source, object, flags
    local which="-I$headers"
    [[ $2 != own_* ]] || which=-DRNG_KERNELS=rng_own_ # the wheel's headers
    if [[ " ${REUSE:-} " == *" $2 "* ]]; then
        cp "$out/objects/$2.o" "$objects/$2.o"
    else
        "$cxx" "$which" "${flags[@]}" "${@:3}" ${EXTRA:-} -c "$here/$1" -o "$objects/$2.o"
    fi
}
# The flags of cmake/Codegen.cmake for each capability
for tree in "" own_; do
    compile rng_kernels.cpp ${tree}default -DCPU_CAPABILITY=DEFAULT -DCPU_CAPABILITY_DEFAULT &
    compile rng_kernels.cpp ${tree}avx2 -DCPU_CAPABILITY=AVX2 -DCPU_CAPABILITY_AVX2 -mavx2 -mfma -mf16c \
        -mno-avx256-split-unaligned-load -mno-avx256-split-unaligned-store &
    wait -n
    wait -n
done
compile rng_kernels.cpp avx512 -DCPU_CAPABILITY=AVX512 -DCPU_CAPABILITY_AVX512 -mavx512f -mavx512bw -mavx512vl \
    -mavx512dq -mfma -mf16c &
compile rng_module.cpp module &
wait -n
wait -n
link() {
    "$cxx" -shared ${EXTRA:-} -o "$to/$1" "${@:2}" -L"$torch/lib" -ltorch_cpu -lc10
}
link rng.so "$objects"/{module,default,avx2,avx512,own_default,own_avx2}.o
link rng-alt.so "$objects"/{own_avx2,own_default,avx512,avx2,default,module}.o
[ -z "${HEADERS:-}${EXTRA:-}" ] || exit 0
rm -rf "$out/objects"
cp -r "$objects" "$out/objects"
"$python" -B "$here/plain.py" "$torch/lib/libtorch_cpu.so" "$to/rng.so" "$to/rng-alt.so"
(cd "$here" && sha256sum --quiet -c - <<<"$sources")
{
    echo "# $("$cxx" --version | sed -n 1p)"
    echo "$sources"
    (cd "$to" && sha256sum rng.so rng-alt.so)
} >"$to/rng.sha256"
cat "$to/rng.sha256"
