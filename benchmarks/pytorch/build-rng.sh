#!/usr/bin/env bash
# Install the unmodified PyTorch CPU wheel into build/torch-rng and compile its patched random kernels
# next to it as a Python module, in two link orders. Needs uv, network access on the first run, and GCC:
#   direnv exec . benchmarks/pytorch/build-rng.sh
# OUT overrides build/torch-rng. HEADERS overrides the patched headers (the tests plant defects there).
# The last step writes rng.sha256 with the hashes of the sources and modules. The driver refuses to run
# without it or if a file differs. A build with other headers or flags gets none.
set -euo pipefail
here=$(realpath "$(dirname "$0")") out=$(realpath -m "${OUT:-build/torch-rng}")
wheel="https://download-r2.pytorch.org/whl/cpu/torch-2.16.0%2Bcpu-cp313-cp313-manylinux_2_28_x86_64.whl"
sha=fc57e4c0ab24a187090e631e778c9519cdd3ed2ebf8950444e3daa8648ee2595
python=$out/venv/bin/python to=${MODULES:-$out}
rm -f "$to/rng.sha256"
sources=$(cd "$here" && sha256sum BlockRandom.h block_random.patch build-rng.sh rng_kernels.cpp rng_kernels.h rng_module.cpp)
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
    patch -s -p1 -d "$headers" <"$here/block_random.patch"
    cp "$here/BlockRandom.h" "$headers/ATen/native/cpu/"
fi
flags=(-std=gnu++20 -O3 -DNDEBUG -fPIC -fopenmp -fvisibility=hidden -Wall -Wextra -Wno-unknown-pragmas
    -DHAVE_AVX2_CPU_DEFINITION -DHAVE_AVX512_CPU_DEFINITION "-I$headers" "-I$here" -isystem "$torch/include"
    -isystem "$("$python" -c 'import sysconfig; print(sysconfig.get_path("include"))')")
objects=$(mktemp -d "$out/objects.XXXX")
trap 'rm -rf "$objects"' EXIT
compile() { "${CXX:-g++}" "${flags[@]}" "${@:3}" -c "$here/$1" -o "$objects/$2.o"; }
# The flags of cmake/Codegen.cmake for each capability
compile rng_kernels.cpp default -DCPU_CAPABILITY=DEFAULT -DCPU_CAPABILITY_DEFAULT ${EXTRA:-} &
compile rng_kernels.cpp avx2 -DCPU_CAPABILITY=AVX2 -DCPU_CAPABILITY_AVX2 -mavx2 -mfma -mf16c \
    -mno-avx256-split-unaligned-load -mno-avx256-split-unaligned-store ${EXTRA:-} &
wait -n
wait -n
compile rng_kernels.cpp avx512 -DCPU_CAPABILITY=AVX512 -DCPU_CAPABILITY_AVX512 -mavx512f -mavx512bw -mavx512vl \
    -mavx512dq -mfma -mf16c ${EXTRA:-} &
compile rng_module.cpp module &
wait -n
wait -n
link() {
    "${CXX:-g++}" -shared -fopenmp -o "$to/$1" "${@:2}" "$torch/lib/libgomp.so.1" -L"$torch/lib" -ltorch_cpu -lc10
}
link rng.so "$objects/module.o" "$objects/default.o" "$objects/avx2.o" "$objects/avx512.o"
link rng-alt.so "$objects/avx512.o" "$objects/avx2.o" "$objects/default.o" "$objects/module.o"
[ -z "${HEADERS:-}${EXTRA:-}" ] || exit 0
{
    echo "# $("${CXX:-g++}" --version | sed -n 1p)"
    echo "$sources"
    (cd "$to" && sha256sum rng.so rng-alt.so)
} >"$to/rng.sha256"
cat "$to/rng.sha256"
