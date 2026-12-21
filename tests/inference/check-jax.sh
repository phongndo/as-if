#!/bin/sh
# Optional offline CPU comparison. Both pinned input files must exist.
set -eu
python=${PYTHON:-python3}
export JAX_PLATFORMS=cpu OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
export XLA_FLAGS=--xla_cpu_enable_fast_math=false
test -x build/smol-words
"$python" -OB tests/inference/quantize.py
"$python" -OB tests/cross/q4_jax.py --explore
"$python" -OB kernels/tpu/asif_tpu_v6e.py --json build/jax-inference.json
for variant in q4_0 bf16; do
    prefix="build/jax-$variant"
    "$python" -OB kernels/tpu/asif_smol_tpu.py --gguf ".local/refs/smol-$variant.gguf" \
        --trace-prefix "$prefix" --json "$prefix.json"
    python3 -B tests/inference/replay.py --compare "$prefix-seq.words" "$prefix-bat.words"
done
# Mutation checks must survive python -O. Change the first reference only.
"$python" -OB - <<'PY'
import sys
sys.path.insert(0,"kernels/tpu")
import asif_tpu_v6e as suite
suite.CANONICAL_HASHES["online_softmax_2048"] ^= 1
try:
    suite.run_jax_tpu_suite(None)
except ValueError as e:
    if not str(e).startswith("Softmax:"):
        raise
    print("rejected changed softmax reference")
else:
    raise ValueError("accepted changed softmax reference")
PY
