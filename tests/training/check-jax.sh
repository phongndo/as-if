#!/usr/bin/env bash
# Run after creating the MPFR planes and the independent math vectors.
set -euo pipefail
python=${PYTHON:-python3}
suite=kernels/tpu/asif_scilin_tpu.py
"$python" -B tests/cross/jax_words.py
for mode in split integer; do
    flags=()
    if [[ $mode == integer ]]; then flags=(--integer); fi
    "$python" -B "$suite" --reference build/scientific.words "${flags[@]}" \
        --json "build/scientific-$mode.json"
done
# Probability P[1,0] contributes to several other planes but is absent
# from the nine digests. Flip only its least significant bit.
"$python" -B - <<'PY'
from pathlib import Path
words = bytearray(Path("build/scientific.words").read_bytes())
probability = 3*1024 + 4096 + 64 + 4*4096
words[(probability+64)*4] ^= 1
Path("build/scientific-mutated.words").write_bytes(words)
PY
code=0
"$python" -B "$suite" --reference build/scientific-mutated.words \
    >build/scientific-jax-mutation.log 2>&1 || code=$?
test "$code" = 1
grep -F 'ValueError: P[64] got ' build/scientific-jax-mutation.log
