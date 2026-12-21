#!/usr/bin/env bash
# x86-64. Reproduce only against the archived tree. Run from the checkout root.
set -euo pipefail
ref=.local/refs/smol-q4_0.gguf
echo "dd00ccd6925c4ef847a70857c4c6f1aa9d52bd0ab726dafa26876cc4a4aa3307  $ref" | sha256sum --check
mkdir -p build
tmp=$(mktemp -d build/inference.XXXXXXXX)
trap 'rm -rf "$tmp"' EXIT
git archive 75a79f767b7779d53a85dfc01bfbd352a951f669 \
    kernels/x86_64 kernels/cuda/asif_smol_cuda.cu tests/kernels/llm_paged_attn.c |
    tar -C "$tmp" -xf -
python3 -B tests/inference/history.py "$tmp"
clang -c "$tmp/kernels/x86_64/rmsnorm.S" -o "$tmp/rmsnorm.o"
for driver in observed rescored; do
    env -u NIX_ENFORCE_NO_NATIVE clang -std=c11 -Wall -Wextra -Werror -O3 \
        -fno-fast-math -ffp-contract=off -fno-lto -march=native -pthread \
        "$tmp/tests/kernels/$driver.c" "$tmp/rmsnorm.o" -lm -o "$tmp/$driver"
    echo "$driver"
    "$tmp/$driver" "$ref" | grep -E '^(request=|  logits:)'
done
clang++ -x c++ -std=c++17 -DASIF_HOST_ONLY -O3 -fno-fast-math -ffp-contract=off \
    "$tmp/kernels/cuda/corrupt.cu" -lm -o "$tmp/corrupt"
"$tmp/corrupt" "$ref" | grep -E '^(corrupt|HASHES|B1_VS_B41)'
