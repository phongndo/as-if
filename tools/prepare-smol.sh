#!/usr/bin/env bash
# SPDX-License-Identifier: (Apache-2.0 WITH LLVM-exception) OR MIT
# Run at the repository root after make smol-fetch llama-build.
set -euo pipefail
ll=.local/llama.cpp-9f7ebbcb92adac5dda02cd4ed6d92e3d796f4567
src=.local/refs/smol-bf16.gguf
dst=.local/refs/smol-q4_0.gguf
expected=dd00ccd6925c4ef847a70857c4c6f1aa9d52bd0ab726dafa26876cc4a4aa3307
if [[ -e "$dst" || -L "$dst" ]]; then
    echo "$expected  $dst" | sha256sum -c -
    exit 0
fi
echo "bef8c9b880a1e40adba98323a4faba8da69b7798df0af3c94a4ccddb528795ca  $src" | sha256sum -c -
tmp=$(mktemp -d .local/refs/as-if.XXXXXXXX)
trap 'rm -f -- "$tmp/prepare" "$tmp/q4.gguf" && rmdir "$tmp"' EXIT
clang -std=c11 -Wall -Wextra -Werror -O2 -I"$ll/include" -I"$ll/ggml/include" \
    "$(dirname "$0")/prepare-smol.c" -Lbuild/llama/bin -Wl,-rpath,"$PWD/build/llama/bin" \
    -lllama -o "$tmp/prepare"
"$tmp/prepare" "$src" "$tmp/q4.gguf"
echo "$expected  $tmp/q4.gguf" | sha256sum -c -
ln -T "$tmp/q4.gguf" "$dst"
