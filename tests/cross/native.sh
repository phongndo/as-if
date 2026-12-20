#!/usr/bin/env bash
set -euo pipefail
case $(uname -m) in
    x86_64) source=kernels/x86_64/eft_dot2.S ;;
    arm64|aarch64) source=kernels/aarch64/eft_dot2_neon.S ;;
    *) echo 'Requires AVX-512F or AArch64' >&2; exit 1 ;;
esac
mkdir -p build/cross
clang -O2 -Wall -Wextra -Werror tests/cross/dot2.c "$source" -o build/cross/dot2-native
build/cross/dot2-native | tee build/cross/native.words
# The first line records initial FP control/status. NaN selection is target-specific.
if [[ $# -eq 1 ]]; then diff -u "tests/cross/$1.words" build/cross/native.words; fi
twosum=${source/eft_dot2/eft_twosum}
clang -O2 -Wall -Wextra -Werror tests/cross/twosum.c "$twosum" -o build/cross/twosum-native
build/cross/twosum-native
