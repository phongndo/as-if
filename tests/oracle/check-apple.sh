#!/bin/sh
# From the checkout root on Apple silicon, using the reference file from z.
set -eu
test "$#" -le 1
vectors=${1:-build/oracle.vectors}
test -s "$vectors"
mkdir -p build
for variant in scalar neon metal; do
    case "$variant" in
        scalar) flags=-DSCALAR ;;
        neon) flags=-mcpu=native ;;
        metal) flags= ;;
    esac
    if [ "$variant" = metal ]; then
        clang -O2 -Wall -Wextra -Werror -fobjc-arc -framework Foundation \
            -framework Metal tests/oracle/metal.m -o build/oracle-metal
    else
        clang -std=c11 -O2 -Wall -Wextra -Werror -fno-fast-math -ffp-contract=off \
            -fno-lto "$flags" tests/oracle/simd.c -lm -o "build/oracle-$variant"
    fi
done
status=0
for variant in scalar neon metal; do
    "build/oracle-$variant" <"$vectors" >"build/$variant.log" || status=1
    head -1 "build/$variant.log"
    tail -1 "build/$variant.log"
done
exit "$status"
