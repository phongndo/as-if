#!/bin/sh
# Compare the observed result to the same optimized caller without the plugin.
set -eu
dir=tests/llvm/adversarial
for variant in stock pass; do
    pipeline='default<O3>'
    if [ "$variant" = pass ]; then
        pipeline="function(as-if-explog),$pipeline"
    fi
    target="build/libm-$variant"
    opt -load-pass-plugin=build/AsIf.so -passes="$pipeline" -verify-each \
        -S "$dir/libm.ll" -o "$target.ll"
    clang -Wno-override-module -O2 -fno-builtin -fno-lto \
        "$dir/libm.c" "$target.ll" -lm -o "$target"
    "$target" >"$target.log"
done
cmp build/libm-stock.log build/libm-pass.log
cat build/libm-pass.log
