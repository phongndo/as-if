#!/usr/bin/env bash
# Run from the repository root in the cross shell. Inspect the final linked ELF.
set -euo pipefail
mkdir -p build/cross
cc=$(clang -print-prog-name=clang)
rv=("$cc" --target=riscv64-linux-gnu -march=rv64gcv -mabi=lp64d)
for test in dot2 vl twosum twoprod; do
    source=eft_dot2
    if [[ "$test" == vl ]]; then source=rmsnorm; fi
    if [[ "$test" == twosum ]]; then source=eft_twosum; fi
    if [[ "$test" == twoprod ]]; then source=eft_twoprod; fi
    out=build/cross/$test
    "${rv[@]}" -c kernels/riscv/"${source}_rvv.S" -o "$out-leaf.o"
    "${rv[@]}" -O2 -Wall -Wextra -Werror -DASIF_FREESTANDING -ffreestanding -ffp-contract=off \
        -fno-stack-protector -fno-vectorize -fno-slp-vectorize -msmall-data-limit=0 \
        -mno-relax -c "tests/cross/$test.c" -o "$out.o"
    ld.lld --no-relax -static -o "$out" "$out.o" "$out-leaf.o"
done
qemu-riscv64 --version | head -1
for vlen in 128 256 512; do
    for policy in false true; do
        cpu="rv64,v=true,vlen=$vlen,elen=64,vext_spec=v1.0,rvv_vl_half_avl=$policy"
        echo "$cpu (VLMAX, AVL, VL)"
        qemu-riscv64 -cpu "$cpu" build/cross/vl
        qemu-riscv64 -cpu "$cpu" build/cross/twosum
        qemu-riscv64 -cpu "$cpu" build/cross/twoprod >build/cross/twoprod.words
        diff -u tests/cross/twoprod.words build/cross/twoprod.words
        qemu-riscv64 -cpu "$cpu" build/cross/dot2 >build/cross/dot2.words
        diff -u tests/cross/rvv.words build/cross/dot2.words
    done
done
