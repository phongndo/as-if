# LayerNorm and GroupNorm with a fixed reduction order

LayerNorm output bits depend on three choices: how the variance is formed,
the order of the sums, and how the reciprocal square root is rounded. This
kernel fixes all three. It uses two passes, 32 accumulator lanes with a
five-level summation tree, and the project's
[binary32 reciprocal square root](rsqrt-cr.md).

No archived timing exists for this kernel.

## What Lean proves

Statements in [`LayerNorm.lean`](../AsIf/Optimizations/LayerNorm.lean) use
binary32 round to nearest even.

- `onepass_var_catastrophic_cancellation`: for inputs 4096 and 4097, the
  rounded mean of squares and the rounded square of the mean are the same
  word, `4b800800`, so `E[x²] - E[x]²` returns zero. The two-pass formula
  returns `3e800000`, which is 0.25. That this is the exact variance is a
  hand calculation, not part of the theorem.
- `var_order_drift_counterexample`: `(2²⁴ + 1) + 1` rounds to `4b800000` and
  `2²⁴ + (1 + 1)` to `4b800001`.
- `lnSum32_append` and `lnVar32_append` say that a left fold over two
  concatenated block lists is the fold over the second started from the
  fold over the first. Carry the lane state in block order. In the
  variance pass both chunks must use the same fixed mean. Recomputing
  a mean per chunk breaks the premise. No theorem states that the
  whole normalized row is unchanged by a split.
- `layerNormBatch_invariant` and `groupNorm_group_independent` are facts
  about mapping a fixed row function over a list. The reciprocal square root
  is a supplied function in these definitions.

## The two leaves

| Pass | x86-64 AVX-512F | AArch64 NEON | RISC-V RVV 1.0 |
|---|---|---|---|
| Sum | [`as_if_layernorm_sum32_loop`](../kernels/x86_64/layernorm.S) | [`as_if_layernorm_sum_neon_loop`](../kernels/aarch64/layernorm_neon.S) | [`as_if_layernorm_sum_rvv_step`](../kernels/riscv/layernorm_rvv.S) |
| Centered squares | `as_if_layernorm_var32_loop` | `as_if_layernorm_var_neon_loop` | `as_if_layernorm_var_rvv_step` |

`sum32_loop_correct` and `var32_loop_correct` in
[`AsIf/X86/LayerNorm.lean`](../AsIf/X86/LayerNorm.lean) decode the x86 bytes
and prove, for any block count, that the loop returns, preserves what the ABI
requires, writes only the accumulator and stores the specified fold. They
assume readable and writable buffers, no address wraparound and an
accumulator disjoint from the return slot. The
[NEON](../AsIf/AArch64/LayerNormNEON.lean) and
[RVV](../AsIf/RISCV/LayerNormRVV.lean) modules prove the matching results for
their leaves. The RVV leaf handles one strip.

`three_isa_layernorm_sum_equiv` and `three_isa_layernorm_var_equiv` compare
one lane operation. They need a finite accumulator and input, and for the
second pass a finite mean and a finite rounded difference. The NEON and RVV
formulas are the same definition, so that half holds by `rfl`. NaN bits on
real hardware are outside these theorems. See
[the cross-CPU audit](cross-audit.md) and
[multi-architecture coverage](multi-arch.md).

The affine step, tree reduction, square root and GroupNorm driver are tested,
not proved against machine code.

## Checks

[The CPU test](../tests/kernels/llm_layernorm.c) compares the SIMD kernel
with its scalar definition. On the Ryzen 9 9950X:

| Workload | Hash | Words that differ |
|---|---|---:|
| LayerNorm, width 4,096, eps 1e-5 | `82accd2dfd6577a6` | 0 / 4,096 |
| The same rows in batches 1 to 64 | | 0 / 262,144 |
| Inputs with mean near 4,096 | `a617ddc00abd4922` | 0 / 4,096 |
| GroupNorm, N=4, C=128, G=32, 64 positions | `f7f699e5369bc59a` | 0 / 32,768 |

The test prints the hashes and does not pin them. No tracked record repeats
them on another machine.

The same run counts how far other algorithms move from the fixed one at
width 4,096.

| Algorithm | Words that differ | Largest ULP distance | Largest absolute difference |
|---|---:|---:|---:|
| One pass, centered inputs | 4,067 | 15,194 | 1.144e-05 |
| Two passes, one accumulator | 3,550 | 7,597 | 3.815e-06 |
| Welford | 4,024 | 22,791 | 7.629e-06 |
| One pass, mean near 4,096 | 4,096 | 2,280,302,059 | 1.284e+04 |

The first three rows measure a change of rounding order, not error against
exact LayerNorm. The last row is the cancellation in the first theorem.

Replay with `make llm-layernorm layernorm-text`.
