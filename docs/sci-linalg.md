# Scientific kernels with a fixed operation order

This experiment runs four small binary32 computations with a fixed order,
and checks that tiling or batching them does not change the output words.
The [kernels](../kernels/x86_64/sci_linalg.h) are portable C. The
[training audit](training-audit.md) covers a separate experiment with
similar names and different inputs.

No archived timing exists for these kernels.

## What Lean proves

Statements are in [`SciLinAlg.lean`](../AsIf/Optimizations/SciLinAlg.lean).
None of them is about the C code.

- Integer slice products: `ozaki_intDot_append`, `ozaki_intDot_comm` and
  `ozaki_intDot_reverse` show that an integer dot product can be split,
  commuted and reversed.
- Bit reversal: `bitRev_lt` bounds the result by `2^k`, and
  `bitRev_involutive` shows that reversing `k` bits twice restores `x < 2^k`.
- `naive_sum_absorption_counterexample`: `(1 + 2⁻²⁴) + 2⁻²⁴` rounds to 1 in
  binary32. The theorem also evaluates a compensated sum of the three terms
  and their exact sum. Both are `3f800001`.
- List facts: `flashBwd_dQ_row_independent`, `trsm_rhs_batch_independent` and
  `ozaki_tiled_gemm_eq_rowwise` index a mapped function.
  `flashBwd_dKV_chunk_append` splits a left fold. The third name mentions
  tiles, but its statement has no tiling of the inner dimension.
- Substitution facts: `fft_butterfly_congr` and `cholesky_rsqrt_congr` say
  that equal twiddle or root functions give equal results.

[`SciLinComposition.lean`](../AsIf/Optimizations/SciLinComposition.lean)
composes scalar lane formulas. `spectral_psd_mse_three_isa_equiv` feeds a
power spectrum lane into one squared difference, and
`flash_bwd_ds_mse_three_isa_equiv` does the same for one backward score
lane. Both equate the RVV and x86 formulas when the named intermediates are
finite. NEON does not appear in their conclusions. Each squared
difference is for one value, with no mean over a vector. The
[52,352-word experiment](training-audit.md#independent-operation-level-replay)
has a separate reference and inputs. Neither composition proves its
executables across three ISAs (CLM-023b).

## The compensated dot product

This is the one kernel here with proofs about decoded bytes.

| ISA | Leaf | Loop theorem |
|---|---|---|
| x86-64 AVX-512F | [`eft_dot2.S`](../kernels/x86_64/eft_dot2.S) | [`dot2_avx512_loop_correct`](../AsIf/X86/EFTDot2.lean), any block count |
| AArch64 NEON | [`eft_dot2_neon.S`](../kernels/aarch64/eft_dot2_neon.S) | [`dot2_neon_loop_correct`](../AsIf/AArch64/EFTDot2NEON.lean), any block count |
| RISC-V RVV 1.0 | [`eft_dot2_rvv.S`](../kernels/riscv/eft_dot2_rvv.S) | [`rvv_dot2_step_correct`](../AsIf/RISCV/EFTDot2RVV.lean), one strip |

`three_isa_dot2_equiv` equates one accumulation step per lane. It assumes
that the four inputs and nine named intermediates are finite. The RVV and
NEON formulas are the same definition. These theorems describe the rounded
computation. They do not bound its error against the exact dot product.
[The cross-CPU audit](cross-audit.md) shows where hardware NaN bits differ,
and [multi-architecture coverage](multi-arch.md) covers execution.

`make eft-dot2` compares the x86 leaf with its scalar definition. On one
ill-conditioned 4,096-term input the plain sum has relative error 1 and the
compensated sum prints 0.00.

## Checks

[The CPU test](../tests/kernels/sci_linalg.c) prints the hashes below. The
residuals are measured on one fixed input each.

| Computation | Invariance checked | Accuracy on that input | Hashes |
|---|---|---|---|
| Attention backward pass, T = D = 64 | 16 × 16 tiles against dense, 0 / 4,096 each for dQ, dK and dV | Largest relative difference from a binary64 finite difference 3.29e-06 | `9da2bb37163379aa`, `c3aaff2fab88b6a7`, `7b8432691b56458e` |
| Compensated dot, 1,024 ill-conditioned terms | | Relative error 5.59e-08, plain sum 1.00 | |
| Integer-slice GEMM, 64 × 64 × 256 | Inner tiles 16 and 64 and reversed inner order, 0 / 4,096 | Largest relative difference from binary64 5.94e-08 | `040de2a009082888` |
| Radix-2 FFT, 4,096 points | | Parseval 2.13e-08, round trip 2.23e-07 | `eb29c52a30449b21`, `460e4479edc8da85` |
| Cholesky and triangular solve, N = 128 | One against 64 right-hand sides, 0 / 128 | Factor residual 8.23e-08, solve residual 6.24e-08 | `44b8ba2b8e0b333e`, `d28ace01179b127c` |

Reversing the inner order of the plain binary32 GEMM changes 3,811 of the
4,096 outputs.

The [CUDA driver](../kernels/cuda/asif_math_sci_cuda.cu) pins the listed
hashes. The tracked T4 records do not include that driver and no M5 Pro log
is tracked, so agreement on those devices is unarchived.

Replay with `make sci-linalg eft-dot2 eft-dot2-text`.
