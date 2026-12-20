# Deterministic Training & Scientific Linear Algebra Frontiers

This study extends `as-if` from inference kernels to **deterministic training**
and **reproducible scientific linear algebra**, backed by Lean 4 theorems in
[AsIf/Optimizations/SciLinAlg.lean](../AsIf/Optimizations/SciLinAlg.lean),
portable strict-IEEE-754 kernels in
[kernels/x86_64/sci_linalg.h](../kernels/x86_64/sci_linalg.h), and the
cross-silicon verification suite in
[tests/kernels/sci_linalg.c](../tests/kernels/sci_linalg.c) (`make sci-linalg`).

## Evidence Tier

- **Formally proved (Lean 4, standard axioms `{propext, Classical.choice, Quot.sound}`)**:
  - `flashBwd_dQ_row_independent`, `flashBwd_dKV_chunk_append`: race-free row-private `dQ` and canonical tile-ordered `(dK, dV)` accumulation.
  - `ozaki_intDot_append`, `ozaki_intDot_comm`, `ozaki_intDot_reverse`, `ozaki_tiled_gemm_eq_rowwise`: exact integer-slice `K`-tiling, commutativity, and reversal invariance for Ozaki-scheme reproducible GEMM.
  - `naive_sum_absorption_counterexample`: concrete IEEE-754 `binary32` witness proving `((1.0f + 2^-24) + 2^-24) = 1.0f` (`0x3f800000`, 100% absorption) whereas compensated EFT summation recovers `1.0f + 2^-23` (`0x3f800001`).
  - `bitRev_lt`, `bitRev_involutive`, `fft_butterfly_congr`: exact `k`-bit reversal bounds and in-place involution (`bitRev k (bitRev k x) = x` for all `k` and `x < 2^k`) plus 0-ULP twiddle congruence.
  - `cholesky_rsqrt_congr`, `trsm_rhs_batch_independent`: 0-ULP `cr_rsqrtf` pivot congruence and `R = 1` vs `R = 64` RHS batch independence for `TRSM`.
- **Hardware-validated across 3 physical silicon architectures (AMD Ryzen 9 9950X Zen 5 `x86_64`, Apple M5 Pro `arm64`, AND NVIDIA Tesla T4 `SM 7.5` CUDA GPU)**:
  - **0 bit differences** across every single output hash between Linux x86-64 (Clang 23), macOS ARM64 (`RELEASE_ARM64_T6050`), and physical NVIDIA CUDA (`nvcc -O3 -arch=sm_75 --fmad=false --prec-div=true --prec-sqrt=true`, `0` approx PTX leaks via `cuobjdump`, archived at `.local/evidence/nvidia_t4_math_sci_evidence.json`).
- **Raw-ELF Decoded Machine-Code Proofs — 3-ISA Floating-Point `Dot2` Equivalence (`x86-64 AVX-512F 132 B == ARM64 NEON 88 B == RISC-V RVV 1.0 74 B`)**:
  - **AMD Zen 5 AVX-512F** ([kernels/x86_64/eft_dot2.S](../kernels/x86_64/eft_dot2.S), `132 B` `.text`, SHA-256 `a4efab204bcfd24927bfb4633fe3ad7efd48915061df9854876b335495850e06`; [AsIf/X86/EFTDot2.lean](../AsIf/X86/EFTDot2.lean)): decodes all `132` ELF bytes (`decode_entry`, `decode_loop`, `decode_done`), proves arbitrary-`n` `ISA.Run`, System V ABI `Returns`, 128-byte frame isolation, `dot2Run_lane_eq`, and `dot2_avx512_loop_correct`. Live-pinned on Zen 5 (`make eft-dot2 eft-dot2-text`): `1 linked + mapped`, `0/160` diffs, ill-cond `N = 4096` (`dot2 rel = 0.00e+00` vs `naive rel = 1.00e+00`), **`0.047 ns/el`** vs scalar `0.722 ns/el` (**`15.36×` speedup**).
  - **Apple M5 Pro ARM64 NEON** ([kernels/aarch64/eft_dot2_neon.S](../kernels/aarch64/eft_dot2_neon.S), `88 B` `.text`, SHA-256 `fdf62849d157ad846407254c8cff5310253223f026a063d97d8ed81075e7e1aa`; [AsIf/AArch64/EFTDot2NEON.lean](../AsIf/AArch64/EFTDot2NEON.lean)): decodes all `88` raw ARM64 bytes (`decode_entry`, `decode_loop`, `decode_done`), proves arbitrary-`n` `ISA.Run`, AAPCS64 callee-saved register preservation, 32-byte frame isolation, `dot2_neon_loop_correct`, AND **`neon_dot2_step_eq_avx512`** (proving lane-for-lane bit-identical IEEE-754 output to the 132 B x86-64 AVX-512F binary across all finite inputs despite differing x86 vs ARMv8 default QNaN encodings `0xffc00000` vs `0x7fc00000`!). Live-pinned on physical Apple M5 Pro ([tests/kernels/eft_dot2_neon.c](../tests/kernels/eft_dot2_neon.c)): `mapped_88B_diffs = 0/88`, `bit_diffs = 0/48` (`hash = 132789e747101a64`), ill-cond `N = 4096` (`rel = 2.93e-08` vs naive `9.99e-01`), **`0.367 ns/el`** vs scalar `0.809 ns/el` (**`2.21×` speedup**).
  - **RISC-V RV64GCV RVV 1.0 VLA** ([kernels/riscv/eft_dot2_rvv.S](../kernels/riscv/eft_dot2_rvv.S), `74 B` `.text`, SHA-256 `0d9942b1f9a4df80200c8ed6cfdad0e56de3ddb76d0a1cbc5e20871d01367485`; [AsIf/RISCV/EFTDot2RVV.lean](../AsIf/RISCV/EFTDot2RVV.lean)): decodes all `74` mixed 32-bit RVV + 16-bit RVC ELF bytes (`decode_ok`), proves Vector-Length-Agnostic correctness (`rvv_dot2_step_correct`) for all `VLEN ≥ 128`, `rvv_dot2_eq_neon_dot2` (`rfl` across all $2^{32}$ inputs including NaNs), AND **`three_isa_dot2_equiv`** equating all 3 raw binaries (**x86-64 AVX-512F 132 B == ARM64 NEON 88 B == RISC-V RVV 1.0 74 B**; pinned via `make riscv-rvv-text`, cross-assembly only for RISC-V).
  - The remaining 4 kernels (`FlashBwd`, `Ozaki`, `FFT`, `Cholesky/TRSM`) remain at the source-proved + 3-architecture hardware-tested tier.

## Cross-Silicon Verification Results (`make sci-linalg` & `asif_math_sci_cuda.cu`)

| Frontier | Accuracy / Invariance Check | Canonical Hash (Zen 5 = Apple M5 Pro = NVIDIA T4 CUDA) | Zen 5 Time | M5 Pro Time | Cross-Silicon Diffs |
|---|---|---|---:|---:|---:|
| **1. FlashAttention Pow2 Backward (`T=64, D=64`)** | Tiled `(Br=16, Bc=16)` vs dense 2-pass = `0/4096` each (`dQ`, `dK`, `dV`); `f64` finite-diff `max_rel = 3.29e-06` | `dQ=9da2bb37163379aa` `dK=c3aaff2fab88b6a7` `dV=7b8432691b56458e` | — | — | **0 / 12,288** |
| **2A. EFT `Dot2` / `Sum2` (`N=1024`, ill-cond)** | `1.0+2^-24+2^-24`: naive `3f800000` vs `Sum2` `3f800001`; ill-cond `naive_rel = 1.00` vs `Dot2_rel = 5.59e-08` | `0x437c15a3` | — | — | **0** |
| **2B. Ozaki-Scheme Exact-Slice GEMM (`64×64×256`, 5×6b slices)** | `k_tile ∈ {16, 64, 256}` & reversed-`K` = **`0 / 4,096` diffs** (vs naive FP32 reversed-`K` = **`3,811 / 4,096` = 93.0%**!); `max_rel_vs_f64 = 5.94e-08` | `040de2a009082888` | `1.51 ms` | `1.03 ms` | **0 / 4,096** |
| **3. Bit-Exact Cooley-Tukey Radix-2 FFT (`0-ULP sincosf_cr`)** | `N=256` vs `f64` DFT `rel = 1.72e-07`; `N=4096` Parseval `2.13e-08`, `IFFT(FFT(x))` roundtrip `2.23e-07` | `re=eb29c52a30449b21` `im=460e4479edc8da85` | `2111.6 µs` | `1414.0 µs` | **0 / 8,192** |
| **4. Cholesky `POTRF` + `TRSM` (`N=128, R=64`, `0-ULP cr_rsqrtf`)** | `‖L Lᵀ - A‖/‖A‖ = 8.23e-08`; `‖L X - B‖/‖B‖ = 6.24e-08`; `TRSM` `R=1` vs `R=64` = **`0 / 128` diffs** | `L=44b8ba2b8e0b333e` `X64=d28ace01179b127c` | `201.2 µs` | `177.0 µs` | **0 / 24,576** |

## Replay

```sh
direnv exec . make sci-linalg
```
