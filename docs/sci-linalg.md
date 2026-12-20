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
- **Raw-ELF Decoded Machine-Code Proof (Zen 5 AVX-512F FMA `Dot2`, `AsIf/X86/EFTDot2.lean`)**:
  - [kernels/x86_64/eft_dot2.S](../kernels/x86_64/eft_dot2.S) (`132 B` `.text`, SHA-256 `a4efab204bcfd24927bfb4633fe3ad7efd48915061df9854876b335495850e06`) implements 16-wide AVX-512F hardware FMA `TwoProd` (`vmulps` + `vfmsub213ps`) + Knuth `TwoSum` (`vaddps`/`vsubps`) compensated `Dot2` (`as_if_dot2_avx512_loop`).
  - [AsIf/X86/EFTDot2.lean](../AsIf/X86/EFTDot2.lean) decodes every single one of the `132` ELF bytes (`decode_entry`, `decode_loop`, `decode_done`), proves arbitrary-`n` `ISA.Run`, System V ABI `Returns`, 128-byte output frame isolation, per-lane `dot2Run_lane_eq`, and `dot2_avx512_loop_correct` against `AsIf.EFT.twoProd32` + `AsIf.EFT.twoSum32`.
  - Live-pinned on physical AMD Zen 5 (`make eft-dot2 eft-dot2-text`, [tests/kernels/eft_dot2.c](../tests/kernels/eft_dot2.c)): `1 linked + mapped`, **`0 / 160` diffs** vs scalar EFT `Dot2`, ill-conditioned `N = 4096` cancellation test (`dot2 rel = 0.00e+00` vs `naive rel = 1.00e+00`), **`0.049 ns/el`** vs scalar `0.753 ns/el` (**`15.38×` speedup**).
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
