# Exact `LayerNorm` & `GroupNorm` (Raw-ELF AVX-512 Proof + Cross-Silicon Validation)

`LayerNorm` and `GroupNorm` suffer from three distinct sources of silent
floating-point drift in production deep learning runtimes (PyTorch, Triton,
Apex, cuDNN, TensorRT):

1. **One-pass catastrophic cancellation (`E[x²] - E[x]²`)**: Computing variance
   in a single pass loses up to all 24 bits of binary32 significand when the
   mean is large relative to the standard deviation.
2. **Reduction-order sensitivity**: Accumulating the mean or centered variance
   in arbitrary warp/thread/SIMD orders produces ULP-level drift across batch
   sizes and accelerators.
3. **Vendor reciprocal-square-root drift (`1/sqrtf(v + eps)` vs `rsqrtf`)**:
   Double-rounding (`1/sqrt(x)`) and vendor SFU approximations (`vrsqrt14`,
   CUDA `rsqrtf`, Metal `rsqrt`) disagree on exact binary32 rounding boundaries.

## Formal Lean 4 Proofs

### 1. Numerical Counterexamples & Canonical Specification ([AsIf/Optimizations/LayerNorm.lean](../AsIf/Optimizations/LayerNorm.lean))

- **`onepass_var_catastrophic_cancellation`**: Concrete IEEE-754 `binary32`
  proof on `x = [4096.0f, 4097.0f]` (`[0x45800000, 0x45800800]`):
  - Exact mean: `μ = 4096.5f` (`0x45800400`).
  - Exact two-pass variance: `0.5 * ((4096 - 4096.5)² + (4097 - 4096.5)²) = 0.25f` (`0x3e800000`).
  - One-pass `E[x²] - E[x]²`: `RN(4097²) = 0x4b801000`, `E[x²] = 0x4b800800`,
    `RN(μ²) = 0x4b800800`, so `E[x²] - μ² = +0.0f` (`0x00000000`) — **100%
    relative error (total variance annihilation)**.
- **`var_order_drift_counterexample`**: Concrete proof on `[2²⁴, 1.0f, 1.0f]`
  that forward accumulation `(2²⁴ + 1) + 1 = 0x4b800000` diverges from reverse
  accumulation `2²⁴ + (1 + 1) = 0x4b800001`.
- **`lnSum32_append` / `lnVar32_append`**: Chunk composition of canonical
  32-lane Pass-1 mean and Pass-2 centered-variance FMA folds.
- **`layerNormBatch_invariant`**: Every row `i` in an arbitrary batch `B` is
  bit-identical to single-row `B = 1` evaluation regardless of concurrent rows.
- **`groupNorm_group_independent`**: Each channel group `g ∈ [0, G)` depends
  solely on its own `(C / G) · H · W` slice and per-channel affine parameters.

### 2. End-to-End 3-ISA Decoded ELF/Mach-O Machine-Code Proofs (**4th 3-ISA Raw-Binary Equivalence Pillar!**)

Both hot `LayerNorm` passes are verified directly from raw machine-code bytes across **three distinct ISAs** — x86-64 AVX-512F ([AsIf/X86/LayerNorm.lean](../AsIf/X86/LayerNorm.lean)), ARM64 NEON ([AsIf/AArch64/LayerNormNEON.lean](../AsIf/AArch64/LayerNormNEON.lean)), and Vector-Length-Agnostic RISC-V RVV 1.0 ([AsIf/RISCV/LayerNormRVV.lean](../AsIf/RISCV/LayerNormRVV.lean)) — with cross-ISA lane equivalence proved in `three_isa_layernorm_sum_equiv` and `three_isa_layernorm_var_equiv`:

| Pass | ISA | Symbol | Size | SHA-256 (Pinned by `tools/check_text.py`) | Hardware / Proof Status |
| :--- | :--- | :--- | ---: | :--- | :--- |
| **Pass 1 (Sum)** | **x86-64 AVX-512F** | `as_if_layernorm_sum32_loop` | 61 B | `8b04bc20a30f0830...` | Live-pinned on AMD Zen 5 (`0/61` diffs), arbitrary `n_blocks` |
| **Pass 1 (Sum)** | **ARM64 NEON** | `as_if_layernorm_sum_neon_loop` | 32 B | `f5856d10597fa4ed...` | **Live-pinned on Apple M5 Pro (`0/32` diffs, `0.2934 ns/el`)**, arbitrary `n` |
| **Pass 1 (Sum)** | **RISC-V RVV 1.0** | `as_if_layernorm_sum_rvv_step` | 22 B | `40067c6cedd44470...` | Cross-assembled ELF pinned, VLA for all `VLEN ≥ 128` |
| **Pass 2 (Var)** | **x86-64 AVX-512F** | `as_if_layernorm_var32_loop` | 91 B | `e05a8ac7d489c8ef...` | Live-pinned on AMD Zen 5 (`0/91` diffs), arbitrary `n_blocks` |
| **Pass 2 (Var)** | **ARM64 NEON** | `as_if_layernorm_var_neon_loop` | 40 B | `f21a8f825aaa79b8...` | **Live-pinned on Apple M5 Pro (`0/40` diffs, `0.3623 ns/el`)**, arbitrary `n` |
| **Pass 2 (Var)** | **RISC-V RVV 1.0** | `as_if_layernorm_var_rvv_step` | 30 B | `a76104abdc6395de...` | Cross-assembled ELF pinned, VLA for all `VLEN ≥ 128` |

Each theorem establishes:
1. Loop termination for arbitrary block count `n` (or VLA strip `vl = min(n, vlmax)` on RVV),
2. Exact ABI callee-saved register preservation (`Core.Returns` / AAPCS64 / LP64D),
3. Strict memory frame preservation outside the accumulator buffer,
4. Bit-for-bit equality across all three ISAs on all finite binary32 inputs (`three_isa_layernorm_sum_equiv`, `three_isa_layernorm_var_equiv`, with `ARM64 == RVV` proved by `rfl` even on NaNs).

Both passes combine with our fixed 5-stage binary reduction tree and zero-FP64,
0-ULP correctly-rounded `as_if_rsqrtf_cr_scalar` ([docs/rsqrt-cr.md](rsqrt-cr.md)).

## Cross-Silicon Hardware Validation & Benchmarks

Executed via `direnv exec . make llm-layernorm layernorm-text` on AMD Ryzen 9
9950X (`z`) and natively on Apple M5 Pro (`a`, ARM64 NEON):

| Test Suite | Canonical FNV-1a Hash | AMD Zen 5 AVX-512 (`z`) | Apple M5 Pro NEON (`a`) |
| :--- | :--- | :---: | :---: |
| Lean Witnesses (`[4096,4097]` & `[2²⁴,1,1]`) | `0.0` vs `0.25`, `0x4b800000` vs `0x4b800001` | PASS | PASS |
| `LayerNorm(D=4096, eps=1e-5)` | `82accd2dfd6577a6` | `0 / 4,096` diffs | `0 / 4,096` diffs |
| Batch Invariance `B=1..64` | `82accd2dfd6577a6` | `0 / 262,144` diffs | `0 / 262,144` diffs |
| Shifted-Mean Stress (`μ ≈ 4096`) | `a617ddc00abd4922` | `0 / 4,096` diffs | `0 / 4,096` diffs |
| `GroupNorm(N=4, C=128, G=32, HW=64)` | `f7f699e5369bc59a` | `0 / 32,768` diffs | `0 / 32,768` diffs |

### Quantified Non-Canonical Baseline Drift (`D=4096`)

| Baseline | Bit Diffs (`D=4096`) | Max ULP | Max Abs Error |
| :--- | ---: | ---: | ---: |
| `1-pass E[x²] - E[x]²` (centered `μ ≈ 0`) | `4,067 / 4,096` | `15,194` | `1.144e-05` |
| `2-pass seq-1 accum` | `3,550 / 4,096` | `7,597` | `3.815e-06` |
| `Welford online` | `4,024 / 4,096` | `22,791` | `7.629e-06` |
| `1-pass E[x²] - E[x]²` (shifted `μ ≈ 4096`) | **`4,096 / 4,096`** | **`2,280,302,059`** | **`1.284e+04`** |

### Paired-Block Throughput (`D=4096`, 40 alternating blocks)

| Silicon | Scalar 2-Pass | Scalar 1-Pass | `as_if_layernorm32` (HW) | Speedup vs 2-Pass | Speedup vs 1-Pass |
| :--- | ---: | ---: | ---: | ---: | ---: |
| **AMD Ryzen 9 9950X (Zen 5 AVX-512 ELF)** | `1.1854 ns/el` | `0.8307 ns/el` | **`0.0791 ns/el`** | **14.98×** | **10.50×** |
| **Apple M5 Pro (ARM64 NEON)** | `1.2772 ns/el` | `0.8104 ns/el` | **`0.1097 ns/el`** | **11.65×** | **7.39×** |

## Evidence Scope & Reproduction

- **Hardware-validated decoded binary**: x86-64 Zen 5 `as_if_layernorm_sum32_loop` (61 B) & `as_if_layernorm_var32_loop` (91 B) live-pinned via `tools/check_text.py`; ARM64 NEON `as_if_layernorm_sum_neon_loop` (32 B, `0.2934 ns/el`, `hash_sum=95b67e578c5fa1a6`) & `as_if_layernorm_var_neon_loop` (40 B, `0.3623 ns/el`, `hash_var=9a17149d4c3eb0c4`) live-pinned (`0/32`, `0/40` diffs) on physical Apple M5 Pro via [tests/kernels/layernorm_neon.c](../tests/kernels/layernorm_neon.c).
- **Cross-assembled ELF verified**: RISC-V RVV 1.0 `as_if_layernorm_sum_rvv_step` (22 B) & `as_if_layernorm_var_rvv_step` (30 B), pinned via `make riscv-rvv-text` (no physical RVV silicon executed).
- **Source-proved + hardware-validated**: Pass-3 affine transform, 5-stage tree
  reduction, 0-ULP `as_if_rsqrtf_cr_scalar`, and `GroupNorm`.

```sh
direnv exec . make llm-layernorm layernorm-text arm64-sdot-text riscv-rvv-text replay
```
