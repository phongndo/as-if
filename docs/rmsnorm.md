# Bit-Exact 32-Lane Canonical LLM `RMSNorm` Across 4 Physical Silicon Engines

## Mathematical & Machine-Code Verification

1. **Pure IEEE-754 Specification & Counterexamples (`AsIf/Optimizations/RMSNorm.lean`)**:
   - `sumSq32_append`: compositional invariance of the 32-lane strided IEEE-754 FMA accumulator.
   - `rmsnorm_batch_invariant` & `rmsnorm_batch_append`: batch-size (`B = 1` decode vs `B = 64` prefill) and batch-splitting invariance.
   - `sum_sq_nonassoc_counterexample`: minimal binary32 proof that `((1 + 2^-24) + 2^-24) = 0x3f800000 ≠ 0x3f800001 = 1 + (2^-24 + 2^-24)`.
   - `scale_assoc_counterexample`: minimal binary32 proof that for `x = s = 1 + 2^-23`, `w = 3.0`, `(x * s) * w = 0x40400003 ≠ 0x40400004 = x * (s * w)`.
2. **End-to-End ELF Machine-Code Loop Proofs (`AsIf/X86/RMSNorm.lean`, `kernels/x86_64/rmsnorm.S`)**:
   - `as_if_rmsnorm_sq32_loop` (**73 bytes**, SHA-256 `d1dd0dac4084236dc62c6724393569f7cb655fd88558b743a72fa3efd9793877`): arbitrary `n_blocks` loop induction over `ISA.Run`, `Core.Returns`, exact 128-byte frame preservation, and exact lane link to `IEEE754.fma`.
   - `as_if_rmsnorm_scale32_loop` (**93 bytes**, SHA-256 `c44169ef9ef52a33b54ebb67295609013de54dbb0f2b1d46103eba70efdb4566`): arbitrary `n_blocks` loop induction over `ISA.Run`, `Core.Returns`, exact `128 * n_blocks`-byte frame preservation, and exact lane link to `IEEE754.fmul`.
   - Both routines live-pinned across Lean, `.o`, linked binary, and live mapped Zen 5 memory via `make rmsnorm-text` (`tools/check_text.py`).
3. **Complete BOTH-Pass 3-ISA Raw-ELF `RMSNorm` Equivalence (`x86-64 AVX-512F 73 B / 93 B == ARM64 NEON 32 B / 40 B == RISC-V RVV 1.0 22 B / 30 B`)**:
   - **Pass 1 Sum-of-Squares**:
     - **ARM64 NEON** (`as_if_rmsnorm_sq_neon_loop`, `32 B`, SHA-256 `6dc0f6a3de32d164...`, `AsIf/AArch64/RMSNormNEON.lean`): arbitrary-`n` `ISA.Run` loop proof (`rmsnorm_sq_neon_loop_correct`) + `neon_rmsnorm_sq_eq_avx512` + live-pinned on physical Apple M5 Pro (`tests/kernels/rmsnorm_neon.c`: `mapped_diffs=(0/32, 0/40)`, `bit_diffs=(0/24, 0/1192)`, `hash_sq=a7b67faf2147938b`, `0.3507 ns/el`).
     - **RISC-V RVV 1.0 VLA** (`as_if_rmsnorm_sq_rvv_step`, `22 B`, SHA-256 `e37a82456de7a4f5...`, `AsIf/RISCV/RMSNormRVV.lean`): VLA proof for all `VLEN ≥ 128` + **`three_isa_rmsnorm_sq_equiv`**!
   - **Pass 2 Scale**:
     - **ARM64 NEON** (`as_if_rmsnorm_scale_neon_loop`, `40 B`, SHA-256 `0af247dd9da7c89b...`): arbitrary-`n` `ISA.Run` loop proof + live-pinned on physical Apple M5 Pro (`mapped_40B_diffs = 0/40`, `hash_scale=fd433dc2c1ad51a9`, `0.1016 ns/el`).
     - **RISC-V RVV 1.0 VLA** (`as_if_rmsnorm_scale_rvv_step`, `30 B`, SHA-256 `f308addbd469a2f0...`): VLA proof for all `VLEN ≥ 128` + **`three_isa_rmsnorm_equiv`** (`make arm64-sdot-text riscv-rvv-text`).

## Why Width 32 Is Universal Across Modern Hardware

A fixed 32-lane strided IEEE-754 FMA accumulator (`acc[k] = fma(x[32*t+k], x[32*t+k], acc[k])`,
`k ∈ 0..31`) followed by a fixed 5-stage binary reduction tree (`32 → 16 → 8 → 4 → 2 → 1`),
exact IEEE-754 `inv_rms = 1.0f / sqrtf(fmaf(total, inv_d, eps))`, and pinned Pass-2 scaling
`(x[i] * inv_rms) * w[i]` matches the natural execution width of every modern compute engine:

- **AMD Zen 5 AVX-512**: 2 × 16-lane ZMM dual-FMA pipes (32 floats/cycle).
- **AMD RDNA 2/3/4 GPU**: Wave32 (`LocalSize 32`, 1 workgroup per row).
- **Apple M5 Pro Metal 4 GPU**: simdgroup32 (`simdWidth = 32`, 5 register-only `simd_shuffle_down` steps, zero shared memory, zero barriers).
- **Apple M5 Pro ARM64 CPU**: 8 × `float32x4_t` NEON FMA lanes.
- **NVIDIA CUDA GPU**: Warp32 (`__shfl_down_sync`).

## 4-Silicon Cross-Device Verification & Performance (Llama-3 `d = 4096`, `eps = 1e-5`)

All four physical silicon engines produce the **EXACT SAME 64-bit canonical FNV-1a hash
`46382772b7ce9e42`** (`0 / 4,096` channel diffs, `0 / 262,144` batch diffs across `B = 1` vs `B = 64`):

| Physical Silicon Engine | Implementation | `B=1` & `B=64` Hash | Bit Diffs | Performance |
|---|---|---|---:|---|
| **AMD Ryzen 9 9950X Zen 5** | Lean-proved ELF AVX-512 (`rmsnorm.S`) | `46382772b7ce9e42` | **0 / 262,144** | **`0.0395 ns/el`** (**18.44×** vs scalar `0.7293`, `0.97×` vs approx `vrsqrt14+1NR`) |
| **AMD RDNA 2 GPU (`RADV RAPHAEL_MENDOCINO`)** | Vulkan 1.1 SPIR-V Wave32 (`llm_rmsnorm_32.spvasm`) | `46382772b7ce9e42` | **0 / 262,144** | `0.199 ms` (`B=64 × 4096`) |
| **Lavapipe (CPU Vulkan control)** | Vulkan 1.1 SPIR-V (`make gpu-rmsnorm-soft`) | `46382772b7ce9e42` | **0 / 262,144** | `0.167 ms` (`B=64 × 4096`) |
| **Apple M5 Pro ARM64 CPU** | 8× NEON `vfmaq_f32` (`llm_rmsnorm.h`) | `46382772b7ce9e42` | **0 / 262,144** | **`0.0694 ns/el`** (**11.25×** vs scalar `0.7811`) |
| **Apple M5 Pro 20-Core Metal 4 GPU** | Metal 4 `simd_shuffle_down` (`rmsnorm_32_kernel`) | `46382772b7ce9e42` | **0 / 262,144** | **`0.03897 ns/el` (205.3 GB/s)** (`1.00×` vs naive `rsqrt+simd_sum` at `0.03901 ns/el`) |

### Measured Divergence of Non-Canonical Baselines (`d = 4096`)
- Sequential 1-accumulator FMA: **4,096 / 4,096** channels drifted (max **17 ULPs**).
- Reassociated `x * (inv_rms * w)`: **1,485 / 4,096** channels drifted (max **2 ULPs**).
- Zen 5 AVX-512 `vrsqrt14ss + 1 NR`: **3,397 / 4,096** channels drifted (max **3 ULPs**).
- Apple M5 Pro Metal `rsqrt() + simd_sum()`: **3,325 / 4,096** channels drifted (max **3 ULPs**; Metal `rsqrt(ms) = 0x3eb91eed` vs IEEE `1/sqrt(ms) = 0x3eb91eee`).

## Honest Scope Notes
- On x86-64, BOTH hot loops (`as_if_rmsnorm_sq32_loop` and `as_if_rmsnorm_scale32_loop`) are
  machine-code proved from raw ELF `.text` bytes and live-pinned in mapped memory; the 5-step
  scalar tree reduction and `1.0f / sqrtf(fmaf(...))` scalar glue in `llm_rmsnorm.h` are
  verified against the Lean spec via differential testing (not yet x86 ELF-decoded).
- Vulkan SPIR-V and Metal 4 GPU shaders are source-aligned to `AsIf.RMSNorm.rmsNorm32Row`
  and hardware-validated bit-for-bit on physical RDNA 2 and Apple M5 Pro silicon (driver
  machine ISA compilation is outside the Lean proof).
