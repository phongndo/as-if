# Bit-Exact `Q4_0 × Q8_0` Quantized LLM Linear Layers & OCP Microscaling (`E8M0`)

## Motivation & Core Mathematical Results

Quantized weight-activation GEMV/GEMM (`Q4_0 × Q8_0`, group size 32) dominates local LLM decode and prefill across `llama.cpp`, `ggml`, and edge inference runtimes. Naive FP32 dequantize-then-dot loops suffer severe non-associative rounding drift (`1,001 / 1,024` output channels diverge by up to `3,234` ULP on a standard `M=1024, K=4096` projection), and x86-64 AVX-512 VNNI (`VPDPBUSD`) takes **unsigned × signed** (`uint8 × int8`) inputs rather than signed × signed (`int4 × int8`), forcing either a slow unpack/sign-multiply fallback or an algebraic bias rewrite.

In [`AsIf/Optimizations/QuantDot.lean`](../AsIf/Optimizations/QuantDot.lean), we prove six ISA-independent theorems (strictly over `{propext, Classical.choice, Quot.sound}`, zero `sorry`/`admit`/`native_decide`, replayed with `leanchecker --fresh --verbose AsIf.Optimizations.QuantDot`):

| Lean Theorem | Formal Statement & Significance |
|---|---|
| `vnni_unsigned_bias_identity` | `intDot (qw.map (· + 8)) qx - 8 * intSum qx = intDot qw qx` — exact algebraic soundness of x86-64 AVX-512 VNNI `VPDPBUSD` (`uint8 × int8`) with precomputed activation block sum `sum_q`. |
| `int4_int8_block32_bound` | `|intDot qw qx| ≤ 32,768` for every 32-element `INT4 [-8, 7] × INT8 [-128, 127]` block — guarantees zero `INT32` overflow and fits strictly inside the exact binary32 integer range. |
| `intDot_append` | Exact order- and vector-width invariance of integer block dots across scalar loops, AVX-512 VNNI (64 MACs/insn), ARM64 `SDOT` (16 MACs/insn), Vulkan SPIR-V, and Metal 4. |
| `nat_le_2_24_exact_binary32` | Every natural `m ≤ 2^24` (hence every block dot `|D| ≤ 32,768`) is an exact IEEE-754 `binary32` grid value with zero conversion rounding error. |
| `mxfp4_e8m0_mul_factor_exact` | OCP Microscaling (`MXFP4`/`MXFP8`) `E8M0` power-of-two block scales factor out of normal IEEE-754 `binary32` weight multiplication bit-for-bit identically (`fmul (scaleDown w k) x = scaleDown (fmul w x) k`). |
| `q4_q8_gemm_batch_invariant` | Row-wise `Q4_0 × Q8_0` linear projection is strictly batch-size invariant (`B=1` decode ≡ `B=16`/`B=64` prefill bit-for-bit). |

## Four-Silicon Hardware Validation (`M=1024, K=4096`, `NB=128`)

All four physical compute engines execute the identical deterministic `M=1024 × K=4096` (`4.19M` MACs/token) `Q4_0 × Q8_0` linear projection and produce the **exact same 64-bit FNV-1a bit hash `88f781674f057025`** with **`0` bit differences** across both `B=1` decode and `B=16` prefill:

| Physical Silicon Engine | Kernel / ISA | Canonical Hash | Bit Diffs (`B=1` & `B=16`) | Measured Throughput | Speedup vs Naive FP32 (`1001/1024` diffs, `3234` ULP) |
|---|---|---:|---:|---:|---:|
| **AMD Ryzen 9 9950X Zen 5 CPU** (`z`, 1 core) | AVX-512 VNNI `VPDPBUSD` 4-row (`llm_quantdot.h`) | `88f781674f057025` | `0 / 1,024` | **0.089 ms (47.1 GMAC/s)** | **17.48×** (`2.59×` vs auto-vec `scalar_i32`) |
| **AMD RDNA 2 GPU** (`z`, RADV `RAPHAEL_MENDOCINO`, 2 CU) | Vulkan 1.1 SPIR-V 1.3 (`llm_q4_q8.spvasm`) | `88f781674f057025` | `0 / 16,384` | **0.778 ms (`B=1`), 10.194 ms (`B=16`, 6.6 GMAC/s)** | Exact GPU match (also `0 / 16,384` on Lavapipe `100.2 GMAC/s`) |
| **Apple M5 Pro ARM64 CPU** (`a`, 1 core) | ARMv8.4 `SDOT` (`vdotq_s32`) 4-row (`llm_quantdot.h`) | `88f781674f057025` | `0 / 1,024` | **0.064 ms (65.2 GMAC/s)** | **39.94×** (`4.92×` vs auto-vec `scalar_i32`) |
| **Apple M5 Pro 20-Core GPU** (`a`, Metal 4) | Metal 4 4-token reuse (`q4_q8_linear4_kernel`) | `88f781674f057025` | `0 / 16,384` | **0.433 ms (`B=64`, 620.0 GMAC/s = 1.24 TOPS)** | **1.10×** faster than naive FP32 (`0.476 ms`) with `0` diffs |

## Evidence Scope & Caveats

- **Formally proved in Lean (pure math)**: `AsIf/Optimizations/QuantDot.lean` (`vnni_unsigned_bias_identity`, `int4_int8_block32_bound`, `intDot_append`, `nat_le_2_24_exact_binary32`, `mxfp4_e8m0_mul_factor_exact`, `q4_q8_gemm_batch_invariant`).
- **Formally proved & live-pinned raw ELF `.text` machine code (Zen 5 AVX-512 VNNI)**:
  - `AsIf/X86/QuantDot.lean` decodes the exact 47-byte `.text` of `as_if_vnni_dot64_loop` (`kernels/x86_64/quantdot_vnni.S`, SHA-256 `aff267f96e24d842fa4cfbfdc1b7a0cc00d456310c8417d10a3bec7a3afe9a2a`, including EVEX `VPDPBUSD` `62 f2 75 48 50 06`) via `AsIf.X86.ISA.decodeAt`, proves arbitrary-`n` termination, memory frame preservation, and System V AMD64 `Returns` (`vnni_dot64_loop_correct`), and bridges the 16-lane `int32` output through `vnni_unsigned_bias_identity` to `AsIf.QuantDot.intDot` (`vnni_block32_eq_signed_intDot`) with zero `int32` wraparound.
  - `AsIf/X86/PackedGemmVNNI.lean` decodes the exact 118-byte `.text` of the **register-tiled 2-row × 2-token batched VNNI GEMM microkernel** `as_if_vnni_gemm_2x2_loop` (`kernels/x86_64/packed_gemm_vnni.S`, SHA-256 `c98ef1ff03f3f10e2e0922b403a630762fadb11de8a26420b34fb606fbebb60a`), proves arbitrary-`n` termination, System V AMD64 `Returns`, 256-byte memory frame preservation, bit-for-bit equality of all 4 output tiles `(c00, c01, c10, c11)` to 4 independent calls of `vnniAcc` (`vnni_gemm_2x2_loop_correct`), and **raw-ELF `B=2` batch invariance** (`vnni_gemm_2x2_batch_invariant`). Live-pinned via `make packed-gemm-vnni-text` and verified on Zen 5 (`make packed-gemm-vnni`: `0` diffs vs `4× as_if_vnni_dot64_loop`, `0` diffs under adversarial `x1` perturbation, **`220–238 GMAC/s` single-core**, **`1.53×–1.63×`** faster than 4 isolated VNNI dots).
  - **Cross-ISA Raw-Binary 3-ISA `QuantDot` & 2×2 `PackedGemm` Equivalence (`AsIf/AArch64/{QuantDotSDOT,PackedGemmSDOT}.lean` & `AsIf/RISCV/{QuantDotRVV,PackedGemmRVV}.lean`)**:
    - Single-vector `Q4_0 × Q8_0` 3-ISA pillar: x86-64 AVX-512 VNNI (`47 B`) == ARM64 `SDOT` (`36 B`, live-pinned on physical Apple M5 Pro: `mapped_36B_diffs=0/36`, `block32_diffs=0/10,000`, `hash=275a0aa77c1f4e5a`) == RISC-V RVV 1.0 VLA (`46 B`, `VLEN ≥ 128`, `three_isa_quantdot_block32_equiv`).
    - Register-tiled 2-row × 2-token batched `PackedGemm` 3-ISA pillar: x86-64 AVX-512 VNNI (`118 B`, live-pinned on Zen 5, `220–238 GMAC/s`) == ARM64 `SDOT` (`100 B`, live-pinned on Apple M5 Pro, `mapped_100B_diffs=0/100`, `0` batch diffs) == RISC-V RVV 1.0 VLA (`126 B`, SHA-256 `5325cd84...`, `rvv_gemm_2x2_batch_invariant`, `rvv_gemm_2x2_exact_intDots`, and `three_isa_packed_gemm_2x2_equiv` for all `VLEN ≥ 128`, cross-assembled ELF pinned via `make riscv-rvv-text`).
  - Live-pinned across Lean, `build/quantdot_vnni-x86_64.o` / `build/packed_gemm_vnni-x86_64.o`, and mapped memory of `build/test-llm-quantdot` / `build/test-packed-gemm-vnni` via `make quantdot-text packed-gemm-vnni-text`, and independently replayed with `leanchecker --fresh --verbose AsIf`.
- **Hardware-validated production kernels (source-aligned to `AsIf.QuantDot`)**: the 4-row C/intrinsics GEMV (`kernels/x86_64/llm_quantdot.h`, Zen 5 AVX-512 VNNI & ARM64 `SDOT`), Vulkan SPIR-V shader (`kernels/vulkan/llm_q4_q8.spvasm`, AMD RDNA 2 & Lavapipe), and Metal 4 shaders (`kernels/metal/asif_llm.metal`, Apple M5 Pro GPU) are hardware-verified bit-exact (`0` diffs, `88f781674f057025`), while `as_if_vnni_dot64_loop` and `as_if_vnni_gemm_2x2_loop` are raw-ELF machine-code proved.
- **Replay commands**:
  - `direnv exec . make proof llm-quantdot quantdot-text packed-gemm-vnni packed-gemm-vnni-text gpu-quantdot-soft gpu-quantdot`
  - `direnv exec . lake env "$(lean --print-prefix)/bin/leanchecker" --fresh --verbose AsIf.X86.PackedGemmVNNI`
