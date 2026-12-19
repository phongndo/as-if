# Multi-Architecture Formal Foundations (CPU, GPU, and TPU)

`as-if` separates pure IEEE-754-2019 mathematics (`AsIf/Float/*`) and
ISA-independent optimization theorems (`AsIf/Optimizations/*`) from
architecture-specific ISA backends. Every backend below imports
[AsIf/Float/IEEE754.lean](../AsIf/Float/IEEE754.lean) and
[AsIf/Optimizations/HypotCompare.lean](../AsIf/Optimizations/HypotCompare.lean)
verbatim with zero duplicated floating-point definitions and strictly standard
Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Evidence & Scope Matrix

We distinguish hardware execution, cross-assembled ELF verification, native
driver ISA capture, and formal ISA/IR codegen proofs explicitly:

| Target | Formal Lean Model | Verified Artifact | Evidence Scope |
|---|---|---|---|
| **x86-64 AVX-512** (Zen 5) | `AsIf/X86/ISA/*` (all 4 rounding modes, EVEX `{er}`, `VRNDSCALE`, `VCVT*DQ`, `VGETEXP`, `VSCALEF`, `VPERMPS/PD`, `VPMULLD`) | `as_if_hypotf_lt_block16`, `as_if_hypotf_lt_row`, `as_if_hypot_lt_block8`, `as_if_hypotf_cr_block8` | **206/206** kernels (9,364 output bytes) bit-exact on physical Zen 5 (`make x86-isa`); ELF + mapped bytes pinned (`make hypot-text`); paired-block Zen 5 benchmarks archived |
| **AMD RDNA 2 GPU** (`gfx1036`, wave64) | `AsIf/GPU/AMDHypot.lean` | 41-dword (164-byte) native RDNA 2 binary captured from Mesa RADV 26.3.1 for `kernels/vulkan/hypot_lt_core.spvasm`; full Vulkan shaders `hypot_{lt,pair}_{asif,base,f64}.spvasm` | **Executed & benchmarked on physical AMD RDNA 2 GPU** (`RADV RAPHAEL_MENDOCINO`, PCI `1002:13c0`, `make gpu-hypot-bench`) + Lavapipe software control (`make gpu-hypot-soft`); native RDNA 2 binary decoded & proved in Lean (`amd_hypot_core_exact`) |
| **ARM64 AArch64 NEON** | `AsIf/AArch64/ISA.lean`, `AsIf/AArch64/HypotBlock.lean` | 80-byte cross-assembled ELF `.text` of `as_if_hypotf_lt_block4` (`kernels/aarch64/hypot_lt.S`) | Cross-assembled ELF `.text` pinned byte-for-byte via `tools/check_text.py` (`make multiarch-text`, SHA-256 `747214d0...`) + decoded & proved in Lean (`block4_correct`). Cross-assembly only (not executed on ARM64 hardware here) |
| **RISC-V RV64GCV (RVV 1.0 VLA)** | `AsIf/RISCV/ISA.lean`, `AsIf/RISCV/HypotBlock.lean` | 78-byte cross-assembled ELF `.text` of `as_if_hypotf_lt_rvv` (`kernels/riscv64/hypot_lt.S`) | Cross-assembled ELF `.text` pinned byte-for-byte via `tools/check_text.py` (`make multiarch-text`, SHA-256 `b424f366...`) + **Vector-Length-Agnostic** proof for arbitrary `vlmax` (`block_rvv_correct`). Cross-assembly only |
| **NVIDIA GPU (PTX 8.x, Hopper `sm_90`)** | `AsIf/GPU/PTX.lean` | `kernels/ptx/hypot_lt.ptx` + real NVPTX `llc -mtriple=nvptx64-nvidia-cuda -mcpu=sm_90` codegen from `build/AsIf.so` (`make multiarch-codegen`) | Formal warp-level `vote.sync.ballot.b32` skip proof (`ptx_warp_skip_fallback`), formal `.ftz` unsoundness counterexample (`ptx_ftz_unsound_for_hypot`), and verified LLVM→PTX lowering (no NVIDIA GPU on host `z`) |
| **Google TPU (MXU & 128-lane VPU)** | `AsIf/TPU/MXU.lean` | Formal BF16→FP32 systolic MXU tile model + 128-lane VPU `hypot < r` | Proved exact BF16→FP32 widening (`bf16_widen_exact`), bit-exact batch/column/K-tile reduction invariance (`mxu_{batch_split,column_tile,k_tile}_invariant`), and 128-lane VPU `hypot < r` soundness (`vpu_hypot_lt_exact`). Formal model only |

## Physical AMD RDNA 2 GPU Results (`make gpu-hypot-bench`)

Measured on host `z`'s integrated AMD RDNA 2 GPU (`AMD Ryzen 9 9950X`,
`RADV RAPHAEL_MENDOCINO`, PCI `1002:13c0`, Mesa 26.3.1, hardware
`vkCmdWriteTimestamp` with `10.00 ns` resolution, device-local buffers):

### Accuracy on 65,536 Adversarial Pairs (Ties, Subnormals, `FLT_MAX`, `±Inf`, `NaN`)

| Shader | Physical RDNA 2 Mismatches | Lavapipe CPU Mismatches |
|---|---:|---:|
| `hypot_lt_asif.spv` (2-FMA FP32 fast path + wave-skipped exact FP64 Sterbenz) | **0 / 65,536** | **0 / 65,536** |
| `hypot_lt_base.spv` (standard IEEE overflow-safe FP32 `a * sqrt(1 + (b/a)^2)`) | **4,621 / 65,536** | **4,869 / 65,536** |
| `hypot_lt_f64.spv` (exact widened FP64 `sqrt(x^2 + y^2) < r`) | **0 / 65,536** | **0 / 65,536** |

Notice that standard FP32 scaled `hypot` is both **inaccurate** (7% error rate
on adversarial boundary inputs) and **non-portable** (different mismatch counts
between AMD RDNA 2 hardware and Lavapipe CPU due to GPU SFU rounding).

### Compute-Bound 64-Neighbor Pairwise Radius-Count (262,144 × 64 = 16.78M Pairs, Bit-Exact Verified)

| Shader | Median (`ns/pair`) | Speedup vs `fp32-scaled-base` | Speedup vs `fp64-sqrt-base` |
|---|---:|---:|---:|
| `hypot_pair_asif.spv` | **0.0423** (`p25=0.0423`, `p75=0.0423`) | **1.49×** (and 0 vs 4,621 errors) | **20.53×** |
| `hypot_pair_base.spv` | 0.0632 | 1.00× | 13.75× |
| `hypot_pair_f64.spv` | 0.8687 | 0.07× | 1.00× |

### Streaming 1-to-1 Pass (4,194,304 Pairs, 48 MiB Device-Local)

| Distribution | `asif` (`ns/elem`) | `fp32-scaled-base` | `fp64-sqrt-base` | Speedup vs `fp64-sqrt-base` |
|---|---:|---:|---:|---:|
| `uniform` | **0.1968** (DDR5 61 GB/s BW ceiling) | 0.1965 | 0.9262 | **4.71×** |
| `near-50pct` (50% within ±5 ULPs) | **0.4298** | 0.1963 | 0.9262 | **2.16×** |
| `interior-100pct` | **0.1966** | 0.1963 | 0.9259 | **4.71×** |

## Multi-Target LLVM 23 Codegen (`make multiarch-codegen`)

Running `build/AsIf.so` (`-passes="function(as-if-hypot,as-if-cbrt,as-if-explog)"`)
and lowering via `llc -O3` verifies via FileCheck ([tests/llvm/multiarch_codegen.ll](../tests/llvm/multiarch_codegen.ll))
that:
- `cbrtf(x) < 2.0f`, `expf(x) > 0.5f`, and `logf(x) > -1.0f` each lower to a
  **single compare instruction** with zero libm calls on NVIDIA Hopper (`sm_90`
  `setp.le/gt.f32`), AMD RDNA 3 (`gfx1100` `v_cmp_*_f32`), ARM64 (`fcmp`), and
  RISC-V RV64GCV (`fle.s`/`flt.s`).
- `hypotf(x, y) < 1.0f` lowers to branchless exact binary64 Sterbenz with zero
  `hypotf` calls and zero `sqrt` instructions on all four targets.
