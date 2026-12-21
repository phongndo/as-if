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
| **x86-64 AVX-512** (Zen 5) | `AsIf/X86/ISA/*` (all 4 rounding modes, EVEX `{er}`, `VRNDSCALE`, `VCVT*DQ`, `VGETEXP`, `VSCALEF`, `VPERMPS/PD`, `VPMULLD`) + 39 multi-ISA leaf modules (`HypotBlock`, `QuantDot` .. `DFRsqrt`) + `AsIf/Optimizations/{PagedPrefixELF,SciLinComposition,TransformerBwdComposition,EFTComposition,*Compare}.lean` + `AsIf/Sampling/NucleusPhilox.lean` | 6 `hypot` ELF kernels + 39 3-ISA ELF modules (including the 8-kernel EFT/double-float suite `EFT2Sum`, `EFT2Prod`, `EFTCompFMA`, `DFAdd`, `DFMul`, `DFDiv`, `DFSqrt`, `DFRsqrt` `106 B`) + `EFTComposition` (`df_norm_rsqrt_mul_three_isa_equiv`) + 45 registered LLVM 23 pass names (`32` exercised in `multiarch-codegen`, through `as-if-century`) + 100-function AVX-512 pure-FP32 math core + 5-backend SciLin & DetTrain suite (`tests/kernels/scilin_det_train.c`) | `36,185` audited Lean 4 theorem declarations (including generated helper lemmas; zero `sorry`/`native_decide`, freshly replayed via `leanchecker --fresh`); [206 ISA observations across 134 sequences](x86-isa.md) (`9,364` output bytes) bit-exact on physical Zen 5 (`make x86-isa`); assembled and live-mapped ELF bytes pinned via `tools/check_text.py` (`DFRsqrt` `106/106`, `0/2048` diffs, `0` witness errs, `0.1460 ns/el`, `hash=86dc656b709840bd`); `0 / 429.50B` diffs across 100 unary functions on AVX-512 vs scalar C reference (`mono_bad=0`); 5-backend bit-exact SciLin+DetTrain |
| **AMD RDNA 2 GPU** (`gfx1036`, wave64) | `AsIf/GPU/AMDHypot.lean`, `AsIf/Optimizations/HypotExact.lean` (`f32_widen_sterbenz_lt_exact`) | 41-dword (164-byte) native RDNA 2 binary live-pinned against Mesa RADV 26.3.1 (`make gpu-hypot-isa`); Vulkan shaders `hypot_{lt,pair}_{asif,base,f64}.spvasm`, `cbrtf_{cr,base}.spvasm`, `explog_gpu_{asif,base}.spvasm` | **Executed & benchmarked on physical AMD RDNA 2 GPU** (`RADV RAPHAEL_MENDOCINO`, PCI `1002:13c0`): live RADV ISA pin (`c5101e17...`), **0 / 2³²** exhaustive `cbrtf_cr` sweep, **21.74×** exact pairwise `hypot`, **2.24×** vs HW `Exp`/`Log` SFU + Lavapipe CI controls |
| **ARM64 AArch64 NEON** (Apple M5 Pro) | `AsIf/AArch64/ISA.lean` + 39 kernel modules (`HypotBlock`, `QuantDotSDOT` .. `DFRsqrtNEON`) | 39 raw-ELF/Mach-O NEON kernels (including `96 B` `DFRsqrt`) + 100-function 4-wide NEON pure-FP32 math core | Hardware-validated and live-byte-pinned on physical Apple M5 Pro (`arm64-apple-darwin`): all 39 binaries live-pinned (`96/96` `DFRsqrt`, `0.5478 ns/el`, `hash=86dc656b709840bd`, bit-identical to Zen 5); `0 / 429.50B` diffs across 100 unary functions on NEON vs scalar C reference (matching Zen 5 and Tesla T4 128-bit all-$2^{32}$ digests); 5-backend bit-exact SciLin+DetTrain ([docs/apple-silicon.md](apple-silicon.md)). No standalone randomized instruction-level differential tester yet for `AArch64/ISA.lean` |
| **Apple Metal 4 GPU** (M5 Pro, 20 cores) | `AsIf/BF16/*`, `AsIf/Optimizations/*` (pure-FP32 / zero-FP64 math) | `kernels/metal/{asif_metal,asif_math_core_cr}.metal`, `tests/kernels/{metal_asif,metal_math_core_cr,metal_scilin_det}.m` (`MTLMathModeSafe` + `Precise`) | Exhaustively compared on physical Apple M5 Pro 20-core Metal 4 GPU (no FP64 hardware): `0 / 429,496,729,600` diffs across all 100 unary functions × all $2^{32}$ inputs vs the C `as_if_*_cr` reference (`500 × 2^32` = `2.147 × 10^12` total cross-backend evaluations across 5 backends), documenting `115,368,905,985` differences against Metal 4 native builtins / naive FP32 composite expressions (note: includes documented 1–3 ULP builtins and unguarded composite formulas, not solely vendor bugs), plus 5-backend bit-exact SciLin+DetTrain. No native AGX binary decode (proprietary ISA) |
| **RISC-V RV64GCV (RVV 1.0 VLA)** | `AsIf/RISCV/ISA.lean` + 39 kernel modules (`HypotBlock`, `QuantDotRVV` .. `DFRsqrtRVV`) | 39 VLA RVV 1.0 kernels (including `82 B` `df_rsqrt_rvv`) | Cross-assembled ELF `.text` pinned byte-for-byte via `tools/check_text.py` + Vector-Length-Agnostic proofs for all `VLEN ≥ 128` + 39 3-ISA raw-binary equivalence modules (`DFRsqrt` `106==96==82 B`) + `EFTComposition` + `TransformerBwdComposition` + `SciLinComposition` + `PagedPrefixELF`. **Cross-assembly and Lean model only; zero physical RISC-V or QEMU RVV execution** |
| **NVIDIA GPU (CUDA `sm_89`/`sm_75`, PTX 8.x `sm_90`)** | `AsIf/GPU/PTX.lean` | `kernels/cuda/asif_h100.cu`, `kernels/ptx/hypot_lt.ptx`, `kernels/tpu/asif_scilin_tpu.py` (JAX/XLA pure-FP32 EFT) + NVPTX `llc -mtriple=nvptx64-nvidia-cuda -mcpu=sm_90` codegen from `build/AsIf.so` (`make multiarch-codegen`) | Executed and audited on physical NVIDIA L4 (`sm_89`) and Tesla T4 (`sm_75`): `0/9` failures, `0` bit diffs across 16 canonical hashes, `0 / 429.50B` diffs across 100 pure-FP32 functions on T4 (`0` `.approx`/`.ftz` leaks in `k_cr_only` PTX; matching Zen 5 & M5 Pro 128-bit all-$2^{32}$ digests; `83.06B` differences vs CUDA FP32 builtins / naive composite formulas), 5-backend bit-exact SciLin+DetTrain in CUDA C++ (`--fmad=false`) and JAX/XLA (`lax.optimization_barrier`), 3-vendor bit-exact `Philox4x32-10`, and measured cuBLAS `B=1` vs `B=64` drift ([docs/accelerators.md](accelerators.md)). Physical H100 (`sm_90`) not yet executed |
| **Google Cloud TPU (v5e physical + MXU/128-lane VPU formal model)** | `AsIf/TPU/MXU.lean` | `kernels/tpu/{asif_tpu_v6e,asif_smol_tpu,asif_scilin_tpu}.py` + formal BF16→FP32 systolic MXU tile model & 128-lane VPU `hypot < r` | Executed on physical Google Cloud TPU v5e (`TPU_0`, JAX/XLA): `8/8` PASS, `0` bit diffs across 13 TPU hashes matching AMD/Apple/NVIDIA, `0/65,536` `cr_rsqrtf`/`fdiv_cr`/`fsqrt_cr` vs TPU VPU `lax.rsqrt` (`43.9%` diff), `lax.div` (`23.5%`), `lax.sqrt` (`13.4%`), and TPU MXU `B=1` vs `B=64` drift (`576/576` BF16, `481/576` FP32 HIGHEST); `asif_scilin_tpu.py` hardware-verified `9/9` on XLA GPU (`cuda:0`) and stdlib-verified locally, not yet run on physical TPU ([docs/accelerators.md](accelerators.md)) |

## Physical AMD RDNA 2 GPU Results (`make gpu-hypot-bench gpu-hypot-isa gpu-cbrt-all gpu-cbrt-bench gpu-explog-bench`)

Measured on host `z`'s integrated AMD RDNA 2 GPU (`AMD Ryzen 9 9950X`,
`RADV RAPHAEL_MENDOCINO`, PCI `1002:13c0`, Mesa 26.3.1, hardware
`vkCmdWriteTimestamp` with `10.00 ns` resolution, device-local buffers):

### 1. Live RADV Native ISA Verification (`make gpu-hypot-isa`)

`tools/check_radv_hypot.py` captures the live RADV-compiled ISA for
`build/hypot_lt_core.spv` directly from Mesa RADV 26.3.1 (`RADV_DEBUG=shaders`)
and verifies byte-for-byte SHA-256 identity (`c5101e170ceb669378b96a03f8f1cbb1c194d2b6517ace1bc77b880045be9209`,
41 dwords / 164 bytes) against the kernel-proved Lean constant `AsIf.GPU.AMDHypot.image`.

### 2. Exact IEEE-754 `hypotf(x, y) < r` (Both Even & Odd Parity `r`, Proved in `f32_widen_sterbenz_lt_exact`)

Accuracy on 65,536 adversarial pairs (ties, `(0x3f3504f3, 0x3f3504f3, 1.0f)`, subnormals, `FLT_MAX`, `±Inf`, `NaN`):

| Shader | RDNA 2 (`r=1.0f` even) | RDNA 2 (`r=0x3f800001` odd) | Lavapipe (`r=1.0f` / odd) |
|---|---:|---:|---:|
| `hypot_lt_asif.spv` (2-FMA FP32 fast path + wave-skipped exact FP64 midpoint Sterbenz) | **0 / 65,536** | **0 / 65,536** | **0 / 0** |
| `hypot_lt_base.spv` (standard IEEE overflow-safe FP32 `a * sqrt(1 + (b/a)^2)`) | **4,447 / 65,536** | **1,954 / 65,536** | **3,691 / 2,293** |
| `hypot_lt_f64.spv` (exact widened FP64 `(float)sqrt(x^2 + y^2) < r`) | **0 / 65,536** | **0 / 65,536** | **0 / 0** |

Compute-bound 64-neighbor pairwise radius-count (262,144 × 64 = 16.78M pairs, bit-exact verified):

| Shader | Median (`ns/pair`) | Speedup vs `fp32-scaled-base` | Speedup vs `fp64-sqrt-base` |
|---|---:|---:|---:|
| `hypot_pair_asif.spv` | **0.0423** (`p25=0.0423`, `p75=0.0423`) | **1.49×** (and 0 vs 4,447 errors) | **21.74×** |
| `hypot_pair_base.spv` | 0.0632 | 1.00× | 14.55× |
| `hypot_pair_f64.spv` | 0.9196 | 0.07× | 1.00× |

Streaming 1-to-1 pass (4,194,304 pairs, 48 MiB device-local):
- `uniform`: **0.1969 ns/elem** (DDR5 61 GB/s BW ceiling, **4.71×** vs `fp64-sqrt-base` at `0.9282 ns/elem`)
- `near-50pct` (50% within ±5 ULPs): **0.6494 ns/elem** (**1.43×** vs `fp64-sqrt-base`)
- `interior-100pct`: **0.1956 ns/elem** (**4.74×** vs `fp64-sqrt-base`)

### 3. Exhaustive All-$2^{32}$ Correctly-Rounded GPU `cbrtf` (`make gpu-cbrt-all gpu-cbrt-bench`)

[kernels/vulkan/cbrtf_cr.spvasm](../kernels/vulkan/cbrtf_cr.spvasm) uses pure
FP32 TwoProd + Halley refinement with integer `FindUMsb` subnormal normalization
(zero FP64, zero SFU transcendentals, and immune to default GPU flush-to-zero):

| Shader | Exhaustive All $2^{32}$ Errors on RDNA 2 | Error Rate | Throughput (`ns/elem`) |
|---|---:|---:|---:|
| `cbrtf_cr.spv` (pure-FP32 TwoProd + Halley + `FindUMsb`) | **0 / 4,294,967,296** | **0.000000%** | **0.1678** (5.96B/s) |
| `cbrtf_base.spv` (standard GPU `exp2(log2(\|x\|)/3)`) | **3,946,689,352 / 4,294,967,296** | **91.89%** | 0.0647 |

### 4. Exact GPU `expf` & `logf` Preimage Elimination (`make gpu-explog-bench`)

Compute-bound 64-iteration `expf(v) > 0.5f` + `logf(v) > -1.0f` loop (16.78M pairs):
- `explog_gpu_asif.spv`: **`0.0197 ns/pair`** (`p25=0.0197`, `p75=0.0197`), **0 / 65,536** rows mismatched.
- `explog_gpu_base.spv` (hardware GLSL `Exp`/`Log` SFU): **`0.0443 ns/pair`**, **1 / 65,536** boundary row mismatched.
- **`2.24×` faster than AMD hardware transcendental SFU instructions**, with zero rounding errors.

## Multi-Target LLVM 23 Codegen (`make multiarch-codegen`)

Running `build/AsIf.so` across the 32 math comparison passes in `multiarch-codegen` (`as-if-hypot` through `as-if-century`)
and lowering via `llc -O3` verifies via FileCheck ([tests/llvm/multiarch_codegen.ll](../tests/llvm/multiarch_codegen.ll))
that every supported comparison lowers to direct compare instructions (with `fabs` where even) and zero `libm` calls on NVIDIA Hopper (`sm_90`), AMD RDNA 3 (`gfx1100`), ARM64, and RISC-V RV64GCV, and that `hypotf(x, y) < 1.0f` lowers to branchless exact binary64 Sterbenz with zero `hypotf` calls and zero `sqrt` instructions on all four targets.
