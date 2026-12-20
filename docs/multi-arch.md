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
| **x86-64 AVX-512** (Zen 5) | `AsIf/X86/ISA/*` (all 4 rounding modes, EVEX `{er}`, `VRNDSCALE`, `VCVT*DQ`, `VGETEXP`, `VSCALEF`, `VPERMPS/PD`, `VPMULLD`) + `AsIf/X86/{RoPE,FFTBfly,LayerNormAffine,TRSMUpdate,CompSGD,AdamWMoments,AttnScoreShift,AdamWWeightUpdate,SwiGLURes,MoETop2Merge,LoRAMerge,FlashAttnVAcc,CFGLerp,CMulConj,ResAddScale,RMSNormBwd,FlashBwdDS,LayerNormBwd,CrossEntropyBwd,PowerSpec,MSESq,MomentumSGD,SwiGLUBwd,AXPBY,EFT2Sum,EFT2Prod,EFTCompFMA,DFAdd,DFMul,DFDiv,DFSqrt}.lean` + `AsIf/Optimizations/{PagedPrefixELF,SciLinComposition,TransformerBwdComposition,EFTComposition,TrigammaCompare,LambertWCompare,ExpIntCompare,GaussianCompare,CharbonnierCompare,CardinalCompare,ProbCompare,DistCompare}.lean` + `AsIf/Sampling/NucleusPhilox.lean` | All **6** production `hypot` ELF kernels + **38** complete 3-ISA ELF pillars completing the **FULL 3-ISA Raw-ELF Algebraic Double-Float Core `{EFT2Sum, EFT2Prod, EFTCompFMA, DFAdd, DFMul, DFDiv, DFSqrt}`** (`as_if_df_sqrt16_avx512` 76 B) + `df_algebraic_sqrt_mul_three_isa_equiv` + **31** LLVM 23 passes (`as-if-expint` `10,951×`, `as-if-dist` `111.10×`, `as-if-cardinal` `104.57×`) + **96-fn** AVX-512 0-ULP math core + 5-backend SciLin & DetTrain suite (`tests/kernels/scilin_det_train.c`) | **35,564 audited Lean 4 theorems** (ZERO `sorry`/`native_decide`, freshly replayed); **206/206** ISA kernels (9,364 output bytes) bit-exact on physical Zen 5 (`make x86-isa`); all ELF + mapped binaries pinned (`make hypot-text ... df-sqrt-text`); `DFSqrt` live-pinned (`76/76`, `0/2048` diffs, `0` witness errs, **`0.0965 ns/el`**, `hash=478c097f688ef971`, recovering 48 bits of `sqrt(2)`); **0 / 412.32B** 96-fn 0-ULP AVX-512 math (`log_norm_pdf_f` **`2.82 G/s`** `0` hard pts, `cauchy_pdff` **`1.95 G/s`** `0` hard pts, `cauchy_cdff` `515 M/s`, `norm_pdf_f` `459 M/s`, `mono_bad=0`); **5-backend bit-exact SciLin+DetTrain** |
| **AMD RDNA 2 GPU** (`gfx1036`, wave64) | `AsIf/GPU/AMDHypot.lean`, `AsIf/Optimizations/HypotExact.lean` (`f32_widen_sterbenz_lt_exact`) | 41-dword (164-byte) native RDNA 2 binary live-pinned against Mesa RADV 26.3.1 (`make gpu-hypot-isa`); Vulkan shaders `hypot_{lt,pair}_{asif,base,f64}.spvasm`, `cbrtf_{cr,base}.spvasm`, `explog_gpu_{asif,base}.spvasm` | **Executed & benchmarked on physical AMD RDNA 2 GPU** (`RADV RAPHAEL_MENDOCINO`, PCI `1002:13c0`): live RADV ISA pin (`c5101e17...`), **0 / 2³²** exhaustive `cbrtf_cr` sweep, **21.74×** exact pairwise `hypot`, **2.24×** vs HW `Exp`/`Log` SFU + Lavapipe CI controls |
| **ARM64 AArch64 NEON** (Apple M5 Pro) | `AsIf/AArch64/{ISA,HypotBlock,QuantDotSDOT,PackedGemmSDOT,EFTDot2NEON,RMSNormNEON,LayerNormNEON,LayerNormAffineNEON,OnlineRescaleNEON,RoPENEON,FFTBflyNEON,TRSMUpdateNEON,CompSGDNEON,AdamWMomentsNEON,AttnScoreShiftNEON,AdamWWeightUpdateNEON,SwiGLUResNEON,MoETop2MergeNEON,LoRAMergeNEON,FlashAttnVAccNEON,CFGLerpNEON,CMulConjNEON,ResAddScaleNEON,RMSNormBwdNEON,FlashBwdDSNEON,LayerNormBwdNEON,CrossEntropyBwdNEON,PowerSpecNEON,MSESqNEON,MomentumSGDNEON,SwiGLUBwdNEON,AXPBYNEON,EFT2SumNEON,EFT2ProdNEON,EFTCompFMANEON,DFAddNEON,DFMulNEON,DFDivNEON,DFSqrtNEON}.lean` | **38** raw-ELF/Mach-O NEON kernels (`hypot_lt`..`DFDiv` + **68 B `DFSqrt`**) + **96-fn** 4-wide NEON 0-ULP math core | **Hardware-validated & live-byte-pinned on physical Apple M5 Pro** (`arm64-apple-darwin`): all 39 raw binaries live-pinned (`68/68` `DFSqrt` `0.3607 ns/el` `hash=478c097f688ef971`, bit-identical to Zen 5!), **0 / 412.32B** 96-fn 0-ULP NEON math (`log_norm_pdf_f` `933 M/s`, `cauchy_pdff` `679 M/s`), plus 5-backend bit-exact SciLin+DetTrain ([docs/apple-silicon.md](apple-silicon.md)) |
| **Apple Metal 4 GPU** (M5 Pro, 20 cores) | `AsIf/BF16/*`, `AsIf/Optimizations/*` (pure-FP32 / zero-FP64 math) | `kernels/metal/{asif_metal,asif_math_core_cr}.metal`, `tests/kernels/{metal_asif,metal_math_core_cr,metal_scilin_det}.m` (`MTLMathModeSafe` + `Precise`) | **Exhaustively verified on physical Apple M5 Pro 20-core Metal 4 GPU (ZERO FP64 hardware!)**: **0 / 412,316,860,416** (ALL **96 functions × ALL $2^{32}$ inputs**, SHATTERING **`2.0 TRILLION` → `2.062 TRILLION` = `480 × 2³²`** verified evaluations across 5 backends!) exposing **`111,240,027,754`** (**`111.24 BILLION`!**) Metal 4 errors AND defeating hardware FTZ on both `precise::divide(1.0f, x)` and `fma(lam2, x, q.lo)`, plus **5-backend bit-exact SciLin+DetTrain**. No native AGX binary decode (proprietary ISA) |
| **RISC-V RV64GCV (RVV 1.0 VLA)** | `AsIf/RISCV/{ISA,HypotBlock,QuantDotRVV,PackedGemmRVV,EFTDot2RVV,RMSNormRVV,LayerNormRVV,LayerNormAffineRVV,OnlineRescaleRVV,RoPERVV,FFTBflyRVV,TRSMUpdateRVV,CompSGDRVV,AdamWMomentsRVV,AttnScoreShiftRVV,AdamWWeightUpdateRVV,SwiGLUResRVV,MoETop2MergeRVV,LoRAMergeRVV,FlashAttnVAccRVV,CFGLerpRVV,CMulConjRVV,ResAddScaleRVV,RMSNormBwdRVV,FlashBwdDSRVV,LayerNormBwdRVV,CrossEntropyBwdRVV,PowerSpecRVV,MSESqRVV,MomentumSGDRVV,SwiGLUBwdRVV,AXPBYRVV,EFT2SumRVV,EFT2ProdRVV,EFTCompFMARVV,DFAddRVV,DFMulRVV,DFDivRVV,DFSqrtRVV}.lean` | **38** VLA RVV 1.0 kernels (`hypot_lt`..`DFDiv` + **58 B `df_sqrt_rvv`**) | Cross-assembled ELF `.text` pinned byte-for-byte via `tools/check_text.py` + **Vector-Length-Agnostic** proofs for all `VLEN ≥ 128` + **38 Complete 3-ISA Raw-Binary Equivalence Pillars** (`DFSqrt` `76==68==58 B`) + `EFTComposition` (`DFSqrt → DFMul` algebraic + `DFDiv → DFMul` field + `DFMul → DFAdd` ring + `EFT2Prod → DFAdd` + `EFTCompFMA` fusion) + `TransformerBwdComposition` + `SciLinComposition` + `PagedPrefixELF`. Cross-assembly only |
| **NVIDIA GPU (CUDA `sm_89`/`sm_75`, PTX 8.x `sm_90`)** | `AsIf/GPU/PTX.lean` | `kernels/cuda/asif_h100.cu`, `kernels/ptx/hypot_lt.ptx`, `kernels/tpu/asif_scilin_tpu.py` (JAX/XLA Zero-FP64 EFT) + real NVPTX `llc -mtriple=nvptx64-nvidia-cuda -mcpu=sm_90` codegen from `build/AsIf.so` (`make multiarch-codegen`) | **Executed & audited on physical NVIDIA L4 (`sm_89`) and Tesla T4 (`sm_75`)**: 0/9 failures, 0 bit diffs across all 16 canonical hashes, **0 / 412.32B** 96-fn 0-ULP pure-FP32 math on T4 (`0` `.approx`/`.ftz` leaks in `k_cr_only` PTX, **`70.79 Gelem/s`** `log_norm_pdf_f`, **`40.64 Gelem/s`** `cauchy_pdff`, exposing **`79.55B`** CUDA FP32/naive errors & **`8.15 BILLION`** FP64 bugs incl. `cauchy_cdf`, `cosh(x)-1`, `log(cosh(x))`, `sqrt(1+x)-1`, & `log(1+x)/x`!), **5-backend bit-exact SciLin+DetTrain** (**0 bit diffs** across all 9 hashes in BOTH CUDA C++ `--fmad=false` AND **JAX/XLA pure-FP32 EFT with `lax.optimization_barrier`**), 3-vendor bit-exact `Philox4x32-10`, real cuBLAS `B=1` vs `B=64` drift ([docs/accelerators.md](accelerators.md)) |
| **Google Cloud TPU (v5e physical + MXU/128-lane VPU formal model)** | `AsIf/TPU/MXU.lean` | `kernels/tpu/{asif_tpu_v6e,asif_smol_tpu,asif_scilin_tpu}.py` + formal BF16→FP32 systolic MXU tile model & 128-lane VPU `hypot < r` | **Executed on physical Google Cloud TPU v5e (`TPU_0`, JAX/XLA)**: **8/8 PASS**, **0 bit diffs** across all 13 TPU hashes matching AMD/Apple/NVIDIA (7 physical silicons across 4 vendors!), **0/65,536** `cr_rsqrtf`/`fdiv_cr`/`fsqrt_cr` vs TPU VPU `lax.rsqrt` (**43.9%** err), `lax.div` (**23.5%**), `lax.sqrt` (**13.4%**), and real TPU MXU `B=1` vs `B=64` drift (**576/576** BF16, **481/576** FP32 HIGHEST); `asif_scilin_tpu.py` JAX/XLA Zero-FP64 EFT suite hardware-verified **9/9 bit-exact** on XLA GPU (`cuda:0`) and stdlib-verified locally (Colab `V5E1`/`V6E1` TPU allocation temporarily timed out) ([docs/accelerators.md](accelerators.md)) |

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

Running `build/AsIf.so` (`-passes="function(as-if-hypot,as-if-cbrt,as-if-explog,as-if-actgate,as-if-atan,as-if-asin-acos,as-if-sinh-cosh,as-if-asinh-atanh,as-if-expm1-log1p,as-if-exp10-log10,as-if-acosh,as-if-erfc,as-if-exp2m1-log2p1,as-if-exp10m1-log10p1,as-if-inv-trigpi,as-if-softplus,as-if-normcdf,as-if-erfinv,as-if-rcbrt,as-if-lgamma,as-if-bessel-i,as-if-bessel-k,as-if-logit)"`)
and lowering via `llc -O3` verifies via FileCheck ([tests/llvm/multiarch_codegen.ll](../tests/llvm/multiarch_codegen.ll))
that:
- `cbrtf(x) < 2.0f`, `expf(x) > 0.5f`, `logf(x) > -1.0f`, `sigmoid(x) > 0.8f`,
  `tanhf(x) > 0.5f`, `erff(x) > 0.5f`, `atanf(x) < 1.0f`, `asinf(x) < 1.0f`,
  `acosf(x) < 1.0f`, `sinhf(x) < 2.0f`, `coshf(x) < 2.0f` (`fabs` + compare),
  `asinhf(x) < 2.0f`, `atanhf(x) < 2.0f` (pole-domain interval),
  `expm1f(x) < 2.0f`, `log1pf(x) < 2.0f` (shifted-pole interval),
  `exp10f(x) < 100.0f`, `log10f(x) < 2.0f` (signed-zero pole interval),
  `acoshf(x) < 2.0f` (lower-bounded `[1, +Inf]` interval), and `erfcf(x) < 0.05f`
  (antitone direction-flipped comparison)
  each lower to direct compare instructions with zero libm calls on NVIDIA Hopper
  (`sm_90`), AMD RDNA 3 (`gfx1100`), ARM64, and RISC-V RV64GCV.
- `hypotf(x, y) < 1.0f` lowers to branchless exact binary64 Sterbenz with zero
  `hypotf` calls and zero `sqrt` instructions on all four targets.
