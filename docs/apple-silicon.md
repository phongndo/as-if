# Apple Silicon Real-Silicon Validation (Apple M5 Pro CPU + 20-Core Metal 4 GPU)

Executed directly on physical Apple Silicon host `a` via `rex -S a`:

- **CPU**: Apple M5 Pro (18 physical cores: 6P + 12E, `arm64-apple-darwin27.2.0`), 64 GiB unified memory
- **GPU**: 20-core Apple M5 Pro GPU (`MTLGPUFamilyApple9`, `MTLGPUFamilyMetal3`, `simdWidth=32`, `maxTG=1024`, `51.8 GiB` recommended max working set)
- **Toolchain**: macOS 27.2.1, Apple Clang 21.0.0 (`clang-2100.5.3.3`), `-O3 -fno-fast-math -ffp-contract=off -fno-math-errno -Wall -Wextra -Werror`
- **Metal compilation mode**: `MTLMathModeSafe` + `MTLMathFloatingPointFunctionsPrecise` (no fast-math contraction)

## 1. ARM64 NEON CPU Results ([tests/kernels/arm64_hypot.c](../tests/kernels/arm64_hypot.c))

### Live Machine-Code Byte Pinning (Upgrades AArch64 from Cross-Assembled to Hardware-Validated)

`kernels/aarch64/hypot_lt.S` assembles identically on both Linux ELF (`make multiarch-text`) and macOS Mach-O (`#ifdef __APPLE__` symbol prefixing only):

- **Live executable text verification**: **80 / 80 bytes** of live mapped `_as_if_hypotf_lt_block4` on Apple M5 Pro match `AsIf.AArch64.HypotBlock.bytes` (**SHA-256 `747214d01e6674992db045f7c05bb94fc9ea95d52ef7378bf9f10acba35d069a`**) byte-for-byte.
- **Exhaustive BF16 (`kernels/aarch64/bf16.S`)**: **`4,294,967,296 / 4,294,967,296`** binary32 encodings matched the exact IEEE-754 RNE BF16 oracle (`./build/test-cpu --all`).
- **Exhaustive ARM64 NEON `cbrtf` (pure-FP32 TwoProd + Halley + FMA residual NR)**: **`0 / 4,294,967,296`** errors (`0.000000%`, 1.87s on 12 threads; Apple `libm` `cbrtf` also achieved `0 / 4,294,967,296` errors).
  - *Negative result retained*: Using two `vrecpsq_f32` non-residual NR steps produced `340 / 4,294,967,296` 1-ULP errors; replacing the second step with exact FMA residual `vfmaq_f32(inv, vfmsq_f32(1.0f, d, inv), inv)` eliminated all 340 errors.
- **Adversarial `hypotf(x, y) < r`**: **0 / 262,144** errors on even `r = 0x3f800000` (`1.0f`) and **0 / 262,144** errors on odd `r = 0x3f800001` across `proved_block4`, `neon_fast`, `neon_f64`, and the zero-FP64 `u64` oracle (plus **0 / 40,960** across subnormal and `FLT_MAX` radii).
- **Exact `explog` preimage elimination**: **0** diffs vs Apple `libm` across `expf`, `logf`, `exp`, and `log`.

### Paired-Trial CPU Benchmarks (`N=4096`, `4000 iters × 11 trials`, bit-exact verified)

| Workload | Apple `libm` (`ns/el`) | As-If NEON / Preimage (`ns/el`) | Speedup | Notes |
|---|---:|---:|---:|---|
| `hypotf(x, y) < 1.0f` (uniform) | 0.7346 | **0.2137** (`neon_fast`) / **0.2878** (`proved_blk4`) | **3.44×** / **2.55×** | 0 errors; Apple `libm` scalar `hypotf` is already ~10× faster than glibc scalar |
| `hypotf(x, y) < 1.0f` (50% near ±5 ULP) | 0.7152 | **0.6043** (`neon_f64`) / 0.7732 (`neon_fast`) | **1.18×** / 0.93× | Guarded fallback regresses to 0.93× at 50% near-circle; branchless `neon_f64` stays 1.18× |
| `cbrtf(x)` (normal, 0 / 2³² errs) | 1.7559 | **0.7646** (`as_if_neon`) | **2.30×** | 0 diffs vs Apple `libm` across all 2³² inputs |
| `expf(x) > 0.5f` | 0.8994 | **0.0273** | **32.89×** | Exact single `fcmp` (`x > 0xbf317217`), 0 diffs |
| `logf(x) > -1.0f` | 1.4498 | **0.0275** | **52.67×** | Exact single `fcmp` (`x > 0x3ebc5ab2`), 0 diffs |
| `exp(x) > 0.5` (FP64) | 1.6999 | **0.0545** | **31.18×** | Exact single `fcmp`, 0 diffs |
| `log(x) > -1.0` (FP64) | 1.6468 | **0.0545** | **30.21×** | Exact single `fcmp`, 0 diffs |

## 2. Apple M5 Pro 20-Core Metal 4 GPU Results ([kernels/metal/asif_metal.metal](../kernels/metal/asif_metal.metal), [tests/kernels/metal_asif.m](../tests/kernels/metal_asif.m))

All Metal timings use `MTLResourceStorageModePrivate` buffers and hardware GPU timestamps (`commandBuffer.GPUStartTime` / `GPUEndTime`, median of 15 trials after 3 warmups). Because **Apple Metal GPUs have no hardware FP64 (`double` does not exist in MSL)**, every kernel uses 100% pure binary32 + integer arithmetic.

### Hardware Differential Discovery: Metal Native `bfloat(float)` Flushes Subnormals

Exhaustive sweep across **all $2^{32} = 4,294,967,296$ binary32 inputs** on Apple M5 Pro GPU (under `MTLMathModeSafe` + `MTLMathFloatingPointFunctionsPrecise`):

| Kernel | Non-NaN Errors / $2^{32}$ | NaN Payload Diffs / $2^{32}$ | All-$2^{32}$ GPU Time | Compute-64 Throughput |
|---|---:|---:|---:|---:|
| `bf16_asif_kernel` (`AsIf.BF16.biasShift_eq_spec`) | **0** | **0** | **0.1407 s** (`30.53B/s`, DRAM-bound) | `0.0031 ns/op` (**325.77B/s**) |
| `bf16_hw_kernel` (Metal native `bfloat(float)`) | **16,711,678** (`first=0x00008001`) | **16,646,143** (`first=0x7f810000`) | 0.1373 s (`31.28B/s`) | `0.0007 ns/op` (1,400B/s) |

Even with `MTLMathModeSafe`, Apple's native `bfloat(float)` hardware instruction flushes every non-zero subnormal that rounds to a non-zero BF16 subnormal (`±[0x00008001..0x007fffff]`, exactly $2 \times (2^{23} - 2^{15} - 1) = 16,711,678$ values) to `±0.0`, and canonicalizes all 16,646,143 non-canonical NaN payloads. `bf16_asif_kernel` achieves **0 / $2^{32}$** errors (bit-exact with Zen 5 AVX-512, AMD RDNA 2 Vulkan, and Apple M5 Pro CPU) at memory-bandwidth parity (`0.1407 s` vs `0.1373 s`) for streaming conversions.

### Exhaustive All-$2^{32}$ `cbrtf`, Zero-FP64 `hypot`, and `explog` on Metal 4 GPU

| Kernel | Domain & Accuracy on Apple M5 Pro GPU | GPU Time (`ns/op`) | Throughput / Speedup |
|---|---|---:|---|
| `cbrtf_cr_kernel` (TwoProd + Halley + `clz`) | **0 / 4,294,967,296** (`0.000000%`) | `0.0337` stream / `0.0108` compute-64 | **29.67B/s** stream (`0.1448s` for all $2^{32}$), **92.88B/s** compute-64 |
| `cbrtf_base_kernel` (`exp2(log2(\|x\|)/3)`) | **3,822,114,800 / 4,294,967,296** (**88.99% wrong**) | `0.0321` stream / `0.0025` compute-64 | Fast HW SFU but 88.99% misrounded |
| `explog_asif_kernel` (single `fcmp` preimages) | **0 / 65,536** rows (`× 64` iters) | **0.0018** compute-64 | **545.60B pairs/s**, **2.16× faster** than Metal `exp`/`log` SFU (`0.0040 ns/pair`, **2 / 65,536** boundary-row errors) |
| `hypot_pair_asif_kernel` (2-FMA + `simd_any` + zero-FP64 `u64` Sterbenz) | **0 / 131,072** adversarial pairs (even & odd `r`) | **0.0061** uniform & ring-near | **164B pairs/s**: **2.04×** vs Metal `length(float2)` (`0.0124`, 764–1,654 errs), **2.10×** vs FP32 scaled (`0.0127`, 1,558–1,561 errs), **4.20×** vs `u64`-only (`0.0255`) |

## 3. Honest Live-ISA Evidence Limits for Apple Metal GPU

- **AArch64 CPU**: Full machine-code verification and live mapped-memory byte pinning (`AsIf.AArch64.HypotBlock.bytes` = 80/80 bytes on Apple M5 Pro, `AsIf.BF16` tested exhaustively on `bf16.S`).
- **Apple Metal GPU**: Unlike AMD RDNA 2 (where Mesa RADV exposes public, documented native machine ISA via `RADV_DEBUG=shaders`), Apple's `metal` compiler emits LLVM AIR bitcode and compiles to proprietary, undocumented Apple GPU (AGX) machine code inside the Metal driver (`MTLBinaryArchive`). Therefore, our Metal GPU evidence tier is **Lean-proved source math + strict `MTLMathModeSafe`/`Precise` MSL + hardware GPU execution & exhaustive $2^{32}$ differential testing on physical Apple M5 Pro**, NOT native AGX binary decoding.
