# Scale-Invariant Power-of-Two Online Softmax & FlashAttention

Why does changing batch size $B$ or FlashAttention tile size $B_c$ flip LLM tokens even at `temperature = 0`?

1. **Formal Root-Cause Counterexample (`AsIf.OnlineSoftmax.standard_flash_rescale_not_distributive`)**:
   Standard FlashAttention rescales running denominators and value accumulators by $\alpha = \text{fl}(\exp(m_1 - m_2))$. Because $\alpha$ is not a power of two, IEEE-754 multiplication fails to distribute over IEEE-754 addition. We prove a minimal binary32 counterexample (`α = 0.75f`, `a = 1.0f`, `b = 1.0f + 2^(-23)`) where
   $$\text{fmul}(\alpha, \text{fadd}(a, b)) = \texttt{0x3fc00000} \neq \texttt{0x3fc00001} = \text{fadd}(\text{fmul}(\alpha, a), \text{fmul}(\alpha, b)).$$

2. **Formal Solution (`AsIf/Optimizations/OnlineSoftmax.lean`)**:
   Track the running maximum in base-2 logits as an **integer exponent** $k_t = \max_j \lfloor \tilde{x}_j + \tfrac{1}{2} \rfloor$, and rescale accumulators by exact powers of two $2^{k_{\text{old}} - k_{\text{new}}}$ (`VSCALEFPS` on AVX-512, `ldexp` on Vulkan/Metal/ARM64 — zero `exp()` calls on tile rescale!).
   Proved directly over `AsIf.IEEE754` for all formats with even `f.n` (`binary16`, `bfloat16`, `binary32`, `binary64`) and all four IEEE-754 rounding modes (`rn`, `rd`, `ru`, `rz`), strictly within `[propext, Classical.choice, Quot.sound]`:
   - `scalef_neg_int_eq_scaleDown`: IEEE-754 `scalef(a, -s)` shifts only the exponent with **0 ULP** error whenever the result remains normal.
   - `fadd_scaleDown_distrib`, `fmul_scaleDown_distrib`, `fma_scaleDown_distrib`: power-of-two scaling distributes **bit-for-bit exactly** over IEEE-754 `add`, `mul`, and `fma`.
   - `online_pow2_eq_twopass`: 1-pass tiled online accumulation (`onlineRun`) produces the **exact same IEEE-754 bit pattern** as 2-pass global accumulation (`twoPassRun`) for arbitrary tile streams under `NormalSafe` (normal intermediate range).
   - `batch_eval_invariant`: row-independent canonical chunk reduction (`C = 16`) is bit-for-bit invariant to batch size $B$.

3. **Machine-Code Proof (`AsIf/X86/OnlineRescale.lean`)**:
   [kernels/x86_64/online_rescale.S](../kernels/x86_64/online_rescale.S) (`as_if_online_rescale_add16`, **40 bytes**, AVX-512 `vbroadcastss` + `vmovups` + `vscalefps` + `vaddps` + `vmovups` + `vzeroupper` + `ret`) is decoded directly from raw ELF `.text` bytes (`decode_rescale16`), proved in `AsIf.X86.ISA` (`rescale_add16_correct`) with `Core.Returns` and exact 64-byte frame preservation, kernel-replayed via `leanchecker --fresh`, and live-pinned (`make online-rescale-text`, **SHA-256 `4ac38323424bae2b6898321b77b97051a2690e580870024d96ee6c9c13ff1df1`** across Lean, `.o`, linked binary, and live Zen 5 mapped memory).

## Four-Silicon Bit-Exact Cross-Device Verification

Using our canonical 16-lane binary reduction tree and non-contracted Estrin-Horner `exp2` polynomial (`max_err = 0.8706 ULP` across 1M samples on `[-0.5, 0.5]`), **every single physical silicon compute engine produces the exact same IEEE-754 bit hash**:

| Compute Silicon | Backend / Artifact | Softmax (`N=2048`) Hash | FlashAttention (`N=2048, d=128`) Hash | Bit Diffs (`Bc∈{16,64,256}`, `B∈{1,64}`) |
|---|---|---|---|---|
| **AMD Ryzen 9 9950X Zen 5** | AVX-512 + Lean-proved `as_if_online_rescale_add16` (`make llm-softmax`) | `5c53b4e5dc8cbbfc` | `b3fbe944e7cd576d` | **0 / 2,048** & **0 / 128** |
| **AMD RDNA 2 GPU** (`RADV RAPHAEL_MENDOCINO`) | Vulkan 1.1 SPIR-V `llm_softmax_pow2.spvasm` (`make gpu-llm`) | `5c53b4e5dc8cbbfc` | — | **0 / 2,048** |
| **Apple M5 Pro CPU** (`rex -S a`) | ARM64 `arm64-apple-darwin27.2.0` (`test-llm-softmax-arm64`) | `5c53b4e5dc8cbbfc` | `b3fbe944e7cd576d` | **0 / 2,048** & **0 / 128** |
| **Apple M5 Pro 20-Core GPU** (`rex -S a`) | Metal 4 `asif_llm.metal` (`MTLMathModeSafe` + `#pragma clang fp contract(off)`) | `5c53b4e5dc8cbbfc` | `b3fbe944e7cd576d` | **0 / 2,048** & **0 / 128** |
| **Mesa Lavapipe (CI)** | Vulkan software control (`make gpu-llm-soft`) | `5c53b4e5dc8cbbfc` | — | **0 / 2,048** |

> **Real-Silicon Compiler Finding (Metal FP Contraction)**: Even with `MTLMathModeSafe` and `MTLMathFloatingPointFunctionsPrecise`, Apple Metal contracted `w0 * v0 + w8 * v8` into a fused FMA (yielding hash `9e75e1b10e6570b4` vs `b3fbe944e7cd576d`) until `#pragma clang fp contract(off)` was added to [kernels/metal/asif_llm.metal](../kernels/metal/asif_llm.metal).

## Measured Tile-Size Drift vs Performance

### Standard FlashAttention (`exp(m₁ - m₂)`) Drift Across Tile Sizes (`Bc = 16` vs `Bc = 256`)

| Platform | Softmax Bit Diffs (`N=2048`) | FlashAttention Bit Diffs (`d=128`) | As-If Pow2 Bit Diffs |
|---|---:|---:|---:|
| Zen 5 AVX-512 CPU | **2,048 / 2,048** (max 4 ULP) | **122 / 128** (max 172 ULP) | **0 / 2,048** & **0 / 128** |
| Apple M5 Pro ARM64 CPU | **2,048 / 2,048** (max 5 ULP) | **124 / 128** (max 133 ULP) | **0 / 2,048** & **0 / 128** |
| Apple M5 Pro Metal 4 GPU | **1,965 / 2,048** (max 2 ULP) | **113 / 128** (max 125 ULP) | **0 / 2,048** & **0 / 128** |

### Real-Silicon Benchmarks (15 Paired Trials)

| Workload | Platform | Baseline | As-If Pow2 (`0` bit diffs) | Speedup |
|---|---|---|---|---:|
| Softmax (`N=2048`) | Zen 5 AVX-512 | `2.5358 ns/el` (glibc scalar) / `2.5638 ns/el` (`flash_std`) / `0.2029 ns/el` (`libmvec` AVX-512) | **0.2265 ns/el** (using `fmul_scaleDown_distrib` in Pass 2) | **11.20×** vs scalar, **11.32×** vs `flash_std`, 0.90× vs non-deterministic `libmvec` |
| FlashAttention (`N=2048, d=128`) | Zen 5 AVX-512 | `4.4987 ns/tok` (`flash_std` `Bc=64`) | **3.0360 ns/tok** (calling Lean-proved `as_if_online_rescale_add16`) | **1.48×** |
| FlashAttention (`B=64, N=2048, d=128`) | Apple M5 Pro 20-Core Metal 4 GPU | `6.2892 ns/tok` (`flash_std` `Bc=64`, 113/128 diffs) | **5.3663 ns/tok** (0 diffs vs Zen 5!) | **1.17×** |
| Softmax (`B=64, N=2048`) | Apple M5 Pro 20-Core Metal 4 GPU | `1.6966 ns/el` (`flash_std` `Bc=64`, HW `exp` SFU) | `2.2717 ns/el` (software Estrin-Horner `exp2`, 0 diffs vs Zen 5!) | 0.75× (honest cost of bit-exact SW `exp2` vs non-deterministic HW SFU) |

## Honest Scope & Caveats

- `online_pow2_eq_twopass` requires `NormalSafe` (intermediate scaled exponents remain in binary32 normal range, i.e., logit spread $\Delta k \lesssim 126$, which holds for standard LLM attention logits; extreme outliers exceeding $\Delta k > 126$ underflow into subnormals where `scaleDown` no longer equals exact shifting).
- Zen 5 AVX-512 proves the 40-byte `as_if_online_rescale_add16` kernel from raw ELF bytes; the outer loops, `exp2` polynomial, Vulkan shader, and Metal shader are verified by differential testing against the 2-pass reference and cross-silicon hash equality.
