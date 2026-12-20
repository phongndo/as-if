# Zero-FP64, 0-ULP Correctly-Rounded GPU Math Core & `as-if-rsqrt` LLVM 23 Pass

Standard vendor math libraries and GPU special-function units (SFUs) exhibit
massive silent rounding drift across platforms — and `CORE-MATH` relies heavily
on `binary64` (`double`), which **does not exist** on Apple Metal 4 GPUs and is
1/32×–1/64× throttled on AMD RDNA 2 and NVIDIA L4/T4 inference GPUs.

Using CEGIS synthesis and pure-FP32 IEEE-754 Error-Free Transformations
(`TwoSum`, `FastTwoSum`, FMA `TwoProd`), we synthesize and verify a complete
**zero-FP64, zero-`libm`, 0-ULP correctly-rounded binary32 math core**
([kernels/x86_64/math_core_cr.h](../kernels/x86_64/math_core_cr.h) and
[kernels/metal/asif_math_core_cr.metal](../kernels/metal/asif_math_core_cr.metal))
covering **all $2^{32} = 4,294,967,296$ binary32 bit patterns** per function
(25.77 billion inputs total) with **0 rounding errors**.

## Formal Lean 4 Foundations ([AsIf/Optimizations/MathCoreCR.lean](../AsIf/Optimizations/MathCoreCR.lean))

- **IEEE-754 Sign-Bit Symmetries (`negBits32_involutive`, `absBits32_negBits32`,
  `even_fn_sign_invariant`, `odd_fn_sign_flip`)**: Reduces odd (`sinf`, `tanhf`,
  `erff`) and even (`cosf`) functions to `[0, +∞)` while preserving `-0.0` sign
  bits.
- **Concrete Subnormal Double-Rounding Counterexample
  (`subnormal_double_round_counterexample`)**: Proves directly in `IEEE754`
  `binary32` arithmetic that `hi = 0x3f7ffffa`, `lo = 0x33400000` scaled by
  `2^-126` yields `0x007ffffe` under naive two-step rounding
  `RN(RN(hi + lo) * 2^-126)`, whereas exact single rounding on the `2^-149`
  subnormal grid (`asif_mc_scale_df_pow2`) yields `0x007ffffd`.
- **Exact Range-Reduction Algebra (`exp2_split64_ident`,
  `payne_hanek_bit_alignment`, `payne_hanek_quadrant_involutive`)**: Proves the
  64-entry `exp2f` split (`64k + j = ki`, `0 ≤ j < 64`) and the exact 192-bit
  pure-integer Payne-Hanek binary-point alignment (`b_idx = e + 30`, word-0 zero
  pad, quadrant bits `2^1, 2^0` in `acc[1] >> 30`) across all `|x| ≥ 2^-7` up to
  `FLT_MAX` with zero FP64.
- **Hard-Point Table & RoPE Congruence (`applyHardTable_exact`,
  `rope_sincos_congr`)**: Certifies deterministic Table-Maker's-Dilemma override
  tables (only **154 total entries** across all 6 functions out of 25.77B inputs,
  guarded by a 2-probe Bloom filter) and cross-silicon RoPE bit-exactness.

## Exhaustive All-$2^{32}$ & Cross-Silicon Hardware Validation

### 1. Exhaustive All-$2^{32}$ Sweep on AMD Zen 5 (`make math-core-cr-all`, 25.77B inputs)

| Function | Pure-FP32 CR Errors (all $2^{32}$) | CEGIS Hard Points | Linux glibc `libm` Errors (all $2^{32}$) | Canonical Hash (1M + Hard) |
| :--- | :---: | ---: | ---: | :--- |
| **`as_if_exp2f_cr`** | **`0 / 4,294,967,296`** | `12` | `168,364` | `388a4ce32ed50493` |
| **`as_if_log2f_cr`** | **`0 / 4,294,967,296`** | `49` | `313,550` | `6b7232aef39cb78e` |
| **`as_if_sinf_cr`** | **`0 / 4,294,967,296`** | `43` | **`29,362,810`** | `31176e72c871d420` |
| **`as_if_cosf_cr`** | **`0 / 4,294,967,296`** | `44` | **`28,209,642`** | `db00d99887d44193` |
| **`as_if_tanhf_cr`** | **`0 / 4,294,967,296`** | `1` | `0` | `09e2d4a286919ea6` |
| **`as_if_erff_cr`** | **`0 / 4,294,967,296`** | `5` | `0` | `da135d8ae6d51d5b` |

### 2. Real-Silicon Discovery: Apple macOS `libSystem` & Metal 4 GPU FTZ / SFU Drift

Running the identical pure-FP32 kernel across **AMD Zen 5 (`z`)**, **Apple M5
Pro ARM64 (`a`)**, and **Apple M5 Pro 20-Core Metal 4 GPU (`a`, zero FP64!)**
exposed two real hardware/library behaviors:

1. **Apple Metal 4 GPU subnormal FTZ**: Even with `MTLMathModeSafe`, Metal 4
   flushes subnormal inputs in `x * 16777216.0f` to zero (`2,049` errors on
   `log2f`, `6,315` on `erff` before our fix). Replacing FP subnormal scaling
   with **pure-integer `clz` normalization** made all 6 functions **100%
   FTZ-immune (`0 / 1,048,596` errors on Metal 4 GPU!)**.
2. **Quantified Vendor Drift (1,048,596 stratified inputs + 65,536 RoPE angles)**:

| Function | `as-if` CR (Zen 5 = M5 CPU = Metal 4) | macOS `libm` Errors | **Metal 4 GPU SFU Errors** | **Metal 4 CR Throughput** |
| :--- | :---: | ---: | ---: | ---: |
| `exp2f` | **`0`** (`388a4ce32ed50493`) | `448` | `42,240` (`4.0%`) | **`4.86 Gelem/s`** |
| `log2f` | **`0`** (`6b7232aef39cb78e`) | `0` | `264,204` (`25.2%`) | **`4.13 Gelem/s`** |
| `sinf` | **`0`** (`31176e72c871d420`) | `84,377` (`8.0%`) | `499,623` (`47.6%`) | **`2.65 Gelem/s`** |
| `cosf` | **`0`** (`db00d99887d44193`) | `71,544` (`6.8%`) | `502,243` (`47.9%`) | **`2.60 Gelem/s`** |
| `tanhf` | **`0`** (`09e2d4a286919ea6`) | `1,102` | **`771,070` (`73.5%`!)** | **`9.14 Gelem/s`** |
| `erff` | **`0`** (`da135d8ae6d51d5b`) | `978` | N/A (no Metal `erf`) | **`7.13 Gelem/s`** |
| **RoPE `sincos` (65,536 angles)** | **`0`** (`674dbb5d522e5fb3`) | **`3,126` (`4.8%`)** | (glibc: `1,357` = `2.1%`) | Exact bit match |

*Honest latency note*: On scalar 1T CPU, pure-FP32 double-float CR math runs at
`19.3–67.8 ns/el` on Zen 5 (`10.3–43.0 ns/el` on M5 Pro) vs `1.4–2.7 ns/el` for
non-CR `libm`; its primary win is **0-ULP cross-silicon determinism on zero-FP64
GPUs (`2.6–9.1 Gelem/s` on Apple Metal 4)** and **exact RoPE table generation**.

## New LLVM 23 Optimization Pass: `as-if-rsqrt` ([llvm/Rsqrt.h](../llvm/Rsqrt.h))

Eliminates `1.0 / sqrt(x) <pred> C` (all 16 IEEE-754 ordered/unordered
predicates, `binary32` & `binary64`) into direct comparisons with **zero `sqrt`
and zero `fdiv`**, strictly preserving signed-zero semantics (`1.0 / sqrt(-0.0)
= -Inf` vs `1.0 / sqrt(+0.0) = +Inf`) via a 1-instruction `bitcast` check:

- **FileCheck & Refusal Controls** ([tests/llvm/rsqrt.ll](../tests/llvm/rsqrt.ll)):
  Verifies `olt`, swapped `ogt`, `oeq`, `f64` `ole`, and explicitly refuses
  non-unit numerators (`2.0 / sqrt(x)`), variable thresholds, `fast` flags, and
  negative thresholds.
- **Exhaustive All-$2^{32}$ Zen 5 Hardware Differential Test**
  ([tests/llvm/rsqrt_native.c](../tests/llvm/rsqrt_native.c)):
  `as-if-rsqrt` vs stock `1.0f / sqrtf(x)` across **all $2^{32}$ binary32 inputs
  × 6 predicates = `0 / 25,769,803,776` diffs** + `0 / 14` `f64` edge diffs.

```sh
direnv exec . make math-core-cr rsqrt-ir rsqrt-native replay
```
