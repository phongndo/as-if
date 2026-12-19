# Formally Verified Exact `hypot` Comparisons and Correctly-Rounded `hypot`

`hypot(x, y) = √(x² + y²)` and comparisons `hypot(x, y) < r` appear across
spatial radius queries, DBSCAN/clustering, molecular dynamics neighbor lists,
collision detection, complex norms, and geometry pipelines. Standard `libm`
implementations are slow (~1.5–8 ns/element on Zen 5 due to scaling branches),
glibc 2.44's AVX-512 `libmvec` (`_ZGVeN16vv_hypotf`, `_ZGVeN8vv_hypot`) is
**not correctly rounded** (~14–15% 1-ULP error rate), and glibc 2.44's scalar
`hypot(double, double)` itself fails correct rounding on near-boundary inputs
(26–31 errors per 4,096 near-circle binary64 pairs).

## 1. Pure Integer-Grid Specification & Pythagorean Ties

[AsIf/Float/Hypot.lean](../AsIf/Float/Hypot.lean) specifies IEEE-754-2019
§9.2.1 `hypot(x, y)` and 3D `hypot3(x, y, z)` directly over `AsIf.Float.Grid`
(completely ISA-independent), including the IEEE-754 edge rule
`hypot(±∞, NaN) = +∞`, and proves:
- `mag_correct`, `mag_optimal`, `mag_mono`, `mag_exact_sq`, `word_hypot`, `word_hypot3`.
- **Kernel-checked Pythagorean exact halfway ties** (`tie_even_binary32`,
  `tie_odd_binary32`, `tie_even_binary64`, `tie_odd_binary64` via `decide +kernel`):
  unlike `sqrt`, `div`, and `cbrt`, `hypot` admits exact halfway ties in **both**
  even and odd parities for both binary32 and binary64 (scaled `(3k, 4k, 5k)`
  triples with `5k = 2M + 1`).

[AsIf/Float/EFT.lean](../AsIf/Float/EFT.lean) formalizes general IEEE-754
error-free transformations and rounding error bounds for arbitrary `Format`,
including `round_error`, `write_nearest_error`, `fma_nearest_error`, and a
general proof of **Sterbenz's Lemma** (`sterbenz`).

## 2. Exact Comparison Elimination & CR Theorems (ISA-Independent)

[AsIf/Optimizations/HypotCompare.lean](../AsIf/Optimizations/HypotCompare.lean)
and [AsIf/Optimizations/HypotExact.lean](../AsIf/Optimizations/HypotExact.lean)
prove:

1. **Bounding-box collapse** (`hypot_lt_iff`, `hypot_le_iff`, `hypot_gt_iff`,
   `hypot_ge_iff`, `hypot3_lt_iff`): for any finite positive `r`,
   `hypot(x, y) < r ↔ |x| < r ∧ |y| < r ∧ ¬ AboveSq (X² + Y²) (r - 1)`.
2. **2-FMA & 3-FMA guarded residual bounds** (`fma2_residual_error`,
   `fma2_fast_path_decides`, `fma3_residual_error`, `fma2_uniform_guard`):
   given `cut = RN(m²)`, `t = FMA(x, x, -cut)`, and `d = FMA(y, y, t)`, a
   uniform constant `eps` proves that whenever `|d| > eps`, `d < 0 ↔ hypot(x, y) < r`
   is **100% exact** across all bit patterns.
3. **Exact binary32 resolution via binary64 Sterbenz split** (`sterbenz_split`):
   for every finite positive binary32 threshold `r` (including subnormals and
   `FLT_MAX`) and all `|y| ≤ |x| < r`, `x²`, `y²`, and `m²` are **exact** in
   binary64, and whenever `2x² ≥ m²`, `m² - x²` is **exact** by Sterbenz's Lemma.
4. **Widened binary64 correctly-rounded `hypotf`** (`HypotExact.widen_cr_f32_core`)
   and same-precision binary64 `TwoProd` + Sterbenz residual selection
   (`residual_selects_exact`, `hypot_sterbenz_exact`): because `x² + y²` is
   exact in binary64 when `|x|, |y|` are binary32 within 26 binades, and
   `RN_f32(RN_f64(√S))` cannot double-round (`53 ≥ 2·24 + 2` plus exact
   halfway-midpoint separation), `vcvtpd2ps(vsqrtpd(vfmadd213pd(x, x, y*y)))`
   is **provably correctly rounded** on every normal pair in range.

## 3. End-to-End ELF Machine-Code Verification (4 Routines Pinned)

Four assembled AVX-512 functions are proved directly from their ELF `.text`
bytes in `AsIf/X86/{HypotBlock,HypotLoop,HypotCRBlock}.lean` and pinned across
Lean, `.o`, linked binary, and live mapped memory via `make hypot-text`:

- `as_if_hypotf_lt_block16` (**121 B**, SHA-256 `e14b4627af39023b8055c8a5e9a241e75c71f9878c6ef871f49b40d5922cdcf4`)
- `as_if_hypotf_lt_row` (**456 B**, SHA-256 `5038c1b03425bd9a059b620990057f316822dc8bc887354aaf58380b965e5a12`):
  **full 2×-unrolled production AVX-512 loop** proved in
  [AsIf/X86/HypotLoop.lean](../AsIf/X86/HypotLoop.lean) (`row32_correct`) via
  loop induction over `ISA.Run` for arbitrary `n_blocks < 2⁴⁸`, covering bounds,
  permissions, memory frame preservation, `Core.Returns`, and the compact
  `(block_index << 16) | amb_mask` ambiguity log.
- `as_if_hypot_lt_block8` (**126 B**, SHA-256 `3a7821828ca81b132c3218493c6b29058a47024e7903a5d59acf1c1557a1f026`)
- `as_if_hypotf_cr_block8` (**154 B**, SHA-256 `3533f1a389e9bb092880d27d5bfe03ca1301b36f336b8fa7a3ceff65db716258`):
  second structurally different AVX-512 kernel (widened binary64 `VCVTPS2PD` +
  `VMULPD` + `VFMADD213PD` + `VSQRTPD` + `VCVTPD2PS` + exponent-band slow mask)
  proved directly from ELF bytes in [AsIf/X86/HypotCRBlock.lean](../AsIf/X86/HypotCRBlock.lean)
  (`cr_block8_correct`).

All proofs depend strictly on `[propext, Classical.choice, Quot.sound]`, pass
`tests/Audit.lean` (`7,988` theorems) and `leanchecker --fresh --verbose AsIf`.

## 4. Upstream-Grade LLVM 23 Compiler Pass (`as-if-hypot`)

[llvm/Hypot.h](../llvm/Hypot.h) (registered as `as-if-hypot` in
[llvm/AsIf.cpp](../llvm/AsIf.cpp)) rewrites all 8 ordered/unordered predicates
(`olt, ole, ogt, oge, ult, ule, ugt, uge`) on single-use `memory(none) nounwind
willreturn` calls under IEEE denormal mode, non-StrictFP, and zero fast-math flags:
- **Constant AND runtime (loop-invariant) thresholds `r`** across all $2^{32}$
  binary32 and all $2^{64}$ binary64 bit patterns.
- **Vectorizable binary32 loops**: branchless binary64 Sterbenz IR
  (auto-vectorizes to 512-bit AVX-512 with zero `hypotf` calls).
- **Branch-conditioned scalar binary32 loops** (`if (hypotf(dx, dy) < r) { ... }`):
  boxless 2-FMA fast path + cold Sterbenz fallback (zero `hypotf` calls, zero
  extra bounding-box mispredicts).
- **Binary64 2D (`hypot`) & 3D (`hypot3f`, `hypot3`, C++17 `_ZSt5hypotfff` / `_ZSt5hypotddd`)**:
  boxless 2-FMA / 3-FMA guarded fast path + cold fallback.
- Validated by FileCheck positive & refusal controls (`make hypot-ir`) and Zen 5
  native differential tests (`make hypot-native`, including Pythagorean ties).

## Scope Boundaries

- **Machine-code proved in Lean from ELF `.text` bytes**: `as_if_hypotf_lt_block16`,
  `as_if_hypotf_lt_row` (full timed FP32 2×-unrolled loop), `as_if_hypot_lt_block8`,
  and `as_if_hypotf_cr_block8`.
- **Mathematically proved in Lean (ISA-independent)**: `Hypot.lean`, `EFT.lean`,
  `HypotCompare.lean`, `HypotExact.lean`.
- **Empirically & differentially verified (not ELF-proved)**: C fallback/planner
  wrappers (`kernels/x86_64/hypot.h`, including the AVX-512 binary64 Sterbenz
  high-ambiguity fallback, `as_if_hypot_lt_row`, `as_if_hypot_cr_array`, and 3D
  `as_if_hypotf3_lt_array`), the LLVM pass C++ code (`llvm/Hypot.h`), and the
  2D/3D spatial grid drivers.
