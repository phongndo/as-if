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
§9.2.1 `hypot(x, y)` and 3D `hypot3(x, y, z)` directly over `AsIf.Float.Grid`,
including the IEEE-754 edge rule `hypot(±∞, NaN) = +∞`, and proves:
- `mag_correct`, `mag_optimal`, `mag_mono`, `mag_exact_sq`, `word_hypot`, `word_hypot3`.
- **Kernel-checked Pythagorean exact halfway ties** (`tie_even_binary32`,
  `tie_odd_binary32`, `tie_even_binary64`, `tie_odd_binary64` via `decide +kernel`):
  unlike `sqrt` and `div`, `hypot` admits exact halfway ties in **both** even
  and odd parities for both binary32 and binary64 (e.g. scaled `(3k, 4k, 5k)`
  triples with `5k = 2M + 1`). Any bit-exact algorithm must respect
  round-to-nearest-even parity on the fallback path.

[AsIf/Float/EFT.lean](../AsIf/Float/EFT.lean) formalizes general IEEE-754
error-free transformations and rounding error bounds for arbitrary `Format`,
including `round_error`, `write_nearest_error`, `fma_nearest_error`, and a
general proof of **Sterbenz's Lemma** (`sterbenz`).

## 2. Exact Comparison Elimination Theorems

[AsIf/Optimizations/HypotCompare.lean](../AsIf/Optimizations/HypotCompare.lean)
proves four core results for any binary IEEE-754 `Format`:

1. **Bounding-box collapse** (`hypot_lt_iff`, `hypot_le_iff`, `hypot_gt_iff`,
   `hypot_ge_iff`, `hypot3_lt_iff`): for any finite positive `r`,
   `hypot(x, y) < r ↔ |x| < r ∧ |y| < r ∧ ¬ AboveSq (X² + Y²) (r - 1)`.
   This simultaneously disposes of NaNs, `±Inf` (including `hypot(±∞, NaN) = +∞`),
   negative signs, signed zeros, and out-of-box inputs with zero extra branches.
2. **2-FMA & 3-FMA guarded residual bounds** (`fma2_residual_error`,
   `fma2_fast_path_decides`, `fma3_residual_error`, `fma2_uniform_guard`):
   given `cut = RN(m²)` (where `m` is the exact rounding midpoint below `r`),
   `t = FMA(x, x, -cut)`, and `d = FMA(y, y, t)`, a single uniform constant
   `eps` satisfying `2·spacing(cap) + spacing(dcap) ≤ 2·eps` automatically
   guarantees finiteness of `t` and `d` for all `|x|, |y| < r` and proves that
   whenever `|d| > eps`, `d < 0 ↔ hypot(x, y) < r` is **100% exact** across all
   bit patterns.
3. **Exact binary32 resolution via binary64 Sterbenz split** (`sterbenz_split`):
   for every finite positive binary32 threshold `r` (including subnormals and
   `FLT_MAX`) and all `|y| ≤ |x| < r`, `x²`, `y²`, and `m²` are **exact** in
   binary64 (`≤ 50` bits), and whenever `2x² ≥ m²`, `m² - x²` is **exact** in
   binary64 by Sterbenz's Lemma. This resolves every binary32 comparison
   branchlessly with zero `sqrt` and zero `libm` calls.
4. **Same-precision correctly-rounded `hypot`** ([AsIf/Optimizations/HypotExact.lean](../AsIf/Optimizations/HypotExact.lean)):
   proves `residual_selects_exact` and `hypot_sterbenz_exact` for `TwoProd` +
   Sterbenz residual selection (`as_if_hypotf_cr_array`, `as_if_hypot_cr_array`).

## 3. End-to-End ELF Machine-Code Verification

[AsIf/X86/HypotBlock.lean](../AsIf/X86/HypotBlock.lean) verifies the actual
assembled AVX-512 `.text` in [kernels/x86_64/hypot_lt.S](../kernels/x86_64/hypot_lt.S):
- `as_if_hypotf_lt_block16`: **121 bytes**, SHA-256
  `e14b4627af39023b8055c8a5e9a241e75c71f9878c6ef871f49b40d5922cdcf4`
- `as_if_hypot_lt_block8`: **126 bytes**, SHA-256
  `3a7821828ca81b132c3218493c6b29058a47024e7903a5d59acf1c1557a1f026`

Both `block16_correct` (all $2^{64}$ binary32 pairs per lane) and
`block8_correct` (all $2^{128}$ binary64 pairs per lane) prove:
- Exact decoding of the raw byte list (`decode32`, `decode64` by `decide +kernel`).
- Permission safety (`Safe`), memory frame preservation, and System V AMD64 ABI
  return and callee-saved preservation (`Core.Returns`).
- For every lane `i` with `ambMask[i] = 0`, `resMask[i] = ordLt (hypot x_i y_i) r`.
- Dependencies restricted strictly to `[propext, Classical.choice, Quot.sound]`,
  verified by `tests/Audit.lean` and `leanchecker --fresh --verbose AsIf`.
- `make hypot-text` pins both Lean byte constants against `build/hypot_lt-x86_64.o`,
  linked `build/test-hypot`, and live mapped memory via `tools/check_text.py`.
- `make hypot` tests guard-page boundaries (`PROT_NONE`), all 4 Pythagorean
  tie witnesses, NaN/`±Inf`/subnormals, 3D `hypot3`, and 393,216×2 adversarial
  near-circle sweeps (also clean under ASan + UBSan).

## 4. LLVM 23 Compiler Pass (`as-if-hypot`)

[llvm/Hypot.h](../llvm/Hypot.h) (registered as `as-if-hypot` in
[llvm/AsIf.cpp](../llvm/AsIf.cpp)) rewrites `fcmp {olt,ole,ogt,oge,ult,ule,ugt,uge}`
on single-use `memory(none) nounwind willreturn` calls to `hypotf`/`hypot`
against a constant finite positive threshold under IEEE denormal mode and
non-StrictFP, with no fast-math flags:
- **Binary32 (`hypotf`)**: lowers to the 10-instruction branchless binary64
  Sterbenz IR, which stock LLVM 23 LoopVectorize automatically vectorizes into
  512-bit AVX-512 `zmm` loops under `-fno-fast-math -ffp-contract=off`.
- **Binary64 (`hypot`)**: lowers to the guarded 2-FMA fast path with a cold
  fallback (`1 : 1,048,576` branch weight) to the original `hypot` call.
- Tested via FileCheck positive & negative refusal controls (`make hypot-ir`,
  [tests/llvm/hypot.ll](../tests/llvm/hypot.ll)) and Zen 5 native differential
  execution (`make hypot-native`, [tests/llvm/hypot_native.c](../tests/llvm/hypot_native.c)).

## Scope Boundaries

- **Mathematically proved in Lean**: `Hypot.lean`, `EFT.lean`, `HypotCompare.lean`,
  `HypotExact.lean`, and machine-code blocks `as_if_hypotf_lt_block16` &
  `as_if_hypot_lt_block8` (`HypotBlock.lean`).
- **Validated empirically + differentially (not machine-code proved)**: the 2×-unrolled
  row loops (`as_if_hypotf_lt_row`, `as_if_hypot_lt_row`), C fallback/planner
  wrappers (`kernels/x86_64/hypot.h`), AVX-512 `as_if_hypotf_cr_array` /
  `as_if_hypot_cr_array`, 3D `as_if_hypotf3_lt_array`, the LLVM pass C++ code
  (`llvm/Hypot.h`), and the spatial grid driver.
