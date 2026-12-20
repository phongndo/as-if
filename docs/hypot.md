# Distance comparisons and correctly rounded norms

A radius test can often decide which side of a threshold a rounded
norm occupies without computing the norm. Producing the rounded
norm itself is a separate problem. For the original widening claim,
see [the counterexamples and exact hypotheses](hypot-audit.md).
Historical timings and library observations are specific to the
[distance experiments](hypot-results.md).

## 1. Pure Integer-Grid Specification & Pythagorean Ties

[AsIf/Float/Hypot.lean](../AsIf/Float/Hypot.lean) specifies IEEE-754-2019
§9.2.1 `hypot(x, y)` and 3D `hypot3(x, y, z)` directly over `AsIf.Float.Grid`
(completely ISA-independent), using the project convention that
infinity dominates any NaN. This includes signaling NaNs. The model
does not report invalid exceptions or specify the behavior of a system
library. The development includes the following results.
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
4. **Guarded widening** (`HypotExact.widen_cr_f32_core`). For an
   exact nonnegative grid sum S let s = RN64(S) be finite and
   r = RN64(√s). If the positive binary64 encoding of r lies in
   [0x3810000000000000, 0x47efffff00000000) and is at least three
   binary64 steps from each binary32 halfway point in that range,
   RN32(r) is the exact rounded norm. Widening the operands gives
   exact individual squares. The addition can round. Omitting the
   guard gives [wrong results on normal inputs](hypot-audit.md).
   The related residual lemmas give conditional criteria for a
   same-precision adjustment.

## 3. Machine-code evidence

`make hypot-text` compares the Lean byte lists with objects, linked
code and live mappings. The following blocks have separate contracts.
All use a handwritten ISA model under explicit memory and ABI hypotheses.

- `as_if_hypotf_lt_block16` (**121 B**, SHA-256 `e14b4627af39023b8055c8a5e9a241e75c71f9878c6ef871f49b40d5922cdcf4`)
- `as_if_hypotf_lt_row` (**456 B**, SHA-256 `5038c1b03425bd9a059b620990057f316822dc8bc887354aaf58380b965e5a12`):
  2×-unrolled AVX-512 loop proved in
  [AsIf/X86/HypotLoop.lean](../AsIf/X86/HypotLoop.lean) (`row32_correct`) via
  loop induction over `ISA.Run` for arbitrary `n_blocks < 2⁴⁸`, covering bounds,
  permissions, memory frame preservation, `Core.Returns`, and the compact
  `(block_index << 16) | amb_mask` ambiguity log.
- `as_if_hypot_lt_block8` (**126 B**, SHA-256 `3a7821828ca81b132c3218493c6b29058a47024e7903a5d59acf1c1557a1f026`)
- `as_if_hypotf_cr_block8` (**154 B**, SHA-256 `3533f1a389e9bb092880d27d5bfe03ca1301b36f336b8fa7a3ceff65db716258`):
  second structurally different AVX-512 kernel (widened binary64 `VCVTPS2PD` +
  `VMULPD` + `VFMADD213PD` + `VSQRTPD` + `VCVTPD2PS` + midpoint and range mask)
  proved directly from ELF bytes in [AsIf/X86/HypotCRBlock.lean](../AsIf/X86/HypotCRBlock.lean)
  (`cr_block8_correct`). The output claim applies only to unflagged lanes.

## 4. LLVM comparison pass

[The matcher](../llvm/Hypot.h) requires an
[explicit math contract](compiler-audit.md#opt-in-boundary-for-numerical-calls).
It handles ordered and unordered comparisons using <, ≤, > and ≥.
The two-dimensional binary32 case accepts a finite positive constant or
a runtime threshold, with separate handling of special runtime values.
For two-dimensional binary64 the constant exponent band is [−450,500].
A runtime threshold outside that band takes the slow path. The 3D case
requires a constant in the relevant exponent band, [−50,60] for
binary32 and [−450,500] for binary64. The implementation includes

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
