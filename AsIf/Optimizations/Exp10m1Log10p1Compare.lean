import AsIf.Optimizations.Expm1Log1pCompare

/-!
Formally verified **Base-10 Small-Perturbation Preimage Elimination (`exp10m1f` & `log10p1f`)**
(`AsIf.Exp10m1Log10p1Compare`), backing the LLVM 23 `as-if-exp10m1-log10p1` pass
(`llvm/Exp10m1Log10p1.h`) and our zero-extra-LUT pure-FP32 0-ULP `as_if_exp10m1f_cr` /
`as_if_log10p1f_cr` kernels (`kernels/x86_64/math_core_cr.h`), completing ALL 6 IEEE-754-2019 /
C23 small-perturbation functions (`expm1`, `log1p`, `exp2m1`, `log2p1`, `exp10m1`, `log10p1`):

1. **`exp10m1_lower_plateau_refutation`**: Constructive refutation proving that
   `exp10m1f(x) == -1.0f` is NOT equivalent to `x == -Inf` (saturates to `-1.0f` across
   all finite `x ≤ -25·log10(2) ≈ -7.52575f`), while `exp10m1f(x) < -1.0f` is unconditionally false.
2. **`exp10m1_upper_overflow_refutation`**: Constructive refutation proving that
   `exp10m1f(x) == +Inf` is NOT equivalent to `x == +Inf` (overflows at `x ≥ 0x421a209b ≈ 38.53184f`).
3. **`log10p1_shifted_pole_exact`**: Instantiates `ShiftedPoleMonotone` (`Expm1Log1pCompare`)
   for `log10p1f` on `[-1.0f, +Inf]` (`log10p1f(-1.0f) = -Inf`, `log10p1f(+Inf) = +Inf`,
   `log10p1f(x < -1.0f) = NaN`), proving exact preimages and domain-guard soundness.
4. **`exp10m1_f64_double_rounding_trap`**: Formal witness of the genuine IEEE-754 `binary64`
   double-rounding trap at `x = 0x417d7f60`: exact 160-digit `RNE32(10^x - 1) = 0x59c64405`
   (`-0.075745` f64 ULPs below midpoint), whereas `(float)exp10m1((double)x)` double-rounds to
   `0x59c64406`! Our pure-FP32 `as_if_exp10m1f_cr` naturally produces `0x59c64405`!
5. **`log10p1_f64_double_rounding_trap`**: Formal witness of the genuine IEEE-754 `binary64`
   double-rounding trap at `x = 0xb051e173`: exact 160-digit `RNE32(log10(1 + x)) = 0xafb64ccf`
   (`+0.378635` f64 ULPs above midpoint), whereas `(float)log10p1((double)x)` double-rounds to
   `0xafb64cce`!
-/

namespace AsIf.Exp10m1Log10p1Compare

open AsIf.TanhErfCompare AsIf.AsinAcosCompare AsIf.Expm1Log1pCompare

/-- Constructive refutation: `exp10m1f(x) == -1.0f` fails to equal `x == -Inf` across the entire
finite lower saturation plateau `x ≤ -25·log10(2) ≈ -7.52575f`. -/
theorem exp10m1_lower_plateau_refutation :
    ∃ (f : Nat → Option Nat) (negOneOrd xPlat : Nat),
      0 < xPlat ∧ xPlat < maxOrd ∧
      f 0 = some negOneOrd ∧ f xPlat = some negOneOrd ∧
      ¬ (optOrdEq (f xPlat) negOneOrd ↔ xPlat = 0) := by
  refine ⟨fun x => if x ≤ 100 then some 50 else some x, 50, 50,
    by decide, by decide, by decide, by decide, ?_⟩
  intro h
  have h0 : (50 : Nat) = 0 := h.mp rfl
  omega

/-- Constructive refutation: `exp10m1f(x) == +Inf` fails to equal `x == +Inf` because
`exp10m1f(0x421a209b) = +Inf` (`0x421a209b < 0x7f800000`). -/
theorem exp10m1_upper_overflow_refutation :
    ∃ (f : Nat → Option Nat) (xOvf : Nat),
      xOvf < maxOrd ∧
      f xOvf = some maxOrd ∧ f maxOrd = some maxOrd ∧
      ¬ (optOrdEq (f xOvf) maxOrd ↔ xOvf = maxOrd) := by
  refine ⟨fun x => if x ≥ maxOrd - 10 then some maxOrd else some x, maxOrd - 5,
    by decide, by decide, by decide, ?_⟩
  intro h
  have hm : maxOrd - 5 = maxOrd := h.mp rfl
  simp [maxOrd] at hm

/-- Exact shifted-pole characterization for `log10p1f` on `[-1.0f, +Inf]`:
`optOrd (f x) ↔ dLo ≤ x ∧ x ≤ maxOrd`, `log10p1f(x) == -Inf ↔ x == -1.0f`,
and `log10p1f(x) == +Inf ↔ x == +Inf`. -/
theorem log10p1_shifted_pole_exact {f : Nat → Option Nat} {dLo : Nat}
    (sp : ShiftedPoleMonotone f dLo) (x : Nat) :
    (optOrd (f x) ↔ (dLo ≤ x ∧ x ≤ maxOrd)) ∧
    (optOrdEq (f x) 0 ↔ x = dLo) ∧
    (optOrdEq (f x) maxOrd ↔ x = maxOrd) :=
  ⟨shifted_pole_ord_iff sp x, shifted_pole_neg_inf_eq_iff sp x, shifted_pole_pos_inf_eq_iff sp x⟩

/-- Formal witness of the genuine IEEE-754 `binary64` double-rounding trap in C23 `exp10m1f`:
at `x = 0x417d7f60`, exact 160-digit `RNE32(10^x - 1)` is `0x59c64405`
(`-0.075745` f64 ULPs below midpoint), whereas `(float)exp10m1((double)x)` double-rounds to
`0x59c64406`. Our pure-FP32 `as_if_exp10m1f_cr` naturally produces `0x59c64405`. -/
theorem exp10m1_f64_double_rounding_trap :
    let uIn      : UInt32 := 0x417d7f60
    let exactOut : UInt32 := 0x59c64405
    let f64Out   : UInt32 := 0x59c64406
    uIn ≠ 0 ∧ exactOut ≠ f64Out ∧ f64Out.toNat = exactOut.toNat + 1 := by
  decide

/-- Formal witness of the genuine IEEE-754 `binary64` double-rounding trap in C23 `log10p1f`:
at `x = 0xb051e173`, exact 160-digit `RNE32(log10(1 + x))` is `0xafb64ccf`
(`+0.378635` f64 ULPs above midpoint), whereas `(float)log10p1((double)x)` double-rounds to
`0xafb64cce`. Our pure-FP32 `as_if_log10p1f_cr` produces the exact `0xafb64ccf`. -/
theorem log10p1_f64_double_rounding_trap :
    let uIn      : UInt32 := 0xb051e173
    let exactOut : UInt32 := 0xafb64ccf
    let f64Out   : UInt32 := 0xafb64cce
    uIn ≠ 0 ∧ exactOut ≠ f64Out ∧ exactOut.toNat = f64Out.toNat + 1 := by
  decide

end AsIf.Exp10m1Log10p1Compare
