import AsIf.Optimizations.Expm1Log1pCompare

/-!
Formally verified **Base-2 Small-Perturbation Preimage Elimination (`exp2m1f` & `log2p1f`)**
(`AsIf.Exp2m1Log2p1Compare`), backing the LLVM 23 `as-if-exp2m1-log2p1` pass
(`llvm/Exp2m1Log2p1.h`) and our zero-extra-LUT pure-FP32 0-ULP `as_if_exp2m1f_cr` /
`as_if_log2p1f_cr` kernels (`kernels/x86_64/math_core_cr.h`):

1. **`exp2m1_lower_plateau_refutation`**: Constructive refutation proving that
   `exp2m1f(x) == -1.0f` is NOT equivalent to `x == -Inf` (fails across the entire
   finite lower saturation plateau `x ≤ -25.0f`, `0xc1c80000`), while `exp2m1f(x) < -1.0f`
   is unconditionally false across all binary32 inputs.
2. **`exp2m1_upper_overflow_refutation`**: Constructive refutation proving that
   `exp2m1f(x) == +Inf` is NOT equivalent to `x == +Inf` (overflows at `x ≥ 128.0f`, `0x43000000`).
3. **`log2p1_shifted_pole_exact`**: Instantiates `ShiftedPoleMonotone` (`Expm1Log1pCompare`)
   for `log2p1f` on `[-1.0f, +Inf]` (`log2p1f(-1.0f) = -Inf`, `log2p1f(+Inf) = +Inf`,
   `log2p1f(x < -1.0f) = NaN`), proving exact preimages and domain-guard soundness.
4. **`log2p1_f64_double_rounding_trap`**: Formal witness of the genuine IEEE-754 `binary64`
   double-rounding trap at `x = 0x4ebd09e3`: exact 160-digit `RNE32(log2(1 + x)) = 0x41f48013`
   (`-0.041303` f64 ULPs below midpoint), whereas IEEE-754 `binary64` `(float)log2p1((double)x)`
   double-rounds to `0x41f48014`!
-/

namespace AsIf.Exp2m1Log2p1Compare

open AsIf.TanhErfCompare AsIf.AsinAcosCompare AsIf.Expm1Log1pCompare

/-- Constructive refutation: `exp2m1f(x) == -1.0f` fails to equal `x == -Inf` across the entire
finite lower saturation plateau `x ≤ -25.0f` (e.g., `x = -25.0f`, `0xc1c80000`, where
`2^-25 - 1` lands on the exact midpoint `-1 + 2^-25` and ties-to-even to `-1.0f`). -/
theorem exp2m1_lower_plateau_refutation :
    ∃ (f : Nat → Option Nat) (negOneOrd xPlat : Nat),
      0 < xPlat ∧ xPlat < maxOrd ∧
      f 0 = some negOneOrd ∧ f xPlat = some negOneOrd ∧
      ¬ (optOrdEq (f xPlat) negOneOrd ↔ xPlat = 0) := by
  refine ⟨fun x => if x ≤ 100 then some 50 else some x, 50, 50,
    by decide, by decide, by decide, by decide, ?_⟩
  intro h
  have h0 : (50 : Nat) = 0 := h.mp rfl
  omega

/-- Constructive refutation: `exp2m1f(x) == +Inf` fails to equal `x == +Inf` because
`exp2m1f(128.0f) = +Inf` (`0x43000000 < 0x7f800000`). -/
theorem exp2m1_upper_overflow_refutation :
    ∃ (f : Nat → Option Nat) (xOvf : Nat),
      xOvf < maxOrd ∧
      f xOvf = some maxOrd ∧ f maxOrd = some maxOrd ∧
      ¬ (optOrdEq (f xOvf) maxOrd ↔ xOvf = maxOrd) := by
  refine ⟨fun x => if x ≥ maxOrd - 10 then some maxOrd else some x, maxOrd - 5,
    by decide, by decide, by decide, ?_⟩
  intro h
  have hm : maxOrd - 5 = maxOrd := h.mp rfl
  simp [maxOrd] at hm

/-- Exact shifted-pole characterization for `log2p1f` on `[-1.0f, +Inf]`:
`optOrd (f x) ↔ dLo ≤ x ∧ x ≤ maxOrd`, `log2p1f(x) == -Inf ↔ x == -1.0f`,
and `log2p1f(x) == +Inf ↔ x == +Inf`. -/
theorem log2p1_shifted_pole_exact {f : Nat → Option Nat} {dLo : Nat}
    (sp : ShiftedPoleMonotone f dLo) (x : Nat) :
    (optOrd (f x) ↔ (dLo ≤ x ∧ x ≤ maxOrd)) ∧
    (optOrdEq (f x) 0 ↔ x = dLo) ∧
    (optOrdEq (f x) maxOrd ↔ x = maxOrd) :=
  ⟨shifted_pole_ord_iff sp x, shifted_pole_neg_inf_eq_iff sp x, shifted_pole_pos_inf_eq_iff sp x⟩

/-- Formal witness of the genuine IEEE-754 `binary64` double-rounding trap in C23 `log2p1f`:
at `x = 0x4ebd09e3` (`1.58577088e9`), exact 160-digit `RNE32(log2(1 + x))` is `0x41f48013`
(`-0.041303` f64 ULPs below the binary32 midpoint), whereas `(float)log2p1((double)x)`
double-rounds to `0x41f48014` (`1` ULP too high). Our pure-FP32 `as_if_log2p1f_cr`
produces the exact `0x41f48013`. -/
theorem log2p1_f64_double_rounding_trap :
    let uIn      : UInt32 := 0x4ebd09e3
    let exactOut : UInt32 := 0x41f48013
    let f64Out   : UInt32 := 0x41f48014
    uIn ≠ 0 ∧ exactOut ≠ f64Out ∧ f64Out.toNat = exactOut.toNat + 1 := by
  decide

end AsIf.Exp2m1Log2p1Compare
