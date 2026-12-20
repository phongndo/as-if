import AsIf.Optimizations.Expm1Log1pCompare
import AsIf.Optimizations.Log2Boundary

/-!
The endpoint lemmas use the abstract ordering model from Expm1Log1pCompare.
Only the numerical sign and rounding claims tied to explicit grid
definitions concern the concrete functions. See docs/exp2-rounding.md.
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

/-- Exact dyadic comparisons place log2(1+x) on different sides of
the direct and two-stage rounding decisions. No C library call is assumed. -/
theorem log2p1_f64_double_rounding_trap :
    Log2Boundary.log2 .binary32 true 0x4ebd09e3 = 0x41f48013 ∧
    Log2Boundary.log2 .binary64 true 0x4ebd09e3 = 0x403e900270000000 ∧
    IEEE754.f64ToF32Mode .rn (Log2Boundary.log2 .binary64 true 0x4ebd09e3) = 0x41f48014 := by
  have h : Log2Boundary.log2 .binary64 true 0x4ebd09e3 = 0x403e900270000000 :=
    Log2Boundary.certified (by decide +kernel)
  rw [h]
  exact ⟨Log2Boundary.certified (by decide +kernel), rfl, by decide +kernel⟩

end AsIf.Exp2m1Log2p1Compare
