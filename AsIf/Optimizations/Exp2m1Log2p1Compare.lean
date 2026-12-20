import AsIf.Optimizations.Expm1Log1pCompare
import AsIf.Optimizations.Log2Boundary
import AsIf.Optimizations.Exp2m1Boundary

/-!
The exp2m1 endpoint thresholds and log2p1 rounding witness use exact
comparisons of grid powers. The shifted-pole theorem remains conditional
on a monotonicity and endpoint interface. None proves the emitted LLVM.
-/

namespace AsIf.Exp2m1Log2p1Compare

open AsIf.TanhErfCompare AsIf.AsinAcosCompare AsIf.Expm1Log1pCompare

/-- Among negative finite inputs, the result is -1 exactly for x ≤ -25.
Here u is the binary32 magnitude code, including zero. -/
theorem exp2m1_lower_plateau_refutation (u : Nat) (hu : u < Format.binary32.inf) :
    Exp2m1Boundary.exp2m1 .binary32 (Format.binary32.sign + u) = 0xbf800000 ↔
      0x41c80000 ≤ u := by
  have hs : u < Format.binary32.sign := Nat.lt_trans hu (by decide)
  have ge : Format.binary32.sign ≤ Format.binary32.sign + u := Nat.le_add_right _ _
  have hm : (Format.binary32.sign + u) % Format.binary32.sign = u := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hs]
  simp only [Exp2m1Boundary.exp2m1, decide_eq_true ge, ↓reduceIte, hm]
  change Format.binary32.sign + _ = Format.binary32.sign + 0x3f800000 ↔ _
  rw [Nat.add_left_cancel_iff, Exp2m1Boundary.negative_plateau]

/-- Among nonnegative finite inputs, the result is +∞ exactly for x ≥ 128. -/
theorem exp2m1_upper_overflow_refutation (u : Nat) (hu : u < Format.binary32.inf) :
    Exp2m1Boundary.exp2m1 .binary32 u = Format.binary32.inf ↔ 0x43000000 ≤ u := by
  have hs : u < Format.binary32.sign := Nat.lt_trans hu (by decide)
  simp only [Exp2m1Boundary.exp2m1, decide_eq_false (Nat.not_le_of_gt hs),
    Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hs, Nat.zero_add]
  exact Exp2m1Boundary.overflow u

/-- Conditional on the supplied domain and endpoint laws. -/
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
