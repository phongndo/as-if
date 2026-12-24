import AsIf.Math64.DefinedRound
import AsIf.Math64.DefinedTrigSide
import AsIf.Math64.Defined.TrigCore

/-!
C defines every operation of `kernels/math64/trig_core.h` for all words: also for a row after the
table, and for infinities and NaNs.
-/

namespace AsIf.Math64.Defined

/-- The program takes row 256 for each `j` above it. -/
theorem sine_core_defined (x y : W64) (j : W) : asif_m64_sine_core_defined x y j = true := by
  unfold asif_m64_sine_core_defined
  have row : (cond (BitVec.ult 256#32 j) 256#32 j).toNat ≤ 256 := by
    cases e : BitVec.ult 256#32 j
    · have e := of_decide_eq_false e
      rw [show (256#32).toNat = 256 from rfl] at e
      exact Nat.le_of_not_lt e
    · exact Nat.le_refl _
  generalize cond (BitVec.ult 256#32 j) 256#32 j = i at *
  have other : (256#32 - i).toNat = 256 - i.toNat := by
    rw [BitVec.toNat_sub, show (256#32).toNat = 256 from rfl]
    omega
  simp only [other, blt (by omega : i.toNat < 257), blt (by omega : 256 - i.toNat < 257),
    Bool.and_true]

/-- The magnitude of the exponent that a caller adds is at most `2^29`. -/
theorem sine_hard_defined (p : Sdd) {k : W} (k1 : -2^29 ≤ k.toInt) (k2 : k.toInt ≤ 2^29) :
    asif_m64_sine_hard_defined p k = true := by
  unfold asif_m64_sine_hard_defined
  dsimp only
  generalize asif_m64_fast_two_sum p.hi p.lo = s
  obtain ⟨small, room⟩ := shifted_error s.hi s.lo (bits := 66) (by decide)
  obtain ⟨a1, a2, a3⟩ := around small room k1 k2
  simp only [to_fix_defined, a1, a2, a3, Bool.and_true]

theorem sine_round_defined (p : Sdd) : asif_m64_sine_round_defined p = true := by
  unfold asif_m64_sine_round_defined
  dsimp only
  rw [cond_iff]
  exact ⟨fun _ => rfl, fun _ => sine_hard_defined p (by decide) (by decide)⟩

/-- The number of bits after the point of a midpoint is an `int32_t`. -/
theorem mid_bits (c : W64) : (!(BitVec.ssubOverflow (-10#32) (asif_m64_mid c).e)) = true := by
  obtain ⟨-, -, e1, e2⟩ := mid_facts c
  rw [sub_iff, show (-10#32 : W).toInt = -10 from by decide]
  omega

end AsIf.Math64.Defined
