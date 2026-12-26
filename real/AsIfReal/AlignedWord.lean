import AsIfReal.ReductionBounds

namespace AsIfReal.ReductionBounds

open AsIf.MathCore

/-- Splicing adjacent 32-bit limbs extracts one aligned word of the
shifted integer. Higher limbs of `x` need no bound. -/
theorem aligned_word (x : Nat) (s : W) (hs : s.toNat < 32) :
    splice s (BitVec.ofNat 32 (x / 2^32)) (BitVec.ofNat 32 x) =
      BitVec.ofNat 32 (x / 2^(32-s.toNat)) := by
  by_cases zero : s = 0#32
  · subst s
    rfl
  rw [splice, beq_eq_false_iff_ne.mpr zero, Bool.cond_false]
  have shift : (32#32-s).toNat = 32-s.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  -- The two pieces are the quotient and remainder of y at bit s.
  let y := x / 2^(32-s.toNat)
  have high : x / 2^32 = y / 2^s.toNat := by
    dsimp only [y]
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hs)]
  have low : x % 2^32 / 2^(32-s.toNat) = y % 2^s.toNat := by
    dsimp only [y]
    rw [← Nat.mod_mul_right_div_self, ← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hs)]
  have small := Nat.mod_lt y (Nat.two_pow_pos s.toNat)
  have fits : y % 2^s.toNat < 2^32 :=
    Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hs))
  apply BitVec.eq_of_toNat_eq
  rw [eager, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    shift, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_mul_mod, high, low, ← Nat.mod_eq_of_lt fits, ← Nat.or_mod_two_pow,
    Nat.mul_comm _ (2^s.toNat), ← Nat.two_pow_add_eq_or_of_lt small, Nat.div_add_mod]

end AsIfReal.ReductionBounds
