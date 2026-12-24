import AsIf.Math64.Source.Atan2

/-!
The integer quotient in `asif_m64_atan2_tiny`, for the rounding of tiny angles and for the proof
that C defines it.
-/

namespace AsIf.Math64.Atan2Integers

/-- The integer of the C code: the largest one below `m*2^66/d`. -/
theorem quotient_nat {m d : W64} (m0 : 2^52 ≤ m.toNat) (m1 : m.toNat < 2^53) (d0 : 2^52 ≤ d.toNat)
    (d1 : d.toNat < 2^53) :
    ∃ v, (udiv ((BitVec.setWidth 128 m <<< 66) - 1#128) (BitVec.setWidth 128 d)).toNat = v ∧
      2^64 ≤ v ∧ v + 1 ≤ 2^67 ∧ v*d.toNat + 1 ≤ m.toNat*2^66 ∧ m.toNat*2^66 ≤ (v+1)*d.toNat := by
  have a : ((BitVec.setWidth 128 m <<< 66) - 1#128).toNat = m.toNat*2^66 - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (show m.toNat < 2^128 by omega), show (1#128).toNat = 1 from rfl]
    omega
  have b : (BitVec.setWidth 128 d).toNat = d.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  refine ⟨_, rfl, ?_⟩
  rw [udiv, BitVec.toNat_udiv, a, b]
  generalize m.toNat = m at *
  generalize d.toNat = d at *
  have lo := Nat.div_mul_le_self (m*2^66 - 1) d
  have hi := Nat.lt_div_mul_add (a := m*2^66 - 1) (b := d) (by omega)
  have l : 2^64 ≤ (m*2^66 - 1)/d := by
    rw [Nat.le_div_iff_mul_le (by omega)]; omega
  have h : (m*2^66 - 1)/d < 2^67 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
  refine ⟨l, h, by omega, ?_⟩
  rw [Nat.add_mul, Nat.one_mul]
  omega

end AsIf.Math64.Atan2Integers
