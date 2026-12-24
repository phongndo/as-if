import AsIf.Machine.Math32.Cases
import AsIf.Machine.Math32.Exps
import AsIf.MathCore.Source

/-!
Half of a subnormal number, as the code of `as_if_siluf_cr` and `as_if_gelu_tanhf_cr` computes it on
words. A tie of a positive number goes up, a tie of a negative one toward zero.
-/

namespace AsIf.Machine.Halves

open AsIf.MathCore

theorem last_bit (x : W) : x &&& 1#32 = 0#32 ∨ x &&& 1#32 = 1#32 := by
  have n : (x &&& 1#32).toNat = x.toNat % 2 := by
    rw [BitVec.toNat_and]; exact Nat.and_one_is_mod _
  rcases Nat.mod_two_eq_zero_or_one x.toNat with h | h
  · exact .inl (BitVec.eq_of_toNat_eq (n.trans h))
  · exact .inr (BitVec.eq_of_toNat_eq (n.trans h))

/-- The code tests the last bit and the sign at once. -/
theorem odd_positive (x : W) : (x &&& 0x80000001#32 == 1#32) =
    (!(x &&& 1#32 == 0#32) && (x &&& 0x80000000#32 == 0#32)) := by
  have a : (x &&& 0x80000001#32) &&& 1#32 = x &&& 1#32 := by
    rw [BitVec.and_assoc, show 0x80000001#32 &&& 1#32 = 1#32 by decide]
  have b : (x &&& 0x80000001#32) &&& 0x80000000#32 = x &&& 0x80000000#32 := by
    rw [BitVec.and_assoc, show 0x80000001#32 &&& 0x80000000#32 = 0x80000000#32 by decide]
  have c : x &&& 0x80000001#32 = (x &&& 1#32) ||| (x &&& 0x80000000#32) := by
    rw [← BitVec.and_or_distrib_left, show 1#32 ||| 0x80000000#32 = 0x80000001#32 by decide]
  rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, beq_iff_eq,
    beq_eq_false_iff_ne]
  constructor
  · intro t
    rw [t] at a b
    rw [← a, ← b]
    exact ⟨by decide, by decide⟩
  · intro ⟨o, s⟩
    rw [c, s, (last_bit x).resolve_left o]
    decide

/-- The sum of the half and 1 does not reach the sign, except for two words that are no numbers. -/
theorem half_up (x : W) : x >>> 1 + 1#32 ||| x &&& 0x80000000#32 =
    (x >>> 1 + 1#32 &&& 0x7fffffff#32) + (x &&& 0x80000000#32) := by
  have lt := x.isLt
  by_cases m : 4294967294 ≤ x.toNat
  · have e : x = 0xffffffff#32 ∨ x = 0xfffffffe#32 := by
      rcases (show x.toNat = 4294967295 ∨ x.toNat = 4294967294 by omega) with t | t
      · exact .inl (BitVec.eq_of_toNat_eq t)
      · exact .inr (BitVec.eq_of_toNat_eq t)
    rcases e with e | e <;> rw [e] <;> decide
  · have h : x >>> 1 + 1#32 &&& 0x7fffffff#32 = x >>> 1 + 1#32 := by
      apply BitVec.eq_of_toNat_eq
      rw [Math32.Exps.magnitude', Nat.mod_eq_of_lt]
      rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
        show (1#32).toNat = 1 from rfl]
      omega
    have z : (x >>> 1 + 1#32 &&& 0x7fffffff#32) &&& (x &&& 0x80000000#32) = 0#32 := by
      rw [BitVec.and_comm x, ← BitVec.and_assoc, BitVec.and_assoc _ 0x7fffffff#32,
        show 0x7fffffff#32 &&& 0x80000000#32 = 0#32 by decide, BitVec.and_zero, BitVec.zero_and]
    rw [← or_eq_add z, h]

theorem half_up' (x : W) : x &&& 0x80000000#32 ||| x >>> 1 + 1#32 =
    (x >>> 1 + 1#32 &&& 0x7fffffff#32) + (x &&& 0x80000000#32) := by
  rw [BitVec.or_comm, half_up]

/-- A number less its half is the half and the last bit. -/
theorem half_less (x : W) : x - x >>> 1 = (x &&& 1#32) + x >>> 1 := by
  apply BitVec.eq_of_toNat_eq
  have lt := x.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, show (1#32).toNat = 1 from rfl, Nat.and_one_is_mod]
  omega

end AsIf.Machine.Halves
