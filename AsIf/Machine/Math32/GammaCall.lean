import AsIf.Machine.Math32.Cases
import AsIf.Machine.Math32.PairRange

/-!
Rules for `as_if_trigammaf_cr`, `as_if_digammaf_cr` and `as_if_tgammaf_cr`. The compilers compute
the scale of the result from the word of `x`, and the C source from the exponent.
-/

namespace AsIf.Machine.Math32.GammaCall

open AsIf.MathCore

theorem no_high (b : Bool) : bit64 b &&& 0xffffffffffffff00#64 = 0#64 := by
  cases b <;> rfl

theorem field (x : W) : (x >>> 23 &&& 255#32).toNat = x.toNat / 2^23 % 2^8 := by
  rw [BitVec.toNat_and, show (255#32 : W).toNat = 2^8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem twice_sum (e : W) : 254#32 - (e + e) = (e - 127#32) * 0xfffffffe#32 := by
  rw [show (0xfffffffe#32 : W) = -2#32 from rfl, BitVec.mul_neg, BitVec.mul_two]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_neg, BitVec.toNat_ofNat]
  omega

theorem twice_shift (x : W) : 254#32 - (x >>> 23 <<< 1 &&& 510#32) =
    ((x >>> 23 &&& 255#32) - 127#32) * 0xfffffffe#32 := by
  have m : (510#32 : W) = 255#32 <<< 1 := rfl
  rw [← twice_sum, m, ← BitVec.shiftLeft_and_distrib, BitVec.shiftLeft_eq_mul_twoPow]
  exact congrArg _ (BitVec.mul_two ..)

theorem scale_shift (x : W) : x >>> 23 <<< 24 - 0x3f800000#32 =
    ((x >>> 23 &&& 255#32) - 127#32) * 0x1000000#32 + 0x3f800000#32 := by
  have e : x >>> 23 <<< 24 = (x >>> 23 &&& 255#32) * 0x1000000#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul, field, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show (0x1000000#32 : W).toNat = 2^24 from rfl]
    omega
  rw [e, BitVec.sub_eq_add_neg _ (127#32), BitVec.add_mul, BitVec.neg_mul]
  generalize (x >>> 23 &&& 255#32) * 0x1000000#32 = a
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem low_bit (e : W) : (e &&& 1#32).toNat = e.toNat % 2 := by
  rw [BitVec.toNat_and, show (1#32 : W).toNat = 2^1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem odd_shift {e : W} (h : Span.Is (e &&& 1#32) [(1, 1)]) : e <<< 31 = 0x80000000#32 := by
  have h := Range32.is_one.mp h
  rw [low_bit] at h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

theorem even_shift {e : W} (h : Span.Is (e &&& 1#32) [(0, 0)]) : e <<< 31 = 0#32 := by
  have h := Range32.is_one.mp h
  rw [low_bit] at h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

/-- The exponent field, in place. -/
theorem in_place (x : W) : x >>> 23 <<< 23 &&& 0x7f800000#32 = x &&& 0x7f800000#32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases l : i < 23
  · have m : ∀ i < 23, (0x7f800000#32).getLsbD i = false := by decide
    rw [m i l, Bool.and_false, Bool.and_false]
  · rw [decide_eq_true hi, decide_eq_false l, show 23 + (i - 23) = i by omega]
    rfl

/-- The sign of the low float of a mask. -/
theorem mask_bit (u : W64) : lo (u >>> 31) &&& 1#32 = lo u >>> 31 := by
  apply BitVec.eq_of_toNat_eq
  rw [low_bit]
  unfold lo
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
  omega

end AsIf.Machine.Math32.GammaCall
