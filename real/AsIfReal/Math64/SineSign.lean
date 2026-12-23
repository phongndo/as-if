import AsIfReal.Math64.Round
import AsIfReal.Math64.Rounded
import AsIf.Math64.Widen

/-!
The words around `sinpi`, `cospi`, `sin` and `cos`: the sign bit of an argument and of a result, the
test for infinities and NaNs, and results next to 1.
-/

namespace AsIfReal.Math64.SineSign
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- The sign bit of a word. -/
def isNeg (w : W64) : Bool := decide (2^63 ≤ w.toNat)

theorem neg_bit (w : W64) : isNeg w = w.toNat.testBit 63 := by
  have := w.isLt
  rw [isNeg, Nat.testBit_eq_decide_div_mod_eq]
  exact decide_eq_decide.mpr (by omega)

theorem sign_word (w : W64) :
    w &&& 0x8000000000000000#64 = cond (isNeg w) 0x8000000000000000#64 0#64 := by
  rw [show 0x8000000000000000#64 = BitVec.twoPow 64 63 by decide, BitVec.and_twoPow,
    show w.getLsbD 63 = isNeg w from (neg_bit w).symm]
  cases isNeg w <;> rfl

theorem neg_xor (a b : W64) : isNeg (a ^^^ b) = (isNeg a ^^ isNeg b) := by
  rw [neg_bit, neg_bit, neg_bit, BitVec.toNat_xor, Nat.testBit_xor]

theorem real_sign (w : W64) : real64 w = cond (isNeg w) (-|real64 w|) |real64 w| := by
  obtain ⟨-, p, n⟩ := real64_code w
  unfold isNeg
  by_cases h : 2^63 ≤ w.toNat
  · rw [decide_eq_true h, Bool.cond_true, abs_of_nonpos (n h), neg_neg]
  · rw [decide_eq_false h, Bool.cond_false, abs_of_nonneg (p (not_le.mp h))]

/-- A rounded magnitude with a sign bit. -/
theorem signed {V : ℝ} {y : W64} (pos : 0 < V) (h : Nearest64 V y) (s : Bool) :
    Rounds64 (cond s (-V) V) (cond s 0x8000000000000000#64 0#64 ||| y) := by
  have l : y.toNat < 2^63 := lt_of_le_of_lt h.1 Format.binary64.room
  cases s
  · rw [Bool.cond_false, Bool.cond_false, BitVec.zero_or]; exact .inl ⟨pos, h⟩
  · have e : (0x8000000000000000#64 ||| y).toNat = 2^63 + y.toNat := by
      rw [BitVec.toNat_or, show (0x8000000000000000#64).toNat = 2^63*1 from rfl,
        ← Nat.two_pow_add_eq_or_of_lt l, Nat.mul_one]
    rw [Bool.cond_true, Bool.cond_true]
    refine .inr ⟨by linarith, ?_, ?_⟩
    · rw [e]; exact Nat.le_add_right _ _
    · rw [e, neg_neg, show Format.binary64.sign = 2^63 from rfl, Nat.add_sub_cancel_left]; exact h

theorem dabs_toNat (a : W64) : (dabs a).toNat = a.toNat % 2^63 := Widen.dabs_toNat a

theorem dabs_small (a : W64) : (dabs a).toNat < 2^63 := by
  rw [dabs_toNat]; exact Nat.mod_lt _ (by decide)

theorem finite_test {x : W64} (fx : finite x) :
    BitVec.ule 0x7ff0000000000000#64 (dabs x) = false := by
  have f : x.toNat % 2^63 < 0x7ff0000000000000 := fx
  rw [Bool.eq_false_iff, Ne, BitVec.ule_iff_toNat_le, dabs_toNat]
  exact not_le.mpr f

theorem special_test {x : W64} (h : ¬ finite x) :
    BitVec.ule 0x7ff0000000000000#64 (dabs x) = true := by
  have f : ¬ x.toNat % 2^63 < 0x7ff0000000000000 := h
  rw [BitVec.ule_iff_toNat_le, dabs_toNat]
  exact not_lt.mp f

/-- Numbers next to 1. -/
theorem one_near {V : ℝ} (lo : 1 - 1/2^55 ≤ V) (hi : V ≤ 1) :
    Nearest64 V 0x3ff0000000000000#64 := by
  have cut : cut .binary64 0x3fefffffffffffff = 1 - 1/2^54 := by
    have e : value Format.binary64.n 0x3fefffffffffffff +
        value Format.binary64.n (0x3fefffffffffffff+1) = (2^54-1) * 2^1021 := by decide +kernel
    unfold AsIfReal.Math64.cut
    rw [e, show Format.binary64.q + 1 = 54 + 1021 from rfl, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, pow_add, mul_div_mul_right _ _ (by positivity)]
    norm_num
  have less : 1 - 1/2^54 < V := by norm_num at lo ⊢; linarith
  obtain ⟨-, o⟩ := real64_power (w := 0x3ff0000000000000#64) (b := 1023) (by decide)
    (by norm_num) (by norm_num)
  rw [real64_pos (by decide),
    show (0x3ff0000000000000#64).toNat = 0x3fefffffffffffff + 1 from rfl] at o
  refine (nearest_of_side (f := .binary64) (by decide +kernel) ?_ ?_).1 (by rw [cut]; exact less)
  · exact ((point_lt_cut _).trans (by rw [cut]; exact less)).le
  · rw [o]; simpa using hi

end AsIfReal.Math64.SineSign
