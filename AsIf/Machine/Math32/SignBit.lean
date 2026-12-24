import AsIf.MathCore.Source
import AsIf.Machine.Math32.Cases

/-!
The sign bit and the other bits of a word. The compilers join them with one instruction that takes
bits from two words, which the model writes as a sum.
-/

namespace AsIf.Machine.Math32.SignBit

open AsIf.MathCore

/-- An odd positive word: the compilers test both conditions at once. -/
theorem odd_plus (x : W) : (x &&& 0x80000001#32 == 1#32) =
    (!(x &&& 1#32 == 0#32) && (x &&& 0x80000000#32 == 0#32)) := by
  have a := BitVec.and_twoPow x 0
  have b := BitVec.and_twoPow x 31
  rw [show BitVec.twoPow 32 0 = 1#32 from rfl] at a
  rw [show BitVec.twoPow 32 31 = 0x80000000#32 from rfl] at b
  rw [show (0x80000001#32 : W) = 0x80000000#32 ||| 1#32 from rfl, BitVec.and_or_distrib_left, a, b]
  cases x.getLsbD 0 <;> cases x.getLsbD 31 <;> decide

/-- Bit 0 of a word whose bit 0 is set. -/
theorem flag_or_one (p : Bool) : bit64 p ||| 1#64 = 1#64 := by cases p <;> rfl

theorem one_or_flag (p : Bool) : 1#64 ||| bit64 p = 1#64 := by cases p <;> rfl

/-- The sign of `x` and a word without a sign. -/
theorem join {a : W} (x : W) (h : Span.Is a [(0, 0x7fffffff)]) :
    (a &&& 0x7fffffff#32) + (x &&& 0x80000000#32) = x &&& 0x80000000#32 ||| a := by
  have lt : a.toNat < 2^31 := by
    unfold Span.Is Span.mem Span.mem at h
    rw [Bool.or_false, Span.within_iff] at h
    omega
  have m : a &&& 0x7fffffff#32 = a := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    exact (Nat.and_two_pow_sub_one_eq_mod _ 31).trans (Nat.mod_eq_of_lt lt)
  have z : a &&& (x &&& 0x80000000#32) = 0#32 := by
    rw [← m, BitVec.and_assoc, BitVec.and_comm x, ← BitVec.and_assoc (0x7fffffff#32),
      show 0x7fffffff#32 &&& 0x80000000#32 = 0#32 from rfl, BitVec.zero_and, BitVec.and_zero]
  rw [m, BitVec.add_eq_or_of_and_eq_zero _ _ z, BitVec.or_comm]

theorem join' {a : W} (x : W) (h : Span.Is a [(0, 0x7fffffff)]) :
    (x &&& 0x80000000#32) + (a &&& 0x7fffffff#32) = x &&& 0x80000000#32 ||| a := by
  rw [BitVec.add_comm]; exact join x h

end AsIf.Machine.Math32.SignBit
