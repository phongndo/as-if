import AsIf.MathCore.Compare
import AsIf.MathCore.ExpCoreWords

/-! The tests on a word that the C functions of this group begin with. -/

namespace AsIf.Lam
open MathCore EFT EFT.Lane Grid

theorem tests (x : W) :
    BitVec.ult 0x7f800000#32 (x &&& 0x7fffffff#32) = decide (0x7f800000 < x.toNat % 2^31) ∧
    ((x &&& 0x7fffffff#32) == 0#32) = decide (x.toNat % 2^31 = 0) ∧
    ((x &&& 0x7fffffff#32) == 0x7f800000#32) = decide (x.toNat % 2^31 = 0x7f800000) ∧
    BitVec.ule 0x3ebc5ab2#32 (x &&& 0x7fffffff#32) = decide (0x3ebc5ab2 ≤ x.toNat % 2^31) ∧
    BitVec.ult (x &&& 0x7fffffff#32) 0x32800000#32 = decide (x.toNat % 2^31 < 0x32800000) := by
  have eq (a : W) : ((x &&& 0x7fffffff#32) == a) = decide (x.toNat % 2^31 = a.toNat) := by
    rw [← mag_eq, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    exact ⟨congrArg BitVec.toNat, BitVec.eq_of_toNat_eq⟩
  refine ⟨?_, eq _, eq _, ?_, ?_⟩
  · rw [BitVec.ult, mag_eq]; rfl
  · rw [BitVec.ule, mag_eq]; rfl
  · rw [BitVec.ult, mag_eq]; rfl

theorem sign_test (x : W) : ((x &&& 0x80000000#32) != 0) = decide (2^31 ≤ x.toNat) := by
  have s := sign_eq x
  have lt := x.isLt
  rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_iff]
  constructor
  · intro ne
    apply Nat.not_lt.mp; intro h
    apply ne
    apply BitVec.eq_of_toNat_eq
    rw [s, Nat.div_eq_of_lt h]; rfl
  · intro h z
    rw [z] at s
    have : x.toNat / 2^31 = 1 := by omega
    rw [this] at s
    exact absurd s (by decide)

end AsIf.Lam
