import AsIf.Math64.Defined.Acos
import AsIf.Math64.Defined.Asin
import AsIf.Math64.Defined.Atan
import AsIf.Math64.DefinedAtanCore
import AsIf.Math64.DefinedAtanNear
import AsIf.Math64.DefinedRound

/-!
**`as_if_atan_cr`, `as_if_asin_cr` and `as_if_acos_cr` execute no undefined operation**, for every
word and every number of steps.
-/

namespace AsIf.Math64.Defined
open AsIf.Math64

theorem _root_.AsIf.Math64.as_if_atan_cr_is_defined (fuel : Nat) (x : W64) :
    as_if_atan_cr_defined fuel x = true := by
  have e : (BitVec.setWidth 32 ((x &&& 0x7fffffffffffffff#64) >>> 52)).toNat < 2^12 := by
    have := (x &&& 0x7fffffffffffffff#64).isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  unfold as_if_atan_cr_defined
  dsimp only
  rw [atan_word_defined, dd_near_defined _ (by decide) (by decide)]
  generalize BitVec.setWidth 32 ((x &&& 0x7fffffffffffffff#64) >>> 52) = k at *
  have ki : k.toInt = k.toNat := BitVec.toInt_eq_toNat_of_lt (by omega)
  have range : -2^31 ≤ k.toInt - (1023#32 : W).toInt ∧ k.toInt - (1023#32 : W).toInt < 2^31 := by
    rw [ki, show (1023#32 : W).toInt = 1023 by decide]
    omega
  rw [sub_iff.mpr range, atan2_near_defined]
  · cases BitVec.ule 0x4370000000000000#64 (x &&& 0x7fffffffffffffff#64) <;>
      cases BitVec.ult (x &&& 0x7fffffffffffffff#64) 0x3e40000000000000#64 <;>
      simp
  · rw [toInt_sub range, ki, show (1023#32 : W).toInt = 1023 by decide]
    omega

/-- The exponent `-61 - z.e` for the exact step of `asin` and `acos`. -/
theorem arc_exponent (c : W64) :
    (!(BitVec.ssubOverflow (-61#32) (asif_m64_mid c).e)) = true := by
  obtain ⟨-, -, e1, e2⟩ := mid_facts c
  rw [sub_iff, show (-61#32 : W).toInt = -61 by decide]
  omega

theorem asin_near_defined (fuel : Nat) (u c : W64) :
    asif_m64_asin_near_defined fuel u c = true := by
  unfold asif_m64_asin_near_defined
  dsimp only
  rw [mid_defined, arc_exponent, trig_above_defined]
  rfl

theorem acos_near_defined (fuel : Nat) (u : W64) (left : W) (c : W64) :
    asif_m64_acos_near_defined fuel u left c = true := by
  unfold asif_m64_acos_near_defined
  dsimp only
  rw [mid_defined, arc_exponent, trig_above_defined]
  rfl

theorem _root_.AsIf.Math64.as_if_asin_cr_is_defined (fuel : Nat) (x : W64) :
    as_if_asin_cr_defined fuel x = true := by
  unfold as_if_asin_cr_defined
  dsimp only
  rw [atan_core_defined, dd_near_defined _ (by decide) (by decide), asin_near_defined]
  simp

theorem _root_.AsIf.Math64.as_if_acos_cr_is_defined (fuel : Nat) (x : W64) :
    as_if_acos_cr_defined fuel x = true := by
  unfold as_if_acos_cr_defined
  dsimp only
  rw [atan_core_defined, dd_near_defined _ (by decide) (by decide), acos_near_defined]
  simp

end AsIf.Math64.Defined
