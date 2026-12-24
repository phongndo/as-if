import AsIf.Math64.Defined.AtanNear
import AsIf.Math64.DefinedRound
import AsIf.Math64.DefinedTrigSide

/-!
**`asif_m64_atan2_near` executes no undefined operation**: `atan2_near_defined`.
-/

namespace AsIf.Math64.Defined
open AsIf.Math64

/-- For every exponent that has a negative, and any words. -/
theorem atan2_near_defined (fuel : Nat) (m d : W64) {k : W} (hk : k.toInt ≠ -2^31) (left : W)
    (c : W64) : asif_m64_atan2_near_defined fuel m d k left c = true := by
  obtain ⟨mid, -, e1, e2⟩ := mid_facts c
  have neg : BitVec.negOverflow k = false := by
    unfold BitVec.negOverflow
    exact beq_false_of_ne hk
  have sub : (!(BitVec.ssubOverflow (-10#32) (asif_m64_mid c).e)) = true := by
    rw [sub_iff, show (-10#32 : W).toInt = -10 by decide]
    omega
  unfold asif_m64_atan2_near_defined
  dsimp only
  rw [mid, neg, sub, atan2_above_defined]
  cases BitVec.slt k 0#32 <;> rfl

end AsIf.Math64.Defined
