import AsIf.Math64.DefinedSin
import AsIf.Math64.DefinedTanSide
import AsIf.Math64.Defined.Tan

/-!
C defines every operation of `kernels/math64/tan_core.h` and `tan.h`. The public function takes all
words.
-/

namespace AsIf.Math64

namespace Defined

/-- For all words. -/
theorem tan_guess_defined (x y : W64) (j : W) : asif_m64_tan_guess_defined x y j = true := by
  unfold asif_m64_tan_guess_defined
  simp only [sine_core_defined, Bool.true_and]
  exact dd_near_defined _ (by decide) (by decide)

/-- The number of bits after the point of a midpoint is an `int32_t`. -/
theorem mid_places (c : W64) : (!(BitVec.ssubOverflow 0#32 (asif_m64_mid c).e)) = true := by
  obtain ⟨-, -, e1, e2⟩ := mid_facts c
  rw [sub_iff, show (0#32 : W).toInt = 0 from by decide]
  omega

/-- For all words, also for a wrong guess `c`. -/
theorem tan_near_defined (fuel : Nat) (u c : W64) : asif_m64_tan_near_defined fuel u c = true := by
  unfold asif_m64_tan_near_defined
  simp only [mid_defined, mid_places, tan_above_defined, Bool.and_true]

end Defined
open Defined

/-- **`as_if_tan_cr` executes no undefined operation**, for every word and number of steps. -/
theorem as_if_tan_cr_is_defined (fuel : Nat) (x : W64) : as_if_tan_cr_defined fuel x = true := by
  unfold as_if_tan_cr_defined
  dsimp only
  generalize x &&& 0x7fffffffffffffff#64 = u
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun top => ?_⟩
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun small => ?_⟩
  have top : ¬ 0x7ff0000000000000 ≤ u.toNat := of_decide_eq_false top
  have small : ¬ u.toNat < 0x3e40000000000000 := of_decide_eq_false small
  simp only [quarter_turns_defined 0#32 (by omega : 0x3e40000000000000 ≤ u.toNat) (by omega),
    tan_guess_defined, tan_near_defined, cond_iff, implies_true, and_true, Bool.true_and]

end AsIf.Math64
