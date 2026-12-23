import AsIfReal.Softplus
import AsIf.MathCore.Logsigmoid

/-! Correct rounding of `as_if_logsigmoidf_cr`: `log(1/(1 + e^-x))`, which is `-softplus(-x)`. -/

namespace AsIfReal
open AsIf AsIf.Logsigmoid AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real

/-- **`as_if_logsigmoidf_cr` is correctly rounded.** The value is negative for every finite input. For a large `x` it
rounds to `-0`. -/
theorem logsigmoidf_correct {x : BitVec 32} (fx : finite x) :
    Rounds (log (1/(1 + exp (-real x)))) (as_if_logsigmoidf_cr x) := by
  have f := AsIf.Exp.fields fx
  have E := exp_pos (-real x)
  have N := softplusf_correct (x := fneg x) (finite_neg fx)
  rw [Softsign.real_neg] at N
  obtain ⟨s, m⟩ := AsIf.Logsigmoid.flip _ N.1
  rw [of_number (by omega), one_div, log_inv]
  exact .inr ⟨neg_lt_zero.mpr (log_pos (by linarith)), s, by rwa [m, neg_neg]⟩

/-- The remaining inputs: `+inf` gives `-0`, `-inf` gives `-inf`, and a NaN gives a NaN. -/
theorem logsigmoidf_special : as_if_logsigmoidf_cr 0x7f800000#32 = 0x80000000#32 ∧
    as_if_logsigmoidf_cr 0xff800000#32 = 0xff800000#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_logsigmoidf_cr x).toNat % 2^31 := by
  refine ⟨by decide +kernel, by decide +kernel, fun x h => ?_⟩
  rw [of_nan h]
  exact Hypot1.nan_add h

end AsIfReal
