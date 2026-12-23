import AsIfReal.Math64.SineCore
import AsIfReal.Math64.SineRound

/-!
The link between the parts of `sinpi`, `cospi`, `sin` and `cos`: after a reduction to
`π j/512 + x + y` that is within `2^-72` of the angle `A`, relative to it, the pair of
`asif_m64_sine_core` is close enough to `sin A` for the rounding step.
-/

namespace AsIfReal.Math64.SineClose
open AsIf AsIf.Math64 AsIf.Float64 Real SineCore SineRound

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- The core has what the rounding step needs, if the reduction of the angle is close enough. -/
theorem core_close {x y : W64} {j : W} {A : ℝ} (hj : j.toNat ≤ 256) (fx : finite x) (fy : finite y)
    (hx : |real64 x| ≤ 0.003068) (hy : |real64 y| ≤ |real64 x| /2^51)
    (h0 : j.toNat = 0 → 1/2^64 ≤ real64 x) (A0 : 0 ≤ A) (A1 : A ≤ π/2)
    (hA : |π * j.toNat/512 + real64 x + real64 y - A| ≤ A/2^72) :
    Close (asif_m64_sine_core x y j) (sin A) := by
  obtain ⟨f, -, near, low⟩ := core_spec hj fx fy hx hy h0
  have d := (abs_sin_sub_sin_le _ _).trans hA
  have big := mul_le_sin A0 A1
  have p := pi_lt_d2
  have p0 := pi_pos
  have A2 : A ≤ sin A * 1.58 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ p0] at big
    have : 0 ≤ sin A := sin_nonneg_of_nonneg_of_le_pi A0 (by linarith)
    nlinarith
  generalize sin (π * j.toNat/512 + real64 x + real64 y) = R at *
  generalize sin A = V at *
  have d' := abs_le.mp d
  refine ⟨f, low.trans ?_, (chain near d).trans ?_⟩
  · norm_num at d' ⊢; linarith [d'.2]
  · norm_num at d' ⊢; linarith [d'.2]

end AsIfReal.Math64.SineClose
