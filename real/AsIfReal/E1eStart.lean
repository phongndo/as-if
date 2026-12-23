import AsIfReal.E1Start
import AsIf.MathCore.E1eStart

/-! The starting values of the walks for `G(x) = e^x*E_1(x)`: at `2^37`, and where `G` is 1/2. -/

namespace AsIfReal.E1e
open AsIf AsIf.E1e AsIfReal.E1

set_option maxRecDepth 10000

/-- The value at `2^37`. -/
theorem start_top : |(yTop:ℝ) - 2^160*G (2^37)| ≤ 2 := by
  obtain ⟨-, a, b⟩ := gOk_sound yTop_ok
  rw [show ((2^37 : ℕ) : ℝ)/2^0 = 2^37 by push_cast; norm_num] at a b
  generalize G (2^37) = g at *
  generalize (yTop:ℝ) = y at *
  rw [← add_div, le_div_iff₀ (by positivity)] at b
  rw [div_le_iff₀ (by positivity)] at a
  rw [abs_le]; constructor <;> linarith

/-- The state of the inverse walk at 1/2. -/
theorem start_half (e : ℕ) : Start false G 240 9 256 (xHalf*2^180) e 0 (2^181) := by
  refine ⟨?_, fun h => absurd h (by decide)⟩
  obtain ⟨-, a, b⟩ := gOk_sound gHalf_ok
  have p : ((xHalf*2^180 : ℕ) : ℝ)/2^240 = (xHalf:ℝ)/2^60 := by
    rw [Nat.cast_mul, div_eq_div_iff (by positivity) (by positivity)]; push_cast; ring
  rw [p]
  generalize G ((xHalf:ℝ)/2^60) = g at *
  have c : |(gHalf:ℝ)/2^90 - 1/2| ≤ 1/2^60 := by unfold gHalf; push_cast; rw [abs_le]; constructor <;> norm_num
  have c := abs_le.mp c
  rw [add_div] at b
  rw [abs_le]
  norm_num at a b c ⊢
  constructor <;> linarith

end AsIfReal.E1e
