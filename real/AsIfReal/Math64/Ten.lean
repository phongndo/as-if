import AsIfReal.Math64.LogTable
import AsIfReal.Math64.ExpTable

/-!
The logarithm of ten to 116 bits, for the constants of `exp10` and `log10`.
-/

namespace AsIfReal.Math64.Ten
open Real

set_option maxRecDepth 10000

/-- `log 10`, in units of `2^-120`. -/
def ln10 : ℕ := 3060660568284699479708353448060341289

/-- `log 10 = 3 * log 2 + log (5/4)`. -/
theorem ln10_near : |log 10 - (ln10:ℝ)/2^120| ≤ 1/2^115 := by
  have h := LogCore.atanhSum_near (a := 5) (b := 4) (n := 20) (by norm_num) (by norm_num)
  have s : |3*(LogCore.ln2:ℚ)/2^120 + LogCore.atanhSum 5 4 20 - (ln10:ℚ)/2^120| ≤ 1/2^118 := by
    decide +kernel
  have s := (Rat.cast_le (K := ℝ)).mpr s
  push_cast at s h
  have t : 2*(|((5:ℝ) - 4)/(5 + 4)|^(2*20+1)/(1 - (((5:ℝ) - 4)/(5 + 4))^2)) ≤ 1/2^120 := by
    rw [abs_of_nonneg (by norm_num)]; norm_num
  have h := h.trans t
  have two := LogCore.ln2_near
  have l : log 10 = 3 * log 2 + log (5/4) := by
    rw [show (10:ℝ) = 2^3 * (5/4) by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    push_cast; rfl
  rw [l]
  generalize ((LogCore.atanhSum 5 4 20 : ℚ) : ℝ) = S at *
  rw [abs_le] at *
  constructor <;> linarith [h.1, h.2, s.1, s.2, two.1, two.2]

theorem ln10_bounds : 2.30258 < log 10 ∧ log 10 < 2.302586 := by
  have h := abs_le.mp ln10_near
  unfold ln10 at h
  norm_num at h ⊢
  constructor <;> linarith [h.1, h.2]

end AsIfReal.Math64.Ten
