import AsIfReal.Math64.DefinedTrigTurn
import AsIfReal.Math64.SineSign
import AsIf.Math64.DefinedTan
import AsIf.Math64.Defined.Tanpi

/-! C defines every operation of `kernels/math64/tanpi.h`, for all words. -/

namespace AsIfReal.Math64
open AsIf AsIf.Math64 AsIf.Math64.Defined AsIf.Float64 Turn DefinedTurn

/-- For all words, also for a wrong guess `c`. -/
theorem DefinedTurn.tanpi_near_defined (fuel : ℕ) (g c : W64) :
    asif_m64_tanpi_near_defined fuel g c = true := by
  unfold asif_m64_tanpi_near_defined
  simp only [mid_defined, mid_places, tanpi_above_defined, Bool.and_true]

/-- For `0 ≤ g ≤ 1/2`: the row of the table is that of the sine. -/
theorem DefinedTurn.tanpi_guess_defined {g : W64} (fg : finite g) (lo : 0 ≤ real64 g)
    (hi : real64 g ≤ 1/2) : asif_m64_tanpi_guess_defined g = true := by
  have fits := sinpi_guess_defined 0#32 fg lo hi
  unfold asif_m64_sinpi_guess_defined at fits
  simp only [Bool.and_eq_true] at fits
  unfold asif_m64_tanpi_guess_defined
  simp only [fits.1, tan_guess_defined, Bool.and_true]

/-- **`as_if_tanpi_cr` executes no undefined operation**, for every word and number of steps. -/
theorem as_if_tanpi_cr_is_defined (fuel : ℕ) (x : W64) :
    as_if_tanpi_cr_defined fuel x = true := by
  unfold as_if_tanpi_cr_defined
  dsimp only
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun top => ?_⟩
  change BitVec.ule 0x7ff0000000000000#64 (dabs x) = false at top
  have fx : finite (dabs x) := by
    have h : ¬ 0x7ff0000000000000 ≤ (dabs x).toNat := of_decide_eq_false top
    change (dabs x).toNat % 2^63 < 0x7ff0000000000000
    omega
  have pos : 0 ≤ real64 (dabs x) := by rw [real64_dabs]; exact abs_nonneg _
  obtain ⟨-, ft, -, f1, -, -⟩ := half_turns fx pos
  have h : asif_m64_half_turns_defined (x &&& 0x7fffffffffffffff#64) = true :=
    half_turns_defined fx pos
  have g : asif_m64_tanpi_guess_defined
      (dabs (asif_m64_half_turns (x &&& 0x7fffffffffffffff#64)).f) = true :=
    tanpi_guess_defined (finite_dabs.mpr ft) (by rw [real64_dabs]; exact abs_nonneg _)
      (by rw [real64_dabs]; exact f1)
  simp only [h, g, sinpi_tiny_defined, tanpi_near_defined, Bool.cond_self, Bool.true_and]

end AsIfReal.Math64
