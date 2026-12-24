import AsIfReal.Math64.Turn
import AsIf.Math64.DefinedTrigCore
import AsIf.Math64.Defined.TrigTurn

/-!
C defines every operation of `kernels/math64/trig_turn.h`. The numbers that it converts to integers
are integers in the range of the type.
-/

namespace AsIfReal.Math64.DefinedTurn
open AsIf AsIf.Math64 AsIf.Math64.Defined AsIf.Float64 Turn

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- The integer part of an integer. -/
theorem whole_int {a : W64} {n : ℤ} (h : real64 a = n) : whole a = n := by
  have v : Float64.val a = n * 2^1074 := by
    have : (Float64.val a : ℝ) = n * 2^1074 := by
      rw [← h, real64, div_mul_cancel₀ _ (by positivity)]
    exact_mod_cast this
  rw [whole, v]
  exact Int.mul_tdiv_cancel _ (by positivity)

theorem fitsI64_int {a : W64} (fa : finite a) {n : ℤ} (h : real64 a = n) (lo : -2^63 ≤ n)
    (hi : n < 2^63) : fitsI64 a = true :=
  fitsI64_iff.mpr ⟨fa, by rwa [whole_int h], by rwa [whole_int h]⟩

theorem fitsI32_int {a : W64} (fa : finite a) {n : ℤ} (h : real64 a = n) (lo : -2^31 ≤ n)
    (hi : n < 2^31) : fitsI32 a = true :=
  fitsI32_iff.mpr ⟨fa, by rwa [whole_int h], by rwa [whole_int h]⟩

theorem half_turns_defined {y : W64} (fy : finite y) (y0 : 0 ≤ real64 y) :
    asif_m64_half_turns_defined y = true := by
  unfold asif_m64_half_turns_defined
  rw [cond_iff]
  refine ⟨fun _ => rfl, fun c => ?_⟩
  obtain ⟨f53, e53⟩ := two53
  have h : real64 y < 2^53 := by
    by_contra n
    rw [(dle_iff f53 fy).mpr (by rw [e53]; exact not_lt.mp n)] at c
    cases c
  obtain ⟨n, fk, ek, near, -⟩ := drint_spec fy
  have near := abs_le.mp near
  refine fitsI64_int fk ek ?_ ?_
  · have : ((-1 : ℤ) : ℝ) ≤ n := by push_cast; linarith
    have : -1 ≤ n := by exact_mod_cast this
    omega
  · have : (n : ℝ) ≤ ((2^53 + 1 : ℤ) : ℝ) := by push_cast; linarith
    have : n ≤ 2^53 + 1 := by exact_mod_cast this
    omega

/-- For all words, also for a wrong guess `c`. -/
theorem sinpi_near_defined (fuel : ℕ) (cosine : W) (g c : W64) :
    asif_m64_sinpi_near_defined fuel cosine g c = true := by
  unfold asif_m64_sinpi_near_defined
  simp only [mid_defined, mid_bits, sinpi_above_defined, Bool.and_true]

/-- For all words. -/
theorem sinpi_tiny_defined (g : W64) : asif_m64_sinpi_tiny_defined g = true :=
  sine_hard_defined _ (by decide) (by decide)

/-- For `0 ≤ g ≤ 1/2`. -/
theorem sinpi_guess_defined (cosine : W) {g : W64} (fg : finite g) (lo : 0 ≤ real64 g)
    (hi : real64 g ≤ 1/2) : asif_m64_sinpi_guess_defined cosine g = true := by
  obtain ⟨f9, e9⟩ := real64_power (w := 0x4080000000000000#64) (b := 1032) (by decide)
    (by norm_num) (by norm_num)
  obtain ⟨fm, em⟩ := dmul_pow fg f9 e9 (in_range (by
    rw [abs_mul, abs_of_nonneg lo]; norm_num [abs_of_pos]; linarith)) (.inr (by norm_num))
  obtain ⟨n, fn, en, near, -⟩ := drint_spec fm
  rw [em, show ((1032:ℕ):ℤ) - 1023 = (9:ℕ) by norm_num, zpow_natCast] at near
  have near := abs_le.mp near
  have fits : fitsI32 (drint (dmul g 0x4080000000000000#64)) = true := by
    refine fitsI32_int fn en ?_ ?_
    · have : ((-1 : ℤ) : ℝ) ≤ n := by push_cast; linarith
      have : -1 ≤ n := by exact_mod_cast this
      omega
    · have : (n : ℝ) ≤ ((257 : ℤ) : ℝ) := by push_cast; linarith
      have : n ≤ 257 := by exact_mod_cast this
      omega
  unfold asif_m64_sinpi_guess_defined
  simp only [fits, sine_core_defined, sine_round_defined, Bool.and_true]

end AsIfReal.Math64.DefinedTurn
