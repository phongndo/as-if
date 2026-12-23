import AsIfReal.Normcdf
import AsIfReal.ErfInvTools

/-! The inverse of `normcdf`. -/

namespace AsIfReal
open Real
open ErfInv Erf

open Classical in
/-- The quantile of the normal distribution: the number `y` with `normcdf y = p`, for `0 < p < 1`. -/
noncomputable def normcdfInv (p : ℝ) : ℝ := if h : ∃ y, normcdf y = p then h.choose else 0

/-- **The defining property of `normcdfInv`.** -/
theorem normcdf_normcdfInv {p : ℝ} (lo : 0 < p) (hi : p < 1) : normcdf (normcdfInv p) = p := by
  have s := Normcdf.two_pos'
  have e : ∃ y, normcdf y = p := by
    refine ⟨-(√2*erfcInv (2*p)), ?_⟩
    rw [Normcdf.normcdf_erfc, show -(-(√2*erfcInv (2*p))/√2) = erfcInv (2*p) by field_simp,
      erfc_erfcInv (by linarith) (by linarith)]
    ring
  unfold normcdfInv
  rw [dite_eq_left e]
  exact e.choose_spec

/-- **No other number has it.** -/
theorem normcdfInv_unique {p y : ℝ} (h : normcdf y = p) : y = normcdfInv p := by
  have s := Normcdf.two_pos'
  have e : ∃ y, normcdf y = p := ⟨y, h⟩
  have inj {a b : ℝ} (h : normcdf a = normcdf b) : a = b := by
    rw [Normcdf.normcdf_erfc, Normcdf.normcdf_erfc] at h
    have h := erfc_strictAnti.injective (mul_left_cancel₀ (by norm_num) h)
    have h := neg_injective h
    exact (div_left_inj₀ s.ne').mp h
  unfold normcdfInv
  rw [dite_eq_left e]
  exact inj (h.trans e.choose_spec.symm)

theorem normcdfInv_eq {p : ℝ} (lo : 0 < p) (hi : p < 1) : normcdfInv p = -(√2*erfcInv (2*p)) := by
  have s := Normcdf.two_pos'
  refine (normcdfInv_unique ?_).symm
  rw [Normcdf.normcdf_erfc, show -(-(√2*erfcInv (2*p))/√2) = erfcInv (2*p) by field_simp,
    erfc_erfcInv (by linarith) (by linarith)]
  ring

end AsIfReal
