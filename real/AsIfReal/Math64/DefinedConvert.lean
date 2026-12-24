import AsIf.Math64.DefinedC
import AsIfReal.Math64.Convert

/-!
When C defines the conversion of a `double` to an integer, from a bound on the number. The programs
convert results of `rint`, most of them for a product of the argument and a constant.
-/

namespace AsIfReal.Math64.Defined
open AsIf AsIf.Math64 AsIf.Float64

set_option exponentiation.threshold 2200

variable {a b c x : W64}

theorem whole_eq (a : W64) : whole a = truncate (real64 a) := tdiv_eq a

/-- The result of `rint` is the integer nearest to a number, so one more than a bound is enough. -/
theorem whole_rint (fa : finite a) {M : ℕ} (h : |real64 a| ≤ M) :
    finite (drint a) ∧ |whole (drint a)| ≤ M + 1 := by
  obtain ⟨n, fk, hk, near, -⟩ := drint_spec fa
  refine ⟨fk, ?_⟩
  rw [whole_eq, hk, truncate_int]
  have t := abs_sub_abs_le_abs_sub (n:ℝ) (real64 a)
  rw [abs_sub_comm] at t
  have : |(n:ℝ)| ≤ ((M + 1 : ℤ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

/-- `(int32_t)rint(a)` for a number of magnitude at most `2^30`. -/
theorem fits_rint_32 (fa : finite a) (h : |real64 a| ≤ 2^30) : fitsI32 (drint a) = true := by
  obtain ⟨f, w⟩ := whole_rint fa (M := 2^30) (by exact_mod_cast h)
  have w := abs_le.mp w
  exact fitsI32_iff.mpr ⟨f, by push_cast at w; omega, by push_cast at w; omega⟩

/-- `(int64_t)rint(a)` for a number of magnitude at most `2^62`. -/
theorem fits_rint_64 (fa : finite a) (h : |real64 a| ≤ 2^62) : fitsI64 (drint a) = true := by
  obtain ⟨f, w⟩ := whole_rint fa (M := 2^62) (by exact_mod_cast h)
  have w := abs_le.mp w
  exact fitsI64_iff.mpr ⟨f, by push_cast at w; omega, by push_cast at w; omega⟩

/-- A product with a small exact value has a small rounded value. -/
theorem product_size (fa : finite a) (fb : finite b) {M : ℝ} (h : |real64 a * real64 b| ≤ M)
    (m : M ≤ 2^1000) : finite (dmul a b) ∧ |real64 (dmul a b)| ≤ 2 * M + 1 := by
  have big : (2:ℝ)^1000 ≤ 2^1023 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨f, e⟩ := dmul_spec fa fb (h.trans (m.trans big))
  refine ⟨f, ?_⟩
  have t := abs_sub_abs_le_abs_sub (real64 (dmul a b)) (real64 a * real64 b)
  have T := tiny_le (k := 0) (by norm_num)
  have p := abs_nonneg (real64 a * real64 b)
  have q : |real64 a * real64 b|/2^53 ≤ |real64 a * real64 b| :=
    div_le_self p (one_le_pow₀ (by norm_num))
  norm_num at T
  linarith

/-- `(int32_t)rint(a*b)` for factors of magnitude at most `2^14`. -/
theorem fits_rint_mul (fa : finite a) (fb : finite b) (ha : |real64 a| ≤ 2^14)
    (hb : |real64 b| ≤ 2^14) : fitsI32 (drint (dmul a b)) = true := by
  have p : |real64 a * real64 b| ≤ 2^28 := by
    rw [abs_mul]
    calc _ ≤ (2:ℝ)^14 * 2^14 := by gcongr
      _ = _ := by norm_num
  obtain ⟨f, s⟩ := product_size fa fb p (pow_le_pow_right₀ (by norm_num) (by norm_num))
  exact fits_rint_32 f (s.trans (by norm_num))

/-- What lies between two finite numbers is finite: a comparison with a NaN is false. -/
theorem finite_between (fa : finite a) (fb : finite b) (lo : dlt a x = true)
    (hi : dlt x b = true ∨ dle x b = true) : finite x := by
  rcases word_cases x with h | rfl | rfl | h
  · exact h
  · obtain ⟨-, -, -, l, e, -⟩ := compare_inf fb
    rcases hi with h | h
    · exact absurd (h.symm.trans l) (by decide)
    · exact absurd (h.symm.trans e) (by decide)
  · obtain ⟨-, -, -, -, -, -, -, -, l, -⟩ := compare_inf fa
    exact absurd (lo.symm.trans l) (by decide)
  · exact absurd (lo.symm.trans (compare_nan (.inr h)).1) (by decide)

end AsIfReal.Math64.Defined
