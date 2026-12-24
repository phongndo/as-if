import AsIfReal.Math64.Irrational
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
The hyperbolic functions, `exp x - 1` and their inverses take no dyadic value at a dyadic number,
except at the few points that the hypotheses name. This continues `Irrational.lean`.
-/

namespace AsIfReal.Math64
open Real

/-! If one of the functions is algebraic at `v`, then so is `exp v`. -/

theorem algebraic_cosh_of_sinh {v : ℝ} (h : IsAlgebraic ℤ (sinh v)) : IsAlgebraic ℤ (cosh v) := by
  refine .of_pow (n := 2) (by norm_num) ?_
  rw [cosh_sq]
  exact (h.pow 2).add isAlgebraic_one

theorem algebraic_sinh_of_cosh {v : ℝ} (h : IsAlgebraic ℤ (cosh v)) : IsAlgebraic ℤ (sinh v) := by
  refine .of_pow (n := 2) (by norm_num) ?_
  rw [sinh_sq]
  exact (h.pow 2).sub isAlgebraic_one

theorem algebraic_cosh_of_tanh {v : ℝ} (h : IsAlgebraic ℤ (tanh v)) : IsAlgebraic ℤ (cosh v) := by
  refine .of_pow (n := 2) (by norm_num) ?_
  have c := cosh_pos v
  have e : cosh v ^ 2 = (1 - tanh v ^ 2)⁻¹ := by
    have := cosh_sq v
    rw [eq_comm, inv_eq_iff_eq_inv, tanh_eq_sinh_div_cosh]
    field_simp
    linarith
  rw [e]
  exact (isAlgebraic_one.sub (h.pow 2)).inv

theorem transcendental_sinh {v : ℝ} (v0 : v ≠ 0) (hv : IsAlgebraic ℤ v) :
    Transcendental ℤ (sinh v) := by
  intro h
  refine transcendental_exp v0 hv ?_
  rw [← cosh_add_sinh]
  exact (algebraic_cosh_of_sinh h).add h

theorem transcendental_cosh {v : ℝ} (v0 : v ≠ 0) (hv : IsAlgebraic ℤ v) :
    Transcendental ℤ (cosh v) :=
  fun h => transcendental_sinh v0 hv (algebraic_sinh_of_cosh h)

theorem transcendental_tanh {v : ℝ} (v0 : v ≠ 0) (hv : IsAlgebraic ℤ v) :
    Transcendental ℤ (tanh v) :=
  fun h => transcendental_cosh v0 hv (algebraic_cosh_of_tanh h)

theorem irrational_expm1 {q : ℚ} (h : q ≠ 0) : Irrational (exp q - 1) := by
  have := (irrational_exp h).sub_ratCast 1
  rwa [Rat.cast_one] at this

theorem irrational_sinh {q : ℚ} (h : q ≠ 0) : Irrational (sinh q) :=
  irrational_of_transcendental (transcendental_sinh (by exact_mod_cast h) (algebraic_rat q))

theorem irrational_cosh {q : ℚ} (h : q ≠ 0) : Irrational (cosh q) :=
  irrational_of_transcendental (transcendental_cosh (by exact_mod_cast h) (algebraic_rat q))

theorem irrational_tanh {q : ℚ} (h : q ≠ 0) : Irrational (tanh q) :=
  irrational_of_transcendental (transcendental_tanh (by exact_mod_cast h) (algebraic_rat q))

/-! The inverse functions -/

theorem irrational_log1p {q : ℚ} (h : -1 < q) (h0 : q ≠ 0) : Irrational (log (1 + q)) := by
  have := irrational_log (q := 1 + q) (by linarith) (fun c => h0 (by linarith))
  push_cast at this
  exact this

theorem irrational_arsinh {q : ℚ} (h : q ≠ 0) : Irrational (arsinh q) := by
  rintro ⟨r, hr⟩
  have r0 : r ≠ 0 := by
    rintro rfl
    rw [Rat.cast_zero, eq_comm, arsinh_eq_zero_iff] at hr
    exact h (by exact_mod_cast hr)
  exact irrational_sinh r0 ⟨q, by rw [hr, sinh_arsinh]⟩

theorem irrational_arcosh {q : ℚ} (h : 1 < q) : Irrational (arcosh q) := by
  rintro ⟨r, hr⟩
  have q1 : (1:ℝ) < q := by exact_mod_cast h
  have r0 : r ≠ 0 := by
    rintro rfl
    have := arcosh_pos q1
    rw [← hr, Rat.cast_zero] at this
    exact lt_irrefl _ this
  exact irrational_cosh r0 ⟨q, by rw [hr, cosh_arcosh q1.le]⟩

theorem irrational_artanh {q : ℚ} (lo : -1 < q) (hi : q < 1) (h : q ≠ 0) :
    Irrational (artanh q) := by
  rintro ⟨r, hr⟩
  have m : (q:ℝ) ∈ Set.Ioo (-1) 1 := ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩
  have t := tanh_artanh m
  have r0 : r ≠ 0 := by
    rintro rfl
    rw [← hr, Rat.cast_zero, tanh_zero] at t
    exact h (by exact_mod_cast t.symm)
  exact irrational_tanh r0 ⟨q, by rw [hr, t]⟩

/-! The same for arguments `m * 2^e` and values `n * 2^k` -/

section Dyadic
variable {m e : ℤ} (n k : ℤ)

theorem expm1_ne_dyadic (h : m ≠ 0) : exp (m * 2^e) - 1 ≠ n * 2^k := by
  rw [← dyadic_cast m e]; exact (irrational_expm1 (dyadic_ne_zero e h)).ne_dyadic n k

theorem sinh_ne_dyadic (h : m ≠ 0) : sinh (m * 2^e) ≠ n * 2^k := by
  rw [← dyadic_cast m e]; exact (irrational_sinh (dyadic_ne_zero e h)).ne_dyadic n k

theorem cosh_ne_dyadic (h : m ≠ 0) : cosh (m * 2^e) ≠ n * 2^k := by
  rw [← dyadic_cast m e]; exact (irrational_cosh (dyadic_ne_zero e h)).ne_dyadic n k

theorem tanh_ne_dyadic (h : m ≠ 0) : tanh (m * 2^e) ≠ n * 2^k := by
  rw [← dyadic_cast m e]; exact (irrational_tanh (dyadic_ne_zero e h)).ne_dyadic n k

theorem log1p_ne_dyadic (h : m ≠ 0) (lo : -1 < (m:ℝ) * 2^e) : log (1 + m * 2^e) ≠ n * 2^k := by
  rw [← dyadic_cast m e] at lo ⊢
  exact (irrational_log1p (by exact_mod_cast lo) (dyadic_ne_zero e h)).ne_dyadic n k

theorem arsinh_ne_dyadic (h : m ≠ 0) : arsinh (m * 2^e) ≠ n * 2^k := by
  rw [← dyadic_cast m e]; exact (irrational_arsinh (dyadic_ne_zero e h)).ne_dyadic n k

theorem arcosh_ne_dyadic (lo : 1 < (m:ℝ) * 2^e) : arcosh (m * 2^e) ≠ n * 2^k := by
  rw [← dyadic_cast m e] at lo ⊢
  exact (irrational_arcosh (by exact_mod_cast lo)).ne_dyadic n k

theorem artanh_ne_dyadic (h : m ≠ 0) (lo : -1 < (m:ℝ) * 2^e) (hi : (m:ℝ) * 2^e < 1) :
    artanh (m * 2^e) ≠ n * 2^k := by
  rw [← dyadic_cast m e] at lo hi ⊢
  exact (irrational_artanh (by exact_mod_cast lo) (by exact_mod_cast hi)
    (dyadic_ne_zero e h)).ne_dyadic n k

end Dyadic

end AsIfReal.Math64
