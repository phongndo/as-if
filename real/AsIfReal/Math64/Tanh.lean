import AsIfReal.Math64.HyperParts

/-!
**`as_if_tanh_cr` rounds `tanh x` correctly for every binary64 `x`**: `tanh_correct` for the finite
ones but the zeros, and `tanh_every` for all words.
-/

namespace AsIfReal.Math64.Tanh
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real DdRound HyperNear HyperParts

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {x : W64}

theorem c20 : finite 0x4034000000000000#64 ∧ real64 0x4034000000000000#64 = 20 := by
  refine ⟨by unfold finite; decide, ?_⟩
  rw [ExpCore.const (m := 20) (k := 1074) (n := 0) (by decide +kernel) (by norm_num)]
  norm_num

theorem positive {t : ℝ} (h : 0 < t) : 0 < tanh t := by
  rw [tanh_eq_sinh_div_cosh]; exact div_pos (sinh_pos_iff.mpr h) (cosh_pos t)

theorem at_most (t : ℝ) : tanh t ≤ 1 := by
  rw [tanh_eq_sinh_div_cosh, div_le_one (cosh_pos t), sinh_eq, cosh_eq]
  linarith [exp_pos (-t)]

/-- The code before the exact step. -/
theorem guess_right {a : W64} (fa : finite a) (lo : 1/2^27 ≤ real64 a) (hi : real64 a < 20) :
    Right (tanh (real64 a)) (asif_m64_dd_near (asif_m64_tanh_dd a) 65#32) := by
  have p := tanh_pair fa lo (by linarith)
  have a0 : 0 < real64 a := lt_of_lt_of_le (by positivity) lo
  refine pair_right 65#32 p (by decide) (by decide) (by norm_num) le_rfl ?_
    ((at_most _).trans (one_le_pow₀ (by norm_num)))
  have r := rough (t := real64 a) (by linarith)
  have q : exp (-real64 a) ≤ 1 := by rw [← exp_zero]; exact exp_le_exp.mpr (by linarith)
  have c : cosh (real64 a) ≤ 2^128 := by rw [cosh_eq]; norm_num at r ⊢; linarith
  rw [tanh_eq_sinh_div_cosh, le_div_iff₀ (cosh_pos _)]
  calc 1/2^800 * cosh (real64 a) ≤ 1/2^800 * 2^128 := by gcongr
    _ ≤ 1/2^27 := by
      rw [show 800 = 672 + 128 from rfl, pow_add, ← div_div, div_mul_cancel₀ _ (by positivity)]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    _ ≤ _ := lo.trans (self_le_sinh_iff.mpr a0.le)

/-- From 20 on, the result is 1. -/
theorem large {t : ℝ} (h : 20 ≤ t) : Nearest64 (tanh t) 0x3ff0000000000000#64 := by
  refine SineSign.one_near ?_ (at_most t)
  have i : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
  have big : 2^28 ≤ exp t := by
    calc (2:ℝ)^28 ≤ 2.7182818283^20 := by norm_num
      _ ≤ exp 1^20 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ = exp ((20:ℕ)*1) := (exp_natCast_mul _ _).symm
      _ ≤ _ := exp_le_exp.mpr (by norm_num; exact h)
  have p := exp_pos (-t)
  have small : exp (-t) * 2^28 ≤ 1 := by rw [← i]; gcongr
  rw [tanh_eq_sinh_div_cosh, le_div_iff₀ (cosh_pos t), sinh_eq, cosh_eq]
  norm_num at big small ⊢
  linarith

/-- **`as_if_tanh_cr` returns the rounding of `tanh x`** for every finite `x` but the zeros, for
every large enough number of steps. -/
theorem _root_.AsIfReal.Math64.tanh_correct (fx : finite x) (nz : real64 x ≠ 0) :
    ∃ n y, Rounds64 (tanh (real64 x)) y ∧ ∀ fuel ≥ n, as_if_tanh_cr fuel x = some y := by
  have ab : real64 (dabs x) = |real64 x| := real64_dabs x
  have code := SineSign.dabs_toNat x
  have X0 := abs_pos.mpr nz
  obtain ⟨b1, b2⟩ := least (x := x) (b := 996) (c := 0x3e40000000000000#64) (by decide)
    (by norm_num) (by norm_num)
  by_cases s : x.toNat % 2^63 < 0x3e40000000000000
  · obtain ⟨h1, h2⟩ := tanh_small X0.le ((b1 s).trans (by norm_num))
    have r := odd (F := tanh) tanh_neg (positive X0) (small fx nz h1 h2)
    rw [parts] at r
    refine ⟨0, x, r, fun fuel _ => ?_⟩
    unfold as_if_tanh_cr
    dsimp only
    rw [below_test.mpr s, Bool.cond_true]
  have lo := b2 (not_lt.mp s)
  obtain ⟨f, c⟩ := c20
  have t := dlt_iff (finite_dabs.mpr fx) f
  rw [c] at t
  by_cases big : real64 (dabs x) < 20
  · have right := guess_right (finite_dabs.mpr fx) (by rw [ab]; refine le_trans ?_ lo; norm_num) big
    obtain ⟨n, y, near, cases⟩ := finish (u := dabs x) (kind := 4#32) (by rw [code]; omega)
      (by rw [code]; exact Nat.mod_lt _ (by decide)) (by linarith) (hyper_tanh _).symm
      (ne_cut (F := tanh) (finite_dabs.mpr fx) (by rw [ab]; exact X0.ne')
        (fun m e n k h => tanh_ne_dyadic _ _ h)) right
    rw [ab] at near
    have r := odd (F := tanh) tanh_neg (positive X0) near
    refine ⟨n, _, r, fun fuel hf => ?_⟩
    unfold as_if_tanh_cr
    dsimp only
    rw [Bool.eq_false_iff.mpr (mt below_test.mp s),
      show x &&& 0x7fffffffffffffff#64 = dabs x from rfl, t.mpr big, Bool.not_true,
      Bool.cond_false, Bool.cond_false]
    generalize asif_m64_dd_near (asif_m64_tanh_dd (dabs x)) 65#32 = g at *
    rcases cases with ⟨c, e⟩ | ⟨c, e⟩
    · rw [c, Bool.cond_true, e]
    · rw [c, Bool.cond_false, e fuel hf]
  · have r := odd (F := tanh) tanh_neg (positive X0) (large (by rw [← ab]; exact not_lt.mp big))
    refine ⟨0, _, r, fun fuel _ => ?_⟩
    unfold as_if_tanh_cr
    dsimp only
    rw [Bool.eq_false_iff.mpr (mt below_test.mp s),
      Bool.eq_false_iff.mpr (mt (above_test (b := 0x7ff0000000000000#64)).mp
        (not_lt.mpr (show x.toNat % 2^63 ≤ _ from
          (show x.toNat % 2^63 < 0x7ff0000000000000 from fx).le))),
      show x &&& 0x7fffffffffffffff#64 = dabs x from rfl, Bool.eq_false_iff.mpr (mt t.mp big)]
    rfl

/-- **Every input.** Zeros give themselves, infinities give 1 with their sign, and a NaN gives the
NaN of the model. All other inputs are correctly rounded. -/
theorem _root_.AsIfReal.Math64.tanh_every (x : W64) :
    (x.toNat % 2^63 = 0 ∧ ∀ fuel, as_if_tanh_cr fuel x = some x) ∨
    (finite x ∧ real64 x ≠ 0 ∧ ∃ y, Rounds64 (tanh (real64 x)) y ∧
      ∃ n, ∀ fuel ≥ n, as_if_tanh_cr fuel x = some y) ∨
    (x = 0x7ff0000000000000#64 ∧ ∀ fuel, as_if_tanh_cr fuel x = some 0x3ff0000000000000#64) ∨
    (x = 0xfff0000000000000#64 ∧ ∀ fuel, as_if_tanh_cr fuel x = some 0xbff0000000000000#64) ∨
    (isNaN x ∧ ∀ fuel, as_if_tanh_cr fuel x = some 0x7ff8000000000000#64) := by
  rcases kinds x with z | ⟨fx, nz⟩ | rfl | rfl | nan
  · refine .inl ⟨z, fun fuel => ?_⟩
    unfold as_if_tanh_cr
    dsimp only
    rw [below_test.mpr (by rw [z]; decide), Bool.cond_true]
  · obtain ⟨n, y, h, all⟩ := tanh_correct fx nz
    exact .inr (.inl ⟨fx, nz, y, h, n, all⟩)
  · exact .inr (.inr (.inl ⟨rfl, fun _ => rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨rfl, fun _ => rfl⟩)))
  · have h : 0x7ff0000000000000 < x.toNat % 2^63 := nan
    have nan' : isNaN (dabs x) := by
      show 0x7ff0000000000000 < (dabs x).toNat % 2^63
      rw [SineSign.dabs_toNat, Nat.mod_mod]; exact h
    refine .inr (.inr (.inr (.inr ⟨nan, fun fuel => ?_⟩)))
    unfold as_if_tanh_cr
    dsimp only
    rw [Bool.eq_false_iff.mpr (mt below_test.mp (by
        rw [show (0x3e40000000000000#64).toNat = 0x3e40000000000000 from rfl]; omega)),
      (above_test (b := 0x7ff0000000000000#64)).mpr h, nan_sum nan,
      show dlt (x &&& 0x7fffffffffffffff#64) 0x4034000000000000#64 = false from
        (compare_nan (.inl nan')).1]
    rfl

end AsIfReal.Math64.Tanh
