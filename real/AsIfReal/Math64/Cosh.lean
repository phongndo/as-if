import AsIfReal.Math64.HyperParts

/-!
**`as_if_cosh_cr` rounds `cosh x` correctly for every binary64 `x`**: `cosh_correct` for the finite
ones, and `cosh_every` for all words.
-/

namespace AsIfReal.Math64.Cosh
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real DdRound HyperNear HyperParts

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {x : W64}

/-- The code before the exact step. -/
theorem guess_right {a : W64} (fa : finite a) (lo : 0 ≤ real64 a)
    (hi : real64 a ≤ 0x1633ce8fb9f87d/2^43) : Right (cosh (real64 a))
      (cond (dlt a 0x4044000000000000#64) (asif_m64_dd_near (asif_m64_cosh_dd a) 69#32)
        (asif_m64_exp_far a 1#32)) := by
  obtain ⟨f, c⟩ := c40
  have t := dlt_iff fa f
  rw [c] at t
  cases g : dlt a 0x4044000000000000#64 with
  | true =>
    have g := t.mp g
    have p := cosh_pair fa lo (by linarith)
    refine pair_right 69#32 p (by decide) (by decide) (by norm_num) le_rfl ?_ ?_
    · refine le_trans ?_ (one_le_cosh _)
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ (by norm_num)
    · have r := rough (t := real64 a) (by linarith)
      have q : exp (-real64 a) ≤ 1 := by rw [← exp_zero]; exact exp_le_exp.mpr (by linarith)
      rw [cosh_eq]
      calc _ ≤ (2:ℝ)^128 := by norm_num at r ⊢; linarith
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num)
  | false =>
    have g : 40 ≤ real64 a := not_lt.mp fun h => by rw [t.mpr h] at g; cases g
    exact far far_cosh fa g hi

/-- Results next to 1. -/
theorem near_one (h : |real64 x| ≤ 1/2^27) :
    Nearest64 (cosh (real64 x)) 0x3ff0000000000000#64 := by
  obtain ⟨f, e⟩ := real64_power (w := 0x3ff0000000000000#64) (b := 1023) (by decide)
    (by norm_num) (by norm_num)
  have e : real64 0x3ff0000000000000#64 = 1 := by rw [e]; norm_num
  have a := cosh_small (abs_nonneg _) h
  have b := one_le_cosh (real64 x)
  rw [cosh_abs] at a
  have n := small (V := cosh (real64 x)) f (by rw [e]; norm_num)
    (by rw [e, abs_one, mul_one]; norm_num; linarith) (by rw [e, abs_one, mul_one]; exact a)
  rwa [show dabs 0x3ff0000000000000#64 = 0x3ff0000000000000#64 by decide] at n

/-- **`as_if_cosh_cr` returns the rounding of `cosh x`** for every finite `x`, for every large
enough number of steps. Overflow gives infinity. -/
theorem _root_.AsIfReal.Math64.cosh_correct (fx : finite x) :
    ∃ n y, Rounds64 (cosh (real64 x)) y ∧ ∀ fuel ≥ n, as_if_cosh_cr fuel x = some y := by
  have ab : real64 (dabs x) = |real64 x| := real64_dabs x
  have code := SineSign.dabs_toNat x
  have pos := cosh_pos (real64 x)
  obtain ⟨b1, b2⟩ := least (x := x) (b := 996) (c := 0x3e40000000000000#64) (by decide)
    (by norm_num) (by norm_num)
  by_cases s : x.toNat % 2^63 < 0x3e40000000000000
  · refine ⟨0, _, .inl ⟨pos, near_one ((b1 s).trans (by norm_num))⟩, fun fuel _ => ?_⟩
    unfold as_if_cosh_cr
    dsimp only
    rw [below_test.mpr s, Bool.cond_true]
  have lo := b2 (not_lt.mp s)
  by_cases big : 0x408633ce8fb9f87d < x.toNat % 2^63
  · have h : 0x1633ce8fb9f87e/2^43 ≤ |real64 x| := by
      rw [← ab, ← threshold.2]
      exact real_le (by rw [code]; exact Nat.mod_lt _ (by decide)) (by rw [code]; exact big)
    have r := nearest_inf (overflow h).2
    rw [cosh_abs] at r
    refine ⟨0, _, .inl ⟨pos, r⟩, fun fuel _ => ?_⟩
    unfold as_if_cosh_cr
    dsimp only
    rw [Bool.eq_false_iff.mpr (mt below_test.mp s),
      (above_test (b := 0x408633ce8fb9f87d#64)).mpr big,
      Bool.eq_false_iff.mpr (mt (above_test (b := 0x7ff0000000000000#64)).mp
        (not_lt.mpr (show x.toNat % 2^63 ≤ _ from
          (show x.toNat % 2^63 < 0x7ff0000000000000 from fx).le)))]
    rfl
  · have hi : real64 (dabs x) ≤ 0x1633ce8fb9f87d/2^43 := by
      rw [← threshold.1]
      exact real_le (by decide) (by rw [code]; exact not_lt.mp big)
    have X0 : 0 < |real64 x| := lt_of_lt_of_le (by positivity) lo
    have right := guess_right (finite_dabs.mpr fx) (by rw [ab]; exact X0.le) hi
    obtain ⟨n, y, near, cases⟩ := finish (u := dabs x) (kind := 3#32) (by rw [code]; omega)
      (by rw [code]; exact Nat.mod_lt _ (by decide)) (hi.trans_lt (by norm_num))
      (hyper_cosh _).symm
      (ne_cut (F := cosh) (finite_dabs.mpr fx) (by rw [ab]; exact X0.ne')
        (fun m e n k h => cosh_ne_dyadic _ _ h)) right
    rw [ab, cosh_abs] at near
    refine ⟨n, _, .inl ⟨pos, near⟩, fun fuel hf => ?_⟩
    unfold as_if_cosh_cr
    dsimp only
    rw [Bool.eq_false_iff.mpr (mt below_test.mp s),
      Bool.eq_false_iff.mpr (mt (above_test (b := 0x408633ce8fb9f87d#64)).mp big),
      Bool.cond_false, Bool.cond_false, show x &&& 0x7fffffffffffffff#64 = dabs x from rfl]
    generalize cond (dlt (dabs x) 0x4044000000000000#64)
      (asif_m64_dd_near (asif_m64_cosh_dd (dabs x)) 69#32) (asif_m64_exp_far (dabs x) 1#32) = g at *
    rcases cases with ⟨c, e⟩ | ⟨c, e⟩
    · rw [c, Bool.cond_true, e]
    · rw [c, Bool.cond_false, e fuel hf]

/-- **Every input.** Both infinities give `+inf`, and a NaN gives the NaN of the model. All other
inputs are correctly rounded, also the zeros, which give 1. -/
theorem _root_.AsIfReal.Math64.cosh_every (x : W64) :
    (finite x ∧ ∃ y, Rounds64 (cosh (real64 x)) y ∧
      ∃ n, ∀ fuel ≥ n, as_if_cosh_cr fuel x = some y) ∨
    ((x = 0x7ff0000000000000#64 ∨ x = 0xfff0000000000000#64) ∧
      ∀ fuel, as_if_cosh_cr fuel x = some 0x7ff0000000000000#64) ∨
    (isNaN x ∧ ∀ fuel, as_if_cosh_cr fuel x = some 0x7ff8000000000000#64) := by
  by_cases fx : finite x
  · obtain ⟨n, y, h, all⟩ := cosh_correct fx
    exact .inl ⟨fx, y, h, n, all⟩
  rcases kinds x with z | ⟨fx', -⟩ | rfl | rfl | nan
  · exact absurd (show x.toNat % 2^63 < 0x7ff0000000000000 by omega) fx
  · exact absurd fx' fx
  · exact .inr (.inl ⟨.inl rfl, fun _ => rfl⟩)
  · exact .inr (.inl ⟨.inr rfl, fun _ => rfl⟩)
  · have h : 0x7ff0000000000000 < x.toNat % 2^63 := nan
    refine .inr (.inr ⟨nan, fun fuel => ?_⟩)
    unfold as_if_cosh_cr
    dsimp only
    rw [Bool.eq_false_iff.mpr (mt below_test.mp (by
        rw [show (0x3e40000000000000#64).toNat = 0x3e40000000000000 from rfl]; omega)),
      above_test.mpr (by rw [show (0x408633ce8fb9f87d#64).toNat = 0x408633ce8fb9f87d from rfl]; omega),
      (above_test (b := 0x7ff0000000000000#64)).mpr h, nan_sum nan]
    rfl

end AsIfReal.Math64.Cosh
