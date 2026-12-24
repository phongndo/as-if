import AsIfReal.Math64.HyperParts

/-!
**`as_if_sinh_cr` rounds `sinh x` correctly for every binary64 `x`**: `sinh_correct` for the finite
ones but the zeros, and `sinh_every` for all words.
-/

namespace AsIfReal.Math64.Sinh
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real DdRound HyperNear HyperParts

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

variable {x : W64}

/-- The code before the exact step. -/
theorem guess_right {a : W64} (fa : finite a) (lo : 1/2^26 ≤ real64 a)
    (hi : real64 a ≤ 0x1633ce8fb9f87d/2^43) : Right (sinh (real64 a))
      (cond (dlt a 0x4044000000000000#64) (asif_m64_dd_near (asif_m64_sinh_dd a) 65#32)
        (asif_m64_exp_far a 1#32)) := by
  obtain ⟨f, c⟩ := c40
  have t := dlt_iff fa f
  rw [c] at t
  have a0 : 0 ≤ real64 a := le_trans (by positivity) lo
  cases g : dlt a 0x4044000000000000#64 with
  | true =>
    have g := t.mp g
    have p := sinh_pair fa (le_trans (by norm_num) lo) (by linarith)
    refine pair_right 65#32 p (by decide) (by decide) (by norm_num) le_rfl ?_ ?_
    · refine le_trans ?_ (self_le_sinh_iff.mpr a0)
      exact (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num)
        (by norm_num))).trans lo
    · have := rough (t := real64 a) (by linarith)
      have := exp_pos (-real64 a)
      rw [sinh_eq]
      calc _ ≤ (2:ℝ)^128 := by linarith [exp_pos (real64 a)]
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num)
  | false =>
    have g : 40 ≤ real64 a := not_lt.mp fun h => by rw [t.mpr h] at g; cases g
    exact far far_sinh fa g hi

/-- **`as_if_sinh_cr` returns the rounding of `sinh x`** for every finite `x` but the zeros, for
every large enough number of steps. Overflow gives an infinity. -/
theorem _root_.AsIfReal.Math64.sinh_correct (fx : finite x) (nz : real64 x ≠ 0) :
    ∃ n y, Rounds64 (sinh (real64 x)) y ∧ ∀ fuel ≥ n, as_if_sinh_cr fuel x = some y := by
  have ab : real64 (dabs x) = |real64 x| := real64_dabs x
  have code := SineSign.dabs_toNat x
  have X0 := abs_pos.mpr nz
  obtain ⟨b1, b2⟩ := least (x := x) (b := 997) (c := 0x3e50000000000000#64) (by decide)
    (by norm_num) (by norm_num)
  by_cases s : x.toNat % 2^63 < 0x3e50000000000000
  · obtain ⟨h1, h2⟩ := sinh_small X0.le ((b1 s).trans (by norm_num))
    have r := odd (F := sinh) sinh_neg (sinh_pos_iff.mpr X0) (small fx nz h1 h2)
    rw [parts] at r
    refine ⟨0, x, r, fun fuel _ => ?_⟩
    unfold as_if_sinh_cr
    dsimp only
    rw [below_test.mpr s, Bool.cond_true]
  have lo := b2 (not_lt.mp s)
  by_cases big : 0x408633ce8fb9f87d < x.toNat % 2^63
  · have h : 0x1633ce8fb9f87e/2^43 ≤ |real64 x| := by
      rw [← ab, ← threshold.2]
      exact real_le (by rw [code]; exact Nat.mod_lt _ (by decide)) (by rw [code]; exact big)
    have r := odd (F := sinh) sinh_neg (sinh_pos_iff.mpr X0) (nearest_inf (overflow h).1)
    refine ⟨0, _, r, fun fuel _ => ?_⟩
    unfold as_if_sinh_cr
    dsimp only
    rw [Bool.eq_false_iff.mpr (mt below_test.mp s), (above_test (b := 0x408633ce8fb9f87d#64)).mpr big,
      Bool.eq_false_iff.mpr (mt (above_test (b := 0x7ff0000000000000#64)).mp (not_lt.mpr (show x.toNat % 2^63 ≤ _ from
        (show x.toNat % 2^63 < 0x7ff0000000000000 from fx).le)))]
    rfl
  · have hi : real64 (dabs x) ≤ 0x1633ce8fb9f87d/2^43 := by
      rw [← threshold.1]
      exact real_le (by decide) (by rw [code]; exact not_lt.mp big)
    have right := guess_right (finite_dabs.mpr fx) (by rw [ab]; refine le_trans ?_ lo; norm_num) hi
    obtain ⟨n, y, near, cases⟩ := finish (u := dabs x) (kind := 2#32) (by rw [code]; omega)
      (by rw [code]; exact Nat.mod_lt _ (by decide)) (hi.trans_lt (by norm_num))
      (hyper_sinh _).symm
      (ne_cut (F := sinh) (finite_dabs.mpr fx) (by rw [ab]; exact X0.ne')
        (fun m e n k h => sinh_ne_dyadic _ _ h)) right
    rw [ab] at near
    have r := odd (F := sinh) sinh_neg (sinh_pos_iff.mpr X0) near
    refine ⟨n, _, r, fun fuel hf => ?_⟩
    unfold as_if_sinh_cr
    dsimp only
    rw [Bool.eq_false_iff.mpr (mt below_test.mp s), Bool.eq_false_iff.mpr (mt (above_test (b := 0x408633ce8fb9f87d#64)).mp big),
      Bool.cond_false, Bool.cond_false]
    change _ ∨ _ at cases
    rw [show x &&& 0x7fffffffffffffff#64 = dabs x from rfl]
    generalize cond (dlt (dabs x) 0x4044000000000000#64)
      (asif_m64_dd_near (asif_m64_sinh_dd (dabs x)) 65#32) (asif_m64_exp_far (dabs x) 1#32) = g at *
    rcases cases with ⟨c, e⟩ | ⟨c, e⟩
    · rw [c, Bool.cond_true, e]
    · rw [c, Bool.cond_false, e fuel hf]

/-- **Every input.** Zeros and infinities give themselves, and a NaN gives the NaN of the model. All
other inputs are correctly rounded. -/
theorem _root_.AsIfReal.Math64.sinh_every (x : W64) :
    (x.toNat % 2^63 = 0 ∧ ∀ fuel, as_if_sinh_cr fuel x = some x) ∨
    (finite x ∧ real64 x ≠ 0 ∧ ∃ y, Rounds64 (sinh (real64 x)) y ∧
      ∃ n, ∀ fuel ≥ n, as_if_sinh_cr fuel x = some y) ∨
    (x = 0x7ff0000000000000#64 ∧ ∀ fuel, as_if_sinh_cr fuel x = some 0x7ff0000000000000#64) ∨
    (x = 0xfff0000000000000#64 ∧ ∀ fuel, as_if_sinh_cr fuel x = some 0xfff0000000000000#64) ∨
    (isNaN x ∧ ∀ fuel, as_if_sinh_cr fuel x = some 0x7ff8000000000000#64) := by
  rcases kinds x with z | ⟨fx, nz⟩ | rfl | rfl | nan
  · refine .inl ⟨z, fun fuel => ?_⟩
    unfold as_if_sinh_cr
    dsimp only
    rw [below_test.mpr (by rw [z]; decide), Bool.cond_true]
  · obtain ⟨n, y, h, all⟩ := sinh_correct fx nz
    exact .inr (.inl ⟨fx, nz, y, h, n, all⟩)
  · exact .inr (.inr (.inl ⟨rfl, fun _ => rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨rfl, fun _ => rfl⟩)))
  · have h : 0x7ff0000000000000 < x.toNat % 2^63 := nan
    refine .inr (.inr (.inr (.inr ⟨nan, fun fuel => ?_⟩)))
    unfold as_if_sinh_cr
    dsimp only
    rw [Bool.eq_false_iff.mpr (mt below_test.mp (by
        rw [show (0x3e50000000000000#64).toNat = 0x3e50000000000000 from rfl]; omega)),
      above_test.mpr (by rw [show (0x408633ce8fb9f87d#64).toNat = 0x408633ce8fb9f87d from rfl]; omega),
      (above_test (b := 0x7ff0000000000000#64)).mpr h, nan_sum nan]
    rfl

end AsIfReal.Math64.Sinh
