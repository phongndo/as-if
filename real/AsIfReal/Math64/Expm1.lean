import AsIf.Math64.Source.Expm1
import AsIfReal.Math64.HyperNear

/-!
**`as_if_expm1_cr` rounds `e^x - 1` correctly for every binary64 `x`**: `expm1_correct` for the
finite ones but the zeros, and `expm1_every` for all words.
-/

namespace AsIfReal.Math64.Expm1
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real DdRound HyperNear

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

theorem exp_below_one {v : ℝ} (h : v < 0) : exp v < 1 := by
  rw [← exp_zero]; exact exp_lt_exp.mpr h

/-- The size of the result. -/
theorem size {v : ℝ} (h : -39 ≤ v) : |v|/40 ≤ |exp v - 1| := by
  rcases le_or_gt 0 v with p | n
  · have := add_one_le_exp v
    rw [abs_of_nonneg p, abs_of_nonneg (by linarith)]; linarith
  · have a := add_one_le_exp (-v)
    have b : exp v * exp (-v) = 1 := by rw [← exp_add]; simp
    have c : exp v * (1 - v) ≤ 1 := by rw [← b]; gcongr; linarith
    have l : exp v < 1 := exp_below_one n
    have q := mul_nonneg (show 0 ≤ v + 39 by linarith) (show 0 ≤ 1 - exp v by linarith)
    rw [abs_of_neg n, abs_of_neg (by linarith)]
    linarith

variable {x : W64}

theorem c64 : finite 0x4050000000000000#64 ∧ real64 0x4050000000000000#64 = 64 := by
  obtain ⟨f, e⟩ := real64_power (w := 0x4050000000000000#64) (b := 1029) (by decide)
    (by norm_num) (by norm_num)
  exact ⟨f, by rw [e]; norm_num⟩

/-- The code before the exact step. -/
theorem guess_right (fx : finite x) (lo : 1/2^54 ≤ |real64 x|) (h1 : -39 ≤ real64 x)
    (h2 : real64 x ≤ 0x162e42fefa39ef/2^43) :
    Right |exp (real64 x) - 1| (asif_m64_expm1_guess x) := by
  obtain ⟨f, c⟩ := c64
  have large := dle_iff f fx
  have minus := dlt_iff fx finite_zero
  rw [c] at large
  rw [real64_zero] at minus
  unfold asif_m64_expm1_guess
  cases g : dle 0x4050000000000000#64 x with
  | true =>
    have g := large.mp g
    have e : exp (-real64 x) * exp (real64 x) = 1 := by rw [← exp_add]; simp
    have big : 2^80 ≤ exp (real64 x) := by
      calc (2:ℝ)^80 ≤ 2.7182818283^64 := by norm_num
        _ ≤ exp 1^64 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
        _ = exp ((64:ℕ)*1) := (exp_natCast_mul _ _).symm
        _ ≤ _ := exp_le_exp.mpr (by norm_num; exact g)
    have top : exp (real64 x) ≤ 2^1024 * (1 - 1/2^50) := by
      rw [← Exp.exp_top]; exact ExpStep.exp_below (h2.trans Exp.top_bounds.1)
    rw [Bool.cond_true, abs_of_nonneg (by norm_num at big; linarith)]
    refine far_right fx (by linarith) (h2.trans (by norm_num)) (.inl rfl) ?_ ?_
    · rw [show (0#32 : W).toInt = 0 from rfl, zpow_zero, mul_one,
        show exp (real64 x) - 1 - exp (real64 x) = -1 by ring, abs_neg, abs_one,
        le_div_iff₀ (by positivity), one_mul]
      exact big
    · calc (exp (real64 x) - 1) * (1 + 1/2^54) ≤ 2^1024 * (1 - 1/2^50) * (1 + 1/2^54) := by
            gcongr; linarith
        _ = 2^1024 * ((1 - 1/2^50) * (1 + 1/2^54)) := mul_assoc _ _ _
        _ ≤ 2^1024 * 1 := by gcongr; norm_num
        _ = _ := mul_one _
  | false =>
    have g : real64 x < 64 := not_le.mp fun h => by rw [large.mpr h] at g; cases g
    have a := expm1_core_spec fx lo (by rw [abs_le]; constructor <;> linarith)
    have s := size h1
    have lo' : 1/2^800 ≤ |exp (real64 x) - 1| := by
      refine le_trans ?_ s
      calc (1:ℝ)/2^800 ≤ 1/2^60 :=
            one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
        _ ≤ 1/2^54/40 := by norm_num
        _ ≤ _ := by gcongr
    have top : |exp (real64 x) - 1| ≤ 2^1000 := by
      have := exp_rough (v := real64 x) 64 (by push_cast; exact g.le)
      have p := exp_pos (real64 x)
      calc |exp (real64 x) - 1| ≤ 2^(2*64) := by
            rw [abs_le]; constructor <;> norm_num at this ⊢ <;> linarith
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by norm_num)
    rw [Bool.cond_false]
    dsimp only
    generalize asif_m64_expm1_core x = p at *
    refine pair_right 65#32 (κ := 1/2^53) ?_ (by decide) (by decide) (by norm_num) le_rfl lo' top
    cases n : dlt x 0x0000000000000000#64 with
    | true =>
      rw [abs_of_neg (by linarith [exp_below_one (minus.mp n)])]
      exact a.neg
    | false =>
      have n : 0 ≤ real64 x := not_lt.mp fun h => by rw [minus.mpr h] at n; cases n
      rw [abs_of_nonneg (by linarith [add_one_le_exp (real64 x)])]
      exact a

/-- The sign of the result. -/
theorem sign (nz : real64 x ≠ 0) : exp (real64 x) - 1 =
    cond (SineSign.isNeg x) (-|exp (real64 x) - 1|) |exp (real64 x) - 1| := by
  have p := abs_pos.mpr nz
  have s := SineSign.real_sign x
  cases h : SineSign.isNeg x <;> rw [h] at s
  · rw [Bool.cond_false] at s ⊢
    rw [abs_of_nonneg (by rw [s]; linarith [add_one_le_exp |real64 x|])]
  · rw [Bool.cond_true] at s ⊢
    rw [abs_of_neg (by rw [s]; linarith [exp_below_one (neg_lt_zero.mpr p)]), neg_neg]

/-- The function of the exact step. -/
theorem kind (nz : real64 x ≠ 0) : |exp (real64 x) - 1| =
    hyper (cond ((x &&& 0x8000000000000000#64) == 0#64) 0#32 1#32) (real64 (dabs x)) := by
  have p := abs_pos.mpr nz
  have s := SineSign.real_sign x
  rw [SineSign.sign_word, real64_dabs]
  cases h : SineSign.isNeg x <;> rw [h] at s
  · rw [Bool.cond_false] at s
    rw [show cond (cond false 0x8000000000000000#64 0#64 == 0#64) 0#32 1#32 = 0#32 from rfl,
      hyper_expm1, ← s, abs_of_nonneg (by rw [s]; linarith [add_one_le_exp |real64 x|])]
  · rw [Bool.cond_true] at s
    rw [show cond (cond true 0x8000000000000000#64 0#64 == 0#64) 0#32 1#32 = 1#32 by decide,
      hyper_rest, ← s, abs_of_neg (by rw [s]; linarith [exp_below_one (neg_lt_zero.mpr p)])]
    ring

/-- Numbers below `2^-54`. -/
theorem near_zero (fx : finite x) (nz : real64 x ≠ 0) (h : |real64 x| ≤ 1/2^54) :
    Rounds64 (exp (real64 x) - 1) x := by
  have p := abs_pos.mpr nz
  have q : (real64 x)^2 ≤ 1/2^54 * |real64 x| := by rw [← sq_abs, sq]; gcongr
  have c := abs_le.mp (abs_abs_sub_abs_le (exp (real64 x) - 1) (real64 x))
  have d : |exp (real64 x) - 1 - real64 x| ≤ 0.6/2^54 * |real64 x| := by
    have b := exp_bound (x := real64 x) (h.trans (by norm_num)) (show 0 < 3 by norm_num)
    rw [show ∑ m ∈ Finset.range 3, real64 x^m/(m.factorial : ℝ) = 1 + real64 x + real64 x^2/2 by
        simp [Finset.sum_range_succ, Nat.factorial],
      show ((Nat.succ 3 : ℕ)/((Nat.factorial 3 : ℕ)*(3:ℕ)) : ℝ) = 2/9 by
        norm_num [Nat.factorial]] at b
    have c : |real64 x|^3 ≤ 1/2^54 * |real64 x| * (1/2^54) := by
      calc |real64 x|^3 = |real64 x| * |real64 x| * |real64 x| := by ring
        _ ≤ 1/2^54 * |real64 x| * (1/2^54) := by gcongr
    have b := abs_le.mp b
    have s := sq_nonneg (real64 x)
    rw [abs_le]
    norm_num at b c q p ⊢
    constructor <;> linarith [b.1, b.2]
  have n := small (V := |exp (real64 x) - 1|) fx nz (by linarith) (by linarith)
  have half : (0.6:ℝ)/2^54 * |real64 x| ≤ 0.5 * |real64 x| :=
    mul_le_mul_of_nonneg_right (by norm_num) p.le
  have r := SineSign.signed (show 0 < |exp (real64 x) - 1| by linarith) n (SineSign.isNeg x)
  rwa [← sign nz, ← SineSign.sign_word, parts] at r

/-- **`as_if_expm1_cr` returns the rounding of `e^x - 1`** for every finite `x` but the zeros, for
every large enough number of steps. Overflow gives infinity. -/
theorem _root_.AsIfReal.Math64.expm1_correct (fx : finite x) (nz : real64 x ≠ 0) :
    ∃ n y, Rounds64 (exp (real64 x) - 1) y ∧ ∀ fuel ≥ n, as_if_expm1_cr fuel x = some y := by
  obtain ⟨cd, -, -⟩ := real64_code x
  have ab : real64 (dabs x) = |real64 x| := real64_dabs x
  have code := SineSign.dabs_toNat x
  have fx' : x.toNat % 2^63 < 0x7ff0000000000000 := fx
  obtain ⟨-, e54⟩ := real64_power (w := 0x3c90000000000000#64) (b := 969) (by decide)
    (by norm_num) (by norm_num)
  have e54 : real64 0x3c90000000000000#64 = 1/2^54 := by rw [e54]; norm_num
  by_cases s : x.toNat % 2^63 < 0x3c90000000000000
  · refine ⟨0, x, near_zero fx nz ?_, fun fuel _ => ?_⟩
    · rw [← ab, ← e54]
      exact real_le (by decide) (by rw [code]; exact s.le)
    · unfold as_if_expm1_cr
      dsimp only
      rw [below_test.mpr s, Bool.cond_true]
  have lo : 1/2^54 ≤ |real64 x| := by
    rw [← ab, ← e54]
    exact real_le (by rw [code]; omega) (by rw [code]; exact not_lt.mp s)
  have f1 : finite (dneg 0x4043800000000000#64) := by unfold finite; decide
  have f2 : finite 0x40862e42fefa39ef#64 := by unfold finite; decide
  have c1 : real64 (dneg 0x4043800000000000#64) = -39 := by
    rw [real64_dneg, ExpCore.const (m := 39) (k := 1074) (n := 0) (by decide +kernel) (by norm_num)]
    norm_num
  have c2 : real64 0x40862e42fefa39ef#64 = 0x162e42fefa39ef/2^43 := by
    rw [ExpCore.const (m := 0x162e42fefa39ef) (k := 1031) (n := 43) (by decide +kernel)
      (by norm_num)]
    norm_num
  have low := dle_iff f1 fx
  have high := dle_iff fx f2
  have p := dlt_iff finite_zero fx
  have m := dlt_iff fx finite_zero
  rw [real64_zero] at p m
  rw [c1] at low
  by_cases h1 : -39 ≤ real64 x
  · by_cases h2 : real64 x ≤ real64 0x40862e42fefa39ef#64
    · have right := guess_right fx lo h1 (by rw [← c2]; exact h2)
      have ne (j : ℕ) : |exp (real64 x) - 1| ≠ cut .binary64 j := by
        have a := ne_cut (F := fun t => exp t - 1) fx nz (fun m e n k h => expm1_ne_dyadic _ _ h)
        have b := ne_cut (F := fun t => 1 - exp t) fx nz (fun m e n k h c =>
          expm1_ne_dyadic (-n) k h (e := e) (by push_cast; linarith))
        rcases abs_cases (exp (real64 x) - 1) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
        · exact a j
        · rw [neg_sub]; exact b j
      obtain ⟨n, y, near, cases⟩ := finish (u := dabs x) (by rw [code]; omega)
        (by rw [code]; omega) (by
          rw [ab, abs_lt]
          rw [c2] at h2
          norm_num at h2
          constructor <;> linarith) (kind nz) ne right
      have r := SineSign.signed (abs_pos.mpr (by
        intro z
        exact nz (exp_eq_one_iff _ |>.mp (by linarith)))) near (SineSign.isNeg x)
      rw [← sign nz, ← SineSign.sign_word] at r
      refine ⟨n, _, r, fun fuel hf => ?_⟩
      unfold as_if_expm1_cr
      dsimp only
      rw [Bool.eq_false_iff.mpr (mt below_test.mp s), low.mpr h1, high.mpr h2]
      generalize asif_m64_expm1_guess x = g at *
      rw [Bool.cond_false, Bool.and_self, Bool.not_true, Bool.cond_false]
      rcases cases with ⟨c, e⟩ | ⟨c, e⟩
      · rw [c, Bool.cond_true, e]
      · rw [c, Bool.cond_false, show asif_m64_hyper_near fuel _ (x &&& 0x7fffffffffffffff#64) g.c =
          some y from e fuel hf]
    · have h3 := (ExpStep.border (x := x) (c := 0x40862e42fefa39ef#64)
        (d := 0x40862e42fefa39f0#64) (by decide) (by decide)).2 (not_le.mp h2)
      rw [ExpCore.const (c := 0x40862e42fefa39f0#64) (m := 0x162e42fefa39f0) (k := 1031) (n := 43)
        (by decide +kernel) (by norm_num)] at h3
      have pos : 0 < real64 x := lt_of_lt_of_le (by norm_num) h3
      refine ⟨0, 0x7ff0000000000000#64, .inl ⟨by linarith [add_one_le_exp (real64 x)],
        nearest_inf ?_⟩, fun _ _ => ?_⟩
      · have := exp_le_exp.mpr (Exp.top_bounds.2.trans (by norm_num at h3 ⊢; exact h3))
        rw [Exp.exp_top] at this
        linarith
      · unfold as_if_expm1_cr
        dsimp only
        rw [Bool.eq_false_iff.mpr (mt below_test.mp s), Bool.eq_false_iff.mpr (mt high.mp h2),
          p.mpr pos, Bool.cond_false, Bool.and_false, Bool.not_false, Bool.cond_true,
          Bool.cond_true]
  · have h1 := not_le.mp h1
    have neg : real64 x < 0 := by linarith
    have e39 : exp (real64 x) ≤ 1/2^55 := by
      have a : (2:ℝ)^55 ≤ exp (-real64 x) := by
        calc (2:ℝ)^55 ≤ 2.7182818283^39 := by norm_num
          _ ≤ exp 1^39 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
          _ = exp ((39:ℕ)*1) := (exp_natCast_mul _ _).symm
          _ ≤ _ := exp_le_exp.mpr (by norm_num; linarith)
      have b : exp (real64 x) * exp (-real64 x) = 1 := by rw [← exp_add]; simp
      rw [le_div_iff₀ (by positivity), ← b]
      exact mul_le_mul_of_nonneg_left a (exp_pos _).le
    have p0 := exp_pos (real64 x)
    have r := SineSign.signed (V := 1 - exp (real64 x)) (by norm_num at e39; linarith)
      (SineSign.one_near (by linarith) (by linarith)) true
    rw [Bool.cond_true, Bool.cond_true, neg_sub] at r
    refine ⟨0, _, r, fun _ _ => ?_⟩
    unfold as_if_expm1_cr
    dsimp only
    rw [Bool.eq_false_iff.mpr (mt below_test.mp s), Bool.eq_false_iff.mpr
        (mt low.mp (not_le.mpr h1)), Bool.eq_false_iff.mpr (mt p.mp (not_lt.mpr neg.le)),
      m.mpr neg, Bool.cond_false, Bool.false_and, Bool.not_false, Bool.cond_true,
      Bool.cond_false, Bool.cond_true]
    decide

/-- **Every input.** A zero gives itself, `e^∞ - 1 = ∞`, `e^(-∞) - 1 = -1`, and a NaN gives the NaN
of the model. All other inputs are correctly rounded. -/
theorem _root_.AsIfReal.Math64.expm1_every (x : W64) :
    (x.toNat % 2^63 = 0 ∧ ∀ fuel, as_if_expm1_cr fuel x = some x) ∨
    (finite x ∧ real64 x ≠ 0 ∧ ∃ y, Rounds64 (exp (real64 x) - 1) y ∧
      ∃ n, ∀ fuel ≥ n, as_if_expm1_cr fuel x = some y) ∨
    (x = 0x7ff0000000000000#64 ∧ ∀ fuel, as_if_expm1_cr fuel x = some 0x7ff0000000000000#64) ∨
    (x = 0xfff0000000000000#64 ∧ ∀ fuel, as_if_expm1_cr fuel x = some 0xbff0000000000000#64) ∨
    (isNaN x ∧ ∀ fuel, as_if_expm1_cr fuel x = some 0x7ff8000000000000#64) := by
  have xl := x.isLt
  by_cases z : x.toNat % 2^63 = 0
  · refine .inl ⟨z, fun fuel => ?_⟩
    unfold as_if_expm1_cr
    dsimp only
    rw [below_test.mpr (by rw [z]; decide), Bool.cond_true]
  by_cases fx : finite x
  · obtain ⟨n, y, h, all⟩ := expm1_correct fx (zero_code z)
    exact .inr (.inl ⟨fx, zero_code z, y, h, n, all⟩)
  have fx : 0x7ff0000000000000 ≤ x.toNat % 2^63 := not_lt.mp fx
  have t : BitVec.ult (x &&& 0x7fffffffffffffff#64) 0x3c90000000000000#64 = false :=
    Bool.eq_false_iff.mpr (mt below_test.mp (by
      rw [show (0x3c90000000000000#64).toNat = 0x3c90000000000000 from rfl]; omega))
  rcases Nat.eq_or_lt_of_le fx with i | nan
  · rcases (show x.toNat = 0x7ff0000000000000 ∨ x.toNat = 0xfff0000000000000 by omega) with h | h
    · obtain rfl : x = 0x7ff0000000000000#64 := BitVec.eq_of_toNat_eq h
      refine .inr (.inr (.inl ⟨rfl, fun fuel => ?_⟩))
      unfold as_if_expm1_cr
      dsimp only
      rw [t, show dle 0x7ff0000000000000#64 0x40862e42fefa39ef#64 = false by decide +kernel,
        show dlt 0x0000000000000000#64 0x7ff0000000000000#64 = true by decide +kernel,
        Bool.and_false]
      rfl
    · obtain rfl : x = 0xfff0000000000000#64 := BitVec.eq_of_toNat_eq h
      refine .inr (.inr (.inr (.inl ⟨rfl, fun fuel => ?_⟩)))
      unfold as_if_expm1_cr
      dsimp only
      rw [t, show dle (dneg 0x4043800000000000#64) 0xfff0000000000000#64 = false by decide +kernel,
        show dlt 0x0000000000000000#64 0xfff0000000000000#64 = false by decide +kernel,
        show dlt 0xfff0000000000000#64 0x0000000000000000#64 = true by decide +kernel,
        Bool.false_and]
      rfl
  · have nan : isNaN x := nan
    refine .inr (.inr (.inr (.inr ⟨nan, fun fuel => ?_⟩)))
    have l (b : W64) : dlt b x = false ∧ dlt x b = false ∧ dle b x = false :=
      ⟨(compare_nan (.inr nan)).1, (compare_nan (.inl nan)).1, (compare_nan (.inr nan)).2.1⟩
    unfold as_if_expm1_cr
    dsimp only
    rw [t, (l _).2.2, (l _).1, (l _).2.1, Bool.false_and,
      show dadd x x = _ from (nan_result (.inl nan) 0#64).1]
    rfl

end AsIfReal.Math64.Expm1
