import AsIfReal.TrigCore
import AsIf.MathCore.TrigErr
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
The error of the core at each level: if the reduction is within `|t|/2^45 + 2^-56` of `t`, `|t| ≤ 0.79`
and `|sin t| ≥ 2^-37`, a result `y` (the sine or the cosine of `t`) with `|y| ≤ 2^-j` is computed
within `errD j` units of `2^-80`.
-/

namespace AsIfReal.Trig
open Real AsIf AsIf.Trig AsIf.MathCore AsIf.EFT.Lane AsIfReal AsIfReal.Softsign

set_option maxRecDepth 10000

theorem sinErr_cast (q : ℚ) : ((Sincos.sinError q : ℚ) : ℝ) = sinErr (q : ℝ) := by
  unfold Sincos.sinError sinErr
  by_cases c : q ≤ 1/41
  · have c' : (q : ℝ) ≤ 1/41 := by have := (Rat.cast_le (K := ℝ)).mpr c; push_cast at this; exact this
    rw [ite_eq_left c, ite_eq_left c']; push_cast; ring
  · have c' : ¬(q : ℝ) ≤ 1/41 := fun h => c (Rat.cast_le (K := ℝ).mp (by push_cast; exact h))
    rw [ite_eq_right c, ite_eq_right c']; push_cast; ring

theorem sinErr_mono {a b : ℝ} (_a0 : 0 ≤ a) (h : a ≤ b) : sinErr a ≤ sinErr b := by
  unfold sinErr
  split_ifs with c1 c2 c2
  · gcongr
  · nlinarith
  · exact absurd (h.trans c2) c1
  · gcongr

theorem parts {r : DF} (o : Ok r) : |real r.hi| ≤ (1+1/2^23) * |dv r| ∧ |real r.lo| ≤ 1/2^23 * |dv r| := by
  have s := o.small
  have t1 := abs_add_le (dv r) (-real r.lo)
  rw [abs_neg, show dv r + -real r.lo = real r.hi by unfold dv; ring] at t1
  have := abs_nonneg (real r.lo)
  constructor <;> norm_num [-abs_nonneg] at * <;> linarith

/-- `|t| ≤ 1.19 |sin t|` for `|t| ≤ 0.79`. -/
theorem t_le_sin {t : ℝ} (t1 : |t| ≤ 79/100) : |t| ≤ 119/100 * |Real.sin t| := by
  have se : |Real.sin t| = Real.sin |t| := by
    rcases le_total 0 t with c | c
    · rw [abs_of_nonneg c, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi c (by
        have := (abs_le.mp t1).2; have := Real.pi_gt_three; linarith))]
    · rw [abs_of_nonpos c, Real.sin_neg, abs_of_nonpos]
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := -t) (by linarith) (by
        have := (abs_le.mp t1).1; have := Real.pi_gt_three; linarith)
      rw [Real.sin_neg] at this; linarith
  rw [se]
  rcases eq_or_lt_of_le (abs_nonneg t) with z | p
  · rw [← z]; simp
  · have s := Real.sin_gt_sub_cube p
    have : |t|^3 ≤ (79/100)^2 * |t| := by
      rw [pow_succ, pow_two, show |t| * |t| * |t| = |t|^2 * |t| by ring, mul_comm (|t|^2)]
      have : |t|^2 ≤ (79/100)^2 := by gcongr
      nlinarith
    nlinarith

/-- **The error at each level.** -/
theorem level_err {r : DF} {t : ℝ} (o : Ok r) (t1 : |t| ≤ 79/100) (h : |dv r - t| ≤ |t|/2^45 + 1/2^56)
    (big : 1/2^37 ≤ |Real.sin t|) :
    Ok (asif_mc_sincos_reduced r).1 ∧ Ok (asif_mc_sincos_reduced r).2 ∧
    (∀ j, 2^80 * |Real.sin t| ≤ (2:ℝ)^(80 - j) → |dv (asif_mc_sincos_reduced r).1 - Real.sin t| ≤ errD j / 2^80) ∧
    (∀ j, 2^80 * |Real.cos t| ≤ (2:ℝ)^(80 - j) → |dv (asif_mc_sincos_reduced r).2 - Real.cos t| ≤ errD j / 2^80) := by
  set ρ := |t|/2^45 + 1/2^56 with hρ
  have t0 := abs_nonneg t
  have tb : |t| ≤ 119/100 * |Real.sin t| := t_le_sin t1
  have sb := Real.abs_sin_le_one t
  -- the sizes of the pair
  obtain ⟨k1, k2⟩ := parts o
  have db := abs_near h
  have dl : |t| - ρ ≤ |dv r| := by
    have := abs_sub_abs_le_abs_sub t (dv r); rw [abs_sub_comm] at this; linarith
  have hl : |dv r| ≤ |real r.hi| + |real r.lo| := abs_add_le _ _
  have sm := o.small
  have s0 : 1/2^40 ≤ |real r.hi| := by
    have := abs_sin_le t
    have : 1/2^37 ≤ |t| := by linarith
    norm_num [hρ] at *; nlinarith
  have s1 : |real r.hi| ≤ 51/64 := by norm_num [hρ] at *; nlinarith
  have v1 : |dv r| ≤ 1 := by norm_num [hρ] at *; linarith
  obtain ⟨o1, o2, e1, e2⟩ := core_near o s0 s1 v1 h
  have ρ0 : 0 ≤ ρ := by positivity
  refine ⟨o1, o2, fun j hj => ?_, fun j hj => ?_⟩
  · -- the sine at level `j`
    have j37 : j ≤ 37 := by
      by_contra c
      have : (2:ℝ)^(80 - j) ≤ 2^42 := pow_le_pow_right₀ (by norm_num) (by omega)
      have : (2:ℝ)^43 ≤ 2^80 * |Real.sin t| := by
        have := mul_le_mul_of_nonneg_left big (show (0:ℝ) ≤ 2^80 by positivity)
        norm_num at this ⊢; linarith
      norm_num at *; linarith
    have hj' : |Real.sin t| ≤ 1/2^j := by
      rw [show (2:ℝ)^(80 - j) = 2^80 * (1/2^j) by
        rw [mul_one_div, eq_div_iff (by positivity), ← pow_add]; congr 1; omega] at hj
      exact le_of_mul_le_mul_left hj (by positivity)
    have tu : |t| ≤ (uQ j : ℝ) := by
      unfold uQ
      split_ifs with z
      · push_cast; exact t1
      · have m : |t| ≤ min (79/100 : ℝ) (119/100/2^j) := le_min t1 (by
          have := mul_le_mul_of_nonneg_left hj' (show (0:ℝ) ≤ 119/100 by norm_num)
          rw [mul_one_div] at this; linarith)
        have : ((min (79/100 : ℚ) (119/100/2^j) : ℚ) : ℝ) = min (79/100 : ℝ) (119/100/2^j) := by
          rw [Rat.cast_min]; push_cast; rfl
        rw [this]; exact m
    have ρu : ρ ≤ (rhoQ j : ℝ) := by unfold rhoQ; push_cast; rw [hρ]; gcongr
    have hb : |real r.hi| ≤ ((uQ j + rhoQ j)*(1+1/2^23) : ℚ) := by
      push_cast; norm_num at k1 ⊢; nlinarith
    have E := sinErr_mono (abs_nonneg _) hb
    rw [← sinErr_cast] at E
    have dv' : |dv r|/2^74 ≤ ((uQ j + rhoQ j : ℚ) : ℝ)/2^74 := by
      push_cast; gcongr; linarith
    have mv : ρ*(|Real.cos t| + ρ) ≤ (rhoQ j : ℝ)*(1 + rhoQ j) := by
      have := Real.abs_cos_le_one t
      have r0 : (0:ℝ) ≤ rhoQ j := ρ0.trans ρu
      gcongr
    have bq : (2^80 : ℝ) * (((Sincos.sinError ((uQ j + rhoQ j)*(1+1/2^23)) : ℚ) : ℝ) + ((uQ j + rhoQ j : ℚ) : ℝ)/2^74 +
        (rhoQ j : ℝ)*(1 + rhoQ j)) ≤ (boundQ j : ℝ) := by
      have : (2^80*(Sincos.sinError ((uQ j + rhoQ j)*(1+1/2^23)) + (uQ j + rhoQ j)/2^74 + rhoQ j*(1 + rhoQ j)) : ℚ) ≤ boundQ j := by
        unfold boundQ; dsimp only; split_ifs
        · exact le_max_left _ _
        · exact le_rfl
      have := (Rat.cast_le (K := ℝ)).mpr this
      push_cast at this ⊢; linarith
    have ok := List.all_eq_true.mp errD_ok j (List.mem_range.mpr (by omega))
    have dq : (boundQ j : ℝ) ≤ errD j := by
      have := of_decide_eq_true ok
      exact_mod_cast this
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · -- the cosine is at level 0
    have j0 : j = 0 := by
      by_contra c
      have : (2:ℝ)^(80 - j) ≤ 2^79 := pow_le_pow_right₀ (by norm_num) (by omega)
      have cl := Real.one_sub_sq_div_two_le_cos (x := t)
      have : t^2 ≤ (79/100)^2 := by rw [← sq_abs]; gcongr
      have : 1/2 < |Real.cos t| := lt_abs.mpr (.inl (by nlinarith))
      have := mul_lt_mul_of_pos_left this (show (0:ℝ) < 2^80 by positivity)
      have e : (2:ℝ)^80 * (1/2) = 2^79 := by norm_num
      linarith
    subst j0
    have ρu : ρ ≤ (rhoQ 0 : ℝ) := by
      unfold rhoQ uQ; push_cast; rw [hρ]; gcongr
    have mv : ρ*(|Real.sin t| + ρ) ≤ (rhoQ 0 : ℝ)*(1 + rhoQ 0) := by
      have r0 : (0:ℝ) ≤ rhoQ 0 := ρ0.trans ρu
      gcongr
    have bq : (2^80 : ℝ) * (29/2^48 + 1/2^74 + (rhoQ 0 : ℝ)*(1 + rhoQ 0)) ≤ (boundQ 0 : ℝ) := by
      have : (2^80*(29/2^48 + 1/2^74 + rhoQ 0*(1 + rhoQ 0)) : ℚ) ≤ boundQ 0 := by
        unfold boundQ; dsimp only; rw [ite_eq_left rfl]; exact le_max_right _ _
      have := (Rat.cast_le (K := ℝ)).mpr this
      push_cast at this ⊢; linarith
    have ok := List.all_eq_true.mp errD_ok 0 (List.mem_range.mpr (by omega))
    have dq : (boundQ 0 : ℝ) ≤ errD 0 := by
      have := of_decide_eq_true ok
      exact_mod_cast this
    rw [le_div_iff₀ (by positivity)]
    nlinarith

end AsIfReal.Trig
