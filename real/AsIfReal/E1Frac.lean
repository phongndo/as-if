import AsIfReal.E1Fun

/-!
The continued fraction `G(x) = 1/(x+1 - 1^2/(x+3 - 2^2/(x+5 - ...)))`. Its convergents `r_n = num n/den n` satisfy
`r_n' - r_n + 1/x = (n!)^2/(x*den_n^2)`, so `G - (n!)^2/(x*den_n^2) ≤ r_n ≤ G`.
-/

namespace AsIfReal.E1
open Real Set Filter

noncomputable def den : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x+1
  | n+2, x => (x+2*n+3)*den (n+1) x - (n+1)^2*den n x

noncomputable def num : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 1
  | n+2, x => (x+2*n+3)*num (n+1) x - (n+1)^2*num n x

variable {x : ℝ}

theorem den_grow (hx : 0 < x) (n : ℕ) : 0 < den n x ∧ (n+1)*den n x ≤ den (n+1) x := by
  induction n with
  | zero => simp only [den]; constructor <;> norm_num; exact hx.le
  | succ n ih =>
    obtain ⟨p, g⟩ := ih
    have p1 : 0 < den (n+1) x := lt_of_lt_of_le (by positivity) g
    refine ⟨p1, ?_⟩
    have h : ((n:ℝ)+1)*((n+1)*den n x) ≤ (n+1)*den (n+1) x := mul_le_mul_of_nonneg_left g (by positivity)
    have hx1 : 0 < x*den (n+1) x := mul_pos hx p1
    rw [show den (n+1+1) x = (x+2*n+3)*den (n+1) x - (n+1)^2*den n x from rfl]
    push_cast
    nlinarith

theorem den_pos (hx : 0 < x) (n : ℕ) : 0 < den n x := (den_grow hx n).1

theorem den_fact (hx : 0 < x) (n : ℕ) : (n.factorial : ℝ) ≤ den n x := by
  induction n with
  | zero => simp [den]
  | succ n ih =>
    refine le_trans ?_ (den_grow hx n).2
    rw [Nat.factorial_succ]; push_cast
    exact mul_le_mul_of_nonneg_left ih (by positivity)

theorem hasDerivAt_den (hx : x ≠ 0) (n : ℕ) :
    HasDerivAt (den (n+1)) (((n+1)*den (n+1) x - (n+1)^2*den n x)/x) x ∧
    HasDerivAt (den (n+2)) (((n+2)*den (n+2) x - (n+2)^2*den (n+1) x)/x) x := by
  have line (c : ℝ) : HasDerivAt (fun t : ℝ => t+c) 1 x := (hasDerivAt_id x).add_const c
  induction n with
  | zero =>
    constructor
    · refine (line 1).congr_deriv ?_
      simp only [den]; push_cast; field_simp; ring
    · have h := ((line 3).mul (line 1)).sub_const (1:ℝ)
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
      · simp only [den, Pi.mul_apply]; push_cast; ring
      · simp only [den]; push_cast; field_simp; ring
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · refine ih.2.congr_deriv ?_
      push_cast; ring
    · have h := ((line (2*n+5)).mul ih.2).sub (ih.1.const_mul (((n:ℝ)+2)^2))
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
      · rw [show den (n+1+2) t = (t+2*(n+1 : ℕ)+3)*den (n+2) t - ((n+1 : ℕ)+1)^2*den (n+1) t from rfl]
        simp only [Pi.sub_apply, Pi.mul_apply]; push_cast; ring
      · rw [show den (n+1+2) x = (x+2*(n+1 : ℕ)+3)*den (n+2) x - ((n+1 : ℕ)+1)^2*den (n+1) x from rfl,
          show den (n+1+1) x = den (n+2) x from rfl,
          show den (n+2) x = (x+2*n+3)*den (n+1) x - (n+1)^2*den n x from rfl]
        push_cast; field_simp; ring

theorem hasDerivAt_num (hx : x ≠ 0) (n : ℕ) :
    HasDerivAt (num (n+1)) (((n+1)*num (n+1) x + x*num (n+1) x - den (n+1) x - (n+1)^2*num n x)/x) x ∧
    HasDerivAt (num (n+2)) (((n+2)*num (n+2) x + x*num (n+2) x - den (n+2) x - (n+2)^2*num (n+1) x)/x) x := by
  have line (c : ℝ) : HasDerivAt (fun t : ℝ => t+c) 1 x := (hasDerivAt_id x).add_const c
  induction n with
  | zero =>
    constructor
    · refine ((hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun t => rfl)).congr_deriv ?_
      simp only [den, num]; push_cast; field_simp; ring
    · refine ((line 3).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
      · simp only [num]; push_cast; ring
      · simp only [den, num]; push_cast; field_simp; ring
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · refine ih.2.congr_deriv ?_
      push_cast; ring
    · have h := ((line (2*n+5)).mul ih.2).sub (ih.1.const_mul (((n:ℝ)+2)^2))
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv ?_
      · rw [show num (n+1+2) t = (t+2*(n+1 : ℕ)+3)*num (n+2) t - ((n+1 : ℕ)+1)^2*num (n+1) t from rfl]
        simp only [Pi.sub_apply, Pi.mul_apply]; push_cast; ring
      · rw [show num (n+1+2) x = (x+2*(n+1 : ℕ)+3)*num (n+2) x - ((n+1 : ℕ)+1)^2*num (n+1) x from rfl,
          show den (n+1+2) x = (x+2*(n+1 : ℕ)+3)*den (n+2) x - ((n+1 : ℕ)+1)^2*den (n+1) x from rfl,
          show num (n+1+1) x = num (n+2) x from rfl,
          show num (n+2) x = (x+2*n+3)*num (n+1) x - (n+1)^2*num n x from rfl,
          show den (n+2) x = (x+2*n+3)*den (n+1) x - (n+1)^2*den n x from rfl]
        push_cast; field_simp; ring

/-- Neighbouring convergents. -/
theorem cross (x : ℝ) (n : ℕ) : num (n+1) x*den n x - num n x*den (n+1) x = (n.factorial : ℝ)^2 := by
  induction n with
  | zero => simp [num, den]
  | succ n ih =>
    rw [show num (n+1+1) x = (x+2*n+3)*num (n+1) x - (n+1)^2*num n x from rfl,
      show den (n+1+1) x = (x+2*n+3)*den (n+1) x - (n+1)^2*den n x from rfl, Nat.factorial_succ]
    push_cast
    linear_combination ((n:ℝ)+1)^2*ih

theorem num_bounds (hx : 0 < x) (n : ℕ) : 0 ≤ num n x/den n x ∧ num n x/den n x ≤ n := by
  induction n with
  | zero => simp [num]
  | succ n ih =>
    have p := den_pos hx n
    have p1 := den_pos hx (n+1)
    have e : num (n+1) x/den (n+1) x = num n x/den n x + (n.factorial : ℝ)^2/(den n x*den (n+1) x) := by
      have := cross x n
      field_simp
      linear_combination this
    have f0 : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    have f1 : (n.factorial : ℝ)^2/(den n x*den (n+1) x) ≤ 1 := by
      rw [div_le_one (by positivity), pow_two]
      refine mul_le_mul (den_fact hx n) (le_trans ?_ (den_fact hx (n+1))) f0.le p.le
      exact_mod_cast Nat.factorial_le (Nat.le_succ n)
    rw [e]; push_cast
    constructor
    · have := ih.1; positivity
    · linarith [ih.2]

theorem den_mono (n : ℕ) : MonotoneOn (den (n+1)) (Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun t ht => (hasDerivAt_den (ne_of_gt ht) n).1.continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
  · rw [interior_Ioi] at ht; exact (hasDerivAt_den (ne_of_gt ht) n).1.differentiableAt.differentiableWithinAt
  · rw [interior_Ioi] at ht
    have t0 : 0 < t := ht
    rw [(hasDerivAt_den t0.ne' n).1.deriv]
    have g := mul_le_mul_of_nonneg_left (den_grow t0 n).2 (show (0:ℝ) ≤ n+1 by positivity)
    exact div_nonneg (by nlinarith) t0.le

/-- The error of convergent `n+1`. -/
noncomputable def gap (n : ℕ) (x : ℝ) : ℝ := ((n+1).factorial : ℝ)^2/(x*den (n+1) x^2)

theorem gap_anti (hx : 0 < x) (n : ℕ) {t : ℝ} (h : x ≤ t) : gap n t ≤ gap n x := by
  have p := den_pos hx (n+1)
  have m := den_mono n (show x ∈ Ioi (0:ℝ) from hx) (show t ∈ Ioi (0:ℝ) from hx.trans_le h) h
  unfold gap
  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
  exact mul_le_mul h (pow_le_pow_left₀ p.le m 2) (by positivity) (hx.trans_le h).le

/-- **The convergents are below `G`, by at most `gap`.** -/
theorem conv_near (hx : 0 < x) (n : ℕ) :
    num (n+1) x/den (n+1) x ≤ G x ∧ G x - gap n x ≤ num (n+1) x/den (n+1) x := by
  have res (t : ℝ) (t0 : 0 < t) : HasDerivAt (fun t => num (n+1) t/den (n+1) t)
      (num (n+1) t/den (n+1) t - 1/t + gap n t) t := by
    have p := den_pos t0 (n+1)
    refine ((hasDerivAt_num t0.ne' n).1.div (hasDerivAt_den t0.ne' n).1 p.ne').congr_deriv ?_
    have c := cross t n
    unfold gap
    rw [Nat.factorial_succ]; push_cast
    field_simp
    linear_combination ((n:ℝ)+1)^2*c
  refine tail (M := (n+1 : ℕ)) hx (fun t ht => res t (hx.trans_le ht)) (fun t ht => ?_) (fun t ht => ?_) fun t ht => ?_
  · have b := num_bounds (hx.trans_le ht) (n+1)
    rw [abs_of_nonneg b.1]; exact b.2
  · have t0 := hx.trans_le ht
    have : 0 ≤ gap n t := by unfold gap; positivity
    linarith
  · linarith [gap_anti hx n ht]

/-! ### The recursion of the code -/

/-- `k^2/(x+2k+1 - (k+1)^2/(x+2k+3 - ...))` with `m` divisions. -/
noncomputable def cf (x : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | m+1, k => (k:ℝ)^2/(x+2*k+1 - cf x m (k+1))

theorem cf_bounds (hx : 0 < x) (m k : ℕ) : 0 ≤ cf x m k ∧ cf x m k ≤ k := by
  induction m generalizing k with
  | zero => simp [cf]
  | succ m ih =>
    have h := (ih (k+1)).2
    push_cast at h
    have d : 0 < x + 2*k + 1 - cf x m (k+1) := by have : (0:ℝ) ≤ k := by positivity
                                                  linarith
    rw [cf]
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ d, pow_two]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem cf_den (hx : 0 < x) (m k : ℕ) : x + k ≤ x + 2*k + 1 - cf x m (k+1) := by
  have h := (cf_bounds hx m (k+1)).2
  push_cast at h; linarith

theorem cf_conv_from (hx : 0 < x) (m j : ℕ) :
    (num (j+1) x - cf x m (j+1)*num j x)/(den (j+1) x - cf x m (j+1)*den j x) = num (j+1+m) x/den (j+1+m) x := by
  induction m generalizing j with
  | zero => simp [cf]
  | succ m ih =>
    have d := cf_den hx m (j+1)
    have d0 : 0 < x + 2*((j+1 : ℕ):ℝ) + 1 - cf x m (j+1+1) := lt_of_lt_of_le (by positivity) d
    rw [show j+1+(m+1) = j+1+1+m by omega, ← ih (j+1), cf]
    generalize cf x m (j+1+1) = t at *
    rw [show num (j+1+1) x = (x+2*j+3)*num (j+1) x - (j+1)^2*num j x from rfl,
      show den (j+1+1) x = (x+2*j+3)*den (j+1) x - (j+1)^2*den j x from rfl]
    push_cast at d0 ⊢
    obtain ⟨D, eD⟩ : ∃ D : ℝ, D = x+2*((j:ℝ)+1)+1-t := ⟨_, rfl⟩
    rw [← eD] at d0 ⊢
    have n1 : num (j+1) x - ((j:ℝ)+1)^2/D*num j x =
        ((x+2*j+3)*num (j+1) x - (j+1)^2*num j x - t*num (j+1) x)/D := by
      rw [eq_div_iff d0.ne', sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ d0.ne', eD]; ring
    have n2 : den (j+1) x - ((j:ℝ)+1)^2/D*den j x =
        ((x+2*j+3)*den (j+1) x - (j+1)^2*den j x - t*den (j+1) x)/D := by
      rw [eq_div_iff d0.ne', sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ d0.ne', eD]; ring
    rw [n1, n2, div_div_div_cancel_right₀ d0.ne']

/-- The last division of the code gives a convergent. -/
theorem cf_conv (hx : 0 < x) (m : ℕ) : 1/(x+1 - cf x m 1) = num (m+1) x/den (m+1) x := by
  have := cf_conv_from hx m 0
  simp only [num, den, mul_zero, sub_zero, mul_one] at this
  rw [this, show 0+1+m = m+1 by omega]

theorem cf_near (hx : 0 < x) (m : ℕ) : 1/(x+1 - cf x m 1) ≤ G x ∧ G x - gap m x ≤ 1/(x+1 - cf x m 1) := by
  rw [cf_conv hx]; exact conv_near hx m

end AsIfReal.E1
