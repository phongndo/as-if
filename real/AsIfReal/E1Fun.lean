import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
The exponential integral `E_1(x) = ∫_x^∞ e^-t/t dt` for `x > 0`, and `G(x) = e^x * E_1(x)`. Mathlib has no name for
them. `G` solves `G' = G - 1/x`, and any bounded function that solves it up to `ρ` is within `ρ` of `G`.
-/

namespace AsIfReal
open Real Set MeasureTheory Filter

/-- The exponential integral. -/
noncomputable def E1 (x : ℝ) : ℝ := ∫ t in Ioi x, exp (-t)/t

namespace E1
variable {x y : ℝ}

/-- `e^x * E_1(x)`. -/
noncomputable def G (x : ℝ) : ℝ := exp x*E1 x

theorem continuousAt_f (hx : 0 < x) : ContinuousAt (fun t : ℝ => exp (-t)/t) x :=
  (continuous_exp.comp continuous_neg).continuousAt.div continuousAt_id hx.ne'

theorem continuousOn_f : ContinuousOn (fun t : ℝ => exp (-t)/t) (Ioi 0) :=
  fun _ ht => (continuousAt_f ht).continuousWithinAt

/-- The integral that defines `E1` exists. -/
theorem integrable (hx : 0 < x) : IntegrableOn (fun t : ℝ => exp (-t)/t) (Ioi x) := by
  refine Integrable.mono' ((integrableOn_exp_neg_Ioi x).const_mul (1/x))
    ((continuousOn_f.mono (Ioi_subset_Ioi hx.le)).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  have t0 : 0 < t := hx.trans ht
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_eq_mul_one_div, mul_comm]
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hx (le_of_lt ht)) (exp_pos _).le

/-- Two values differ by the integral between them. -/
theorem split (hx : 0 < x) (h : x ≤ y) : E1 x = (∫ t in x..y, exp (-t)/t) + E1 y :=
  (intervalIntegral.integral_interval_add_Ioi (integrable hx) (integrable (hx.trans_le h))).symm

theorem hasDerivAt (hx : 0 < x) : HasDerivAt E1 (-(exp (-x)/x)) x := by
  have h2 : 0 < x/2 := by linarith
  have ii : IntervalIntegrable (fun t : ℝ => exp (-t)/t) volume (x/2) x := by
    refine ContinuousOn.intervalIntegrable (continuousOn_f.mono fun t ht => ?_)
    rw [uIcc_of_le (by linarith)] at ht
    exact lt_of_lt_of_le h2 ht.1
  have d := intervalIntegral.integral_hasDerivAt_right ii
    (continuousOn_f.stronglyMeasurableAtFilter isOpen_Ioi x hx) (continuousAt_f hx)
  have e : E1 =ᶠ[nhds x] fun y => E1 (x/2) - ∫ t in (x/2)..y, exp (-t)/t := by
    filter_upwards [Ioi_mem_nhds (show x/2 < x by linarith)] with y hy
    rw [split h2 (le_of_lt hy)]; ring
  have d := (d.const_sub (E1 (x/2)))
  exact d.congr_of_eventuallyEq e

theorem nonneg (hx : 0 < x) : 0 ≤ E1 x :=
  setIntegral_nonneg measurableSet_Ioi fun t ht => by
    have : 0 < t := hx.trans ht
    positivity

/-- `E_1(x) ≤ e^-x/x`. -/
theorem le_exp (hx : 0 < x) : E1 x ≤ exp (-x)/x := by
  have h : E1 x ≤ ∫ t in Ioi x, (1/x)*exp (-t) := by
    refine setIntegral_mono_on (integrable hx) ((integrableOn_exp_neg_Ioi x).const_mul (1/x)) measurableSet_Ioi ?_
    intro t ht
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hx (le_of_lt ht)) (exp_pos _).le
  rw [integral_const_mul, integral_exp_neg_Ioi] at h
  rwa [div_eq_mul_one_div, mul_comm]

theorem tends : Tendsto E1 atTop (nhds 0) := by
  have h : Tendsto (fun x : ℝ => exp (-x)) atTop (nhds 0) := tendsto_exp_neg_atTop_nhds_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx using nonneg hx
  · filter_upwards [eventually_ge_atTop 1] with x hx
    refine (le_exp (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [exp_pos (-x)]

/-- A function on `[x, ∞)` that grows towards the limit 0 is not positive. -/
theorem nonpos_of_mono {d d' : ℝ → ℝ} (h : ∀ t, x ≤ t → HasDerivAt d (d' t) t) (h' : ∀ t, x ≤ t → 0 ≤ d' t)
    (lim : Tendsto d atTop (nhds 0)) : d x ≤ 0 := by
  have mono : MonotoneOn d (Ici x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici x) (fun t ht => (h t ht).continuousAt.continuousWithinAt)
      (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Ici] at ht; exact (h t (le_of_lt ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at ht; rw [(h t (le_of_lt ht)).deriv]; exact h' t (le_of_lt ht)
  refine ge_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop x] with t ht using mono self_mem_Ici ht ht

theorem G_eq (x : ℝ) : E1 x = G x*exp (-x) := by unfold G; rw [mul_right_comm, ← exp_add]; simp

theorem hasDerivAt_G (hx : 0 < x) : HasDerivAt G (G x - 1/x) x := by
  have d := (Real.hasDerivAt_exp x).mul (hasDerivAt hx)
  refine d.congr_deriv ?_
  unfold G
  have : exp x*exp (-x) = 1 := by rw [← exp_add]; simp
  have h0 := hx.ne'
  field_simp
  linear_combination (-1:ℝ)*this

theorem tends_exp : Tendsto (fun t : ℝ => exp (-t)) atTop (nhds 0) := tendsto_exp_neg_atTop_nhds_zero

/-- **Comparison on `[x, ∞)`.** A bounded `R` whose residual `R' - R + 1/t` lies in `[0, ρ]` is at most `G`, and at
least `G - ρ`. -/
theorem tail {R R' : ℝ → ℝ} {M ρ : ℝ} (hx : 0 < x) (h : ∀ t, x ≤ t → HasDerivAt R (R' t) t)
    (bd : ∀ t, x ≤ t → |R t| ≤ M) (lo : ∀ t, x ≤ t → 0 ≤ R' t - R t + 1/t) (hi : ∀ t, x ≤ t → R' t - R t + 1/t ≤ ρ) :
    R x ≤ G x ∧ G x - ρ ≤ R x := by
  have e (t : ℝ) : HasDerivAt (fun t : ℝ => exp (-t)) (-exp (-t)) t := by
    exact ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
  have d (t : ℝ) (ht : x ≤ t) : HasDerivAt (fun t => R t*exp (-t) - E1 t) ((R' t - R t + 1/t)*exp (-t)) t := by
    refine (((h t ht).mul (e t)).sub (hasDerivAt (hx.trans_le ht))).congr_deriv ?_
    ring
  have lim : Tendsto (fun t => R t*exp (-t)) atTop (nhds 0) := by
    have z : Tendsto (fun t : ℝ => M*exp (-t)) atTop (nhds 0) := by simpa using tends_exp.const_mul M
    refine squeeze_zero_norm' ?_ z
    filter_upwards [eventually_ge_atTop x] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_right (bd t ht) (exp_pos _).le
  have lim1 : Tendsto (fun t => R t*exp (-t) - E1 t) atTop (nhds 0) := by simpa using lim.sub tends
  have up := nonpos_of_mono d (fun t ht => mul_nonneg (lo t ht) (exp_pos _).le) lim1
  have lim2 : Tendsto (fun t => -(R t*exp (-t) - E1 t) - ρ*exp (-t)) atTop (nhds 0) := by
    simpa using lim1.neg.sub (tends_exp.const_mul ρ)
  have dn := nonpos_of_mono (d := fun t => -(R t*exp (-t) - E1 t) - ρ*exp (-t))
    (d' := fun t => (ρ - (R' t - R t + 1/t))*exp (-t))
    (fun t ht => ((d t ht).neg.sub ((e t).const_mul ρ)).congr_deriv (by ring))
    (fun t ht => mul_nonneg (by linarith [hi t ht]) (exp_pos _).le) lim2
  rw [G_eq] at up dn
  have p := exp_pos (-x)
  constructor
  · by_contra c
    have := mul_pos (sub_pos.mpr (not_le.mp c)) p
    linarith [show (R x - G x)*exp (-x) = R x*exp (-x) - G x*exp (-x) by ring]
  · by_contra c
    have := mul_pos (sub_pos.mpr (not_le.mp c)) p
    linarith [show (G x - ρ - R x)*exp (-x) = G x*exp (-x) - ρ*exp (-x) - R x*exp (-x) by ring]

/-- `1/(x+1) ≤ G(x) ≤ 1/x`. -/
theorem G_lower (hx : 0 < x) : 1/(x+1) ≤ G x := by
  refine (tail (R := fun t => 1/(t+1)) (R' := fun t => -(1/(t+1)^2)) (M := 1) (ρ := 1/x) hx ?_ ?_ ?_ ?_).1
  · intro t ht
    have t0 : 0 < t := hx.trans_le ht
    have d := ((hasDerivAt_id t).add_const (1:ℝ)).inv (by simpa using (by linarith : t+1 ≠ 0))
    refine (d.congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [one_div])).congr_deriv ?_
    simp [neg_div]
  · intro t ht
    have t0 : 0 < t := hx.trans_le ht
    rw [abs_of_pos (by positivity), div_le_one (by linarith)]; linarith
  · intro t ht
    have t0 : 0 < t := hx.trans_le ht
    have : -(1/(t+1)^2) - 1/(t+1) + 1/t = 1/(t*(t+1)^2) := by field_simp; ring
    rw [this]; positivity
  · intro t ht
    have t0 : 0 < t := hx.trans_le ht
    have a : 0 < 1/(t+1)^2 := by positivity
    have b : 0 < 1/(t+1) := by positivity
    have c : 1/t ≤ 1/x := one_div_le_one_div_of_le hx ht
    linarith

theorem G_upper (hx : 0 < x) : G x ≤ 1/x := by
  have h := mul_le_mul_of_nonneg_left (le_exp hx) (exp_pos x).le
  have : exp x*(exp (-x)/x) = 1/x := by rw [← mul_div_assoc, ← exp_add]; simp
  rwa [this] at h

theorem G_pos (hx : 0 < x) : 0 < G x := lt_of_lt_of_le (by positivity) (G_lower hx)
theorem pos (hx : 0 < x) : 0 < E1 x := by rw [G_eq]; exact mul_pos (G_pos hx) (exp_pos _)

theorem lower (hx : 0 < x) : exp (-x)/(x+1) ≤ E1 x := by
  rw [G_eq, div_eq_mul_one_div, mul_comm]
  exact mul_le_mul_of_nonneg_right (G_lower hx) (exp_pos _).le

/-- `E_1` decreases, and so does `G`. -/
theorem anti : StrictAntiOn E1 (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun t ht => (hasDerivAt ht).continuousAt.continuousWithinAt) ?_
  intro t ht
  rw [interior_Ioi] at ht
  have t0 : 0 < t := ht
  rw [(hasDerivAt ht).deriv]
  have : 0 < exp (-t)/t := by positivity
  linarith

/-- `G < 1/x`, strictly. -/
theorem G_lt (hx : 0 < x) : G x < 1/x := by
  by_contra c
  -- Otherwise `G - 1/t` has derivative `≥ 1/x^2 > 0` at `x`, but it is at most 0 everywhere.
  have eq : G x = 1/x := le_antisymm (G_upper hx) (not_lt.mp c)
  have d : HasDerivAt (fun t : ℝ => G t - 1/t) ((G x - 1/x) + 1/x^2) x := by
    refine ((hasDerivAt_G hx).sub ((hasDerivAt_inv hx.ne').congr_of_eventuallyEq
      (Eventually.of_forall fun s => by simp [one_div]))).congr_deriv ?_
    rw [one_div]; ring
  have m : IsLocalMax (fun t : ℝ => G t - 1/t) x := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    have := G_upper ht
    rw [eq]; linarith
  have z := m.hasDerivAt_eq_zero d
  rw [eq, sub_self, zero_add] at z
  have : 0 < 1/x^2 := by positivity
  linarith

theorem anti_G : StrictAntiOn G (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun t ht => (hasDerivAt_G ht).continuousAt.continuousWithinAt) ?_
  intro t ht
  rw [interior_Ioi] at ht
  rw [(hasDerivAt_G ht).deriv]
  linarith [G_lt ht]

end E1
end AsIfReal
