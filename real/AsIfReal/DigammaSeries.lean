import AsIfReal.Stirling

/-!
The digamma function: the Stirling series with its error, the monotone growth, and the reflection formula without
trigonometric functions.
-/

namespace AsIfReal.Digamma
open Real Filter Topology Set AsIfReal.Stirling

/-- The Stirling series after the logarithm, in `w = 1/y`. -/
noncomputable def asym (w : ℝ) : ℝ :=
  w/2 + w^2/12 - w^4/120 + w^6/252 - w^8/240 + w^10/132 - 691*w^12/32760 + w^14/12

theorem asym_deriv (w : ℝ) : HasDerivAt asym
    (1/2 + w/6 - w^3/30 + w^5/42 - w^7/30 + 5*w^9/66 - 691*w^11/2730 + 7*w^13/6) w := by
  have p (n : ℕ) (c : ℝ) : HasDerivAt (fun w : ℝ => c*w^n) (c*(n*w^(n-1))) w := (hasDerivAt_pow n w).const_mul c
  have h := (((((((p 1 (1/2)).add (p 2 (1/12))).add (p 4 (-1/120))).add (p 6 (1/252))).add (p 8 (-1/240))).add
    (p 10 (1/132))).add (p 12 (-691/32760))).add (p 14 (1/12))
  convert h using 1
  · funext w; simp only [asym, Pi.add_apply]; ring
  · norm_num; ring

/-- The derivative of the series is the series of the trigamma function. -/
theorem series_deriv {y : ℝ} (h : 0 < y) : HasDerivAt (fun y => log y - asym (1/y)) (tail (1/y)) y := by
  have i : HasDerivAt (fun y : ℝ => 1/y) (-(1/y)^2) y := by
    have := hasDerivAt_inv h.ne'
    simp only [one_div]
    convert this using 1
    rw [inv_pow]
  have a := (hasDerivAt_log h.ne').sub ((asym_deriv (1/y)).comp y i)
  refine HasDerivAt.congr_deriv (f := fun y => log y - asym (1/y)) a ?_
  unfold tail
  rw [← one_div]
  ring

theorem bound_deriv {y : ℝ} (h : 0 < y) :
    HasDerivAt (fun y : ℝ => 3617/8160*(1/y)^16) (-(3617/510*(1/y)^17)) y := by
  have i : HasDerivAt (fun y : ℝ => 1/y) (-(1/y)^2) y := by
    have := hasDerivAt_inv h.ne'
    simp only [one_div]
    convert this using 1
    rw [inv_pow]
  have a := ((hasDerivAt_pow 16 (1/y)).comp y i).const_mul (3617/8160)
  convert a using 1
  norm_num; ring

theorem inv_limit : Tendsto (fun y : ℝ => 1/y) atTop (𝓝 0) := by
  simp only [one_div]; exact tendsto_inv_atTop_zero

theorem poly_limit {p : ℝ → ℝ} (c : Continuous p) (z : p 0 = 0) : Tendsto (fun y : ℝ => p (1/y)) atTop (𝓝 0) := by
  have := (c.tendsto 0).comp inv_limit
  rwa [z] at this

theorem gap_limit : Tendsto (fun y => digamma y - (log y - asym (1/y))) atTop (𝓝 0) := by
  have a : Tendsto (fun y => digamma y - log y) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ inv_limit
    filter_upwards [eventually_gt_atTop 0] with y hy
    have b := digamma_bounds hy
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [show 0 ≤ 1/y by positivity]
  have b := poly_limit (p := asym) (by unfold asym; fun_prop) (by norm_num [asym])
  have := a.add b
  rw [add_zero] at this
  exact this.congr fun y => by ring

/-- A function with a derivative of one sign that vanishes at infinity. -/
theorem of_limit {g g' : ℝ → ℝ} (d : ∀ y, 0 < y → HasDerivAt g (g' y) y) (n : ∀ y, 0 < y → g' y ≤ 0)
    (l : Tendsto g atTop (𝓝 0)) {x : ℝ} (hx : 0 < x) : 0 ≤ g x := by
  have anti : AntitoneOn g (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) (fun y hy => (d y hy).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioi]; exact fun y hy => (d y hy).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]; intro y hy; rw [(d y hy).deriv]; exact n y hy
  refine le_of_tendsto l ?_
  filter_upwards [eventually_ge_atTop x] with y hy
  exact anti hx (hx.trans_le hy) hy

/-- **The Stirling series of the digamma function.** -/
theorem digamma_near {x : ℝ} (hx : 0 < x) : |digamma x - (log x - asym (1/x))| ≤ 3617/8160*(1/x)^16 := by
  have D (y : ℝ) (hy : 0 < y) : HasDerivAt (fun y => digamma y - (log y - asym (1/y))) (trigamma y - tail (1/y)) y := by
    have := digamma_deriv hy
    rw [← trigamma_sum hy] at this
    exact this.sub (series_deriv hy)
  have B := poly_limit (p := fun w => 3617/8160*w^16) (by fun_prop) (by norm_num)
  have up := of_limit (g := fun y => 3617/8160*(1/y)^16 + (digamma y - (log y - asym (1/y))))
    (g' := fun y => -(3617/510*(1/y)^17) + (trigamma y - tail (1/y))) (fun y hy => (bound_deriv hy).add (D y hy))
    (fun y hy => by linarith [(abs_le.mp (trigamma_near hy)).2]) (by simpa using B.add gap_limit) hx
  have down := of_limit (g := fun y => 3617/8160*(1/y)^16 - (digamma y - (log y - asym (1/y))))
    (g' := fun y => -(3617/510*(1/y)^17) - (trigamma y - tail (1/y))) (fun y hy => (bound_deriv hy).sub (D y hy))
    (fun y hy => by linarith [(abs_le.mp (trigamma_near hy)).1]) (by simpa using B.sub gap_limit) hx
  rw [abs_le]
  constructor <;> linarith

theorem digamma_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : digamma x ≤ digamma y := by
  have m : MonotoneOn digamma (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) (fun y hy => (digamma_deriv hy).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioi]; exact fun y hy => (digamma_deriv hy).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]; intro y hy
      change 0 ≤ trigamma y
      exact le_trans (by positivity) (trigamma_pos hy)
  exact m hx (hx.trans_le h) h

theorem digamma_shift {y : ℝ} (h : 0 < y) (n : ℕ) :
    digamma y = digamma (y+n) - ∑ j ∈ Finset.range n, 1/(y+j) := by
  rw [digamma_add_nat h]; ring

/-! The reflection formula. -/

/-- `π*cot (π*r)`. -/
noncomputable def turn (r : ℝ) : ℝ := π*(cos (π*r)/sin (π*r))

theorem not_int {r : ℝ} (r0 : 0 < r) (r1 : r < 1) (n : ℤ) : r ≠ n := by
  intro e
  rw [e] at r0 r1
  have a : (0:ℤ) < n := by exact_mod_cast r0
  have b : n < 1 := by exact_mod_cast r1
  omega

theorem turn_eq {r : ℝ} (r0 : 0 < r) (r1 : r < 1) :
    turn r = 1/r - 1/(1-r) + digamma (2-r) - digamma (1+r) := by
  have h := digamma_reflect (not_int r0 r1)
  have a := digamma_add_one (not_pole r0)
  have b := digamma_add_one (not_pole (show 0 < 1-r by linarith))
  rw [show 1-r+1 = 2-r by ring] at b
  rw [add_comm r 1] at a
  unfold turn
  linarith

theorem turn_add (r : ℝ) (m : ℕ) : turn (m+r) = turn r := by
  unfold turn
  rw [show π*(m+r) = π*r + m*π by ring, cos_add_nat_mul_pi, sin_add_nat_mul_pi,
    mul_div_mul_left _ _ (pow_ne_zero m (by norm_num))]

/-- **The digamma function below 0.** -/
theorem digamma_left {a : ℝ} (h : ∀ n : ℤ, a ≠ n) : digamma (-a) = digamma (1+a) + turn a := by
  have n (n : ℤ) : -a ≠ n := fun e => h (-n) (by push_cast; linarith)
  rw [digamma_reflect n, show 1 - -a = 1+a by ring]
  unfold turn
  rw [show π* -a = -(π*a) by ring, cos_neg, sin_neg, div_neg]
  ring

/-- Between 0 and 1 one value is enough. -/
theorem digamma_first {a : ℝ} (a0 : 0 < a) (a1 : a < 1) : digamma (-a) = 1/a - 1/(1-a) + digamma (2-a) := by
  rw [digamma_left (not_int a0 a1), turn_eq a0 a1]; ring

end AsIfReal.Digamma
