import AsIfReal.DigammaSeries
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! The logarithm of the gamma function: the Stirling series with its error, the recurrence, and the reflection. -/

namespace AsIfReal.Lgamma
open Real Filter Topology Set AsIfReal.Stirling AsIfReal.Digamma

/-- `log |Γ x|`. -/
noncomputable def lgam (x : ℝ) : ℝ := log |Gamma x|

theorem lgam_eq (x : ℝ) : lgam x = log (Gamma x) := log_abs _

/-- The Stirling series after the logarithms, in `w = 1/y`. -/
noncomputable def ser (w : ℝ) : ℝ := w/12 - w^3/360 + w^5/1260 - w^7/1680 + w^9/1188 - 691*w^11/360360 + w^13/156

/-- The Stirling approximation. -/
noncomputable def approx (y : ℝ) : ℝ := (y - 1/2)*log y - y + log (2*π)/2 + ser (1/y)

theorem ser_deriv (w : ℝ) : HasDerivAt ser
    (1/12 - w^2/120 + w^4/252 - w^6/240 + w^8/132 - 691*w^10/32760 + w^12/12) w := by
  have p (n : ℕ) (c : ℝ) : HasDerivAt (fun w : ℝ => c*w^n) (c*(n*w^(n-1))) w := (hasDerivAt_pow n w).const_mul c
  have h := ((((((p 1 (1/12)).add (p 3 (-1/360))).add (p 5 (1/1260))).add (p 7 (-1/1680))).add (p 9 (1/1188))).add
    (p 11 (-691/360360))).add (p 13 (1/156))
  convert h using 1
  · funext w; simp only [ser, Pi.add_apply]; ring
  · norm_num; ring

theorem inv_deriv {y : ℝ} (h : 0 < y) : HasDerivAt (fun y : ℝ => 1/y) (-(1/y)^2) y := by
  have := hasDerivAt_inv h.ne'
  simp only [one_div]
  convert this using 1
  rw [inv_pow]

/-- The derivative of the approximation is the series of the digamma function. -/
theorem approx_deriv {y : ℝ} (h : 0 < y) : HasDerivAt approx (log y - asym (1/y)) y := by
  have a := (((hasDerivAt_id y).sub_const (1/2)).mul (hasDerivAt_log h.ne')).sub (hasDerivAt_id y)
  have b := (a.add_const (log (2*π)/2)).add ((ser_deriv (1/y)).comp y (inv_deriv h))
  refine HasDerivAt.congr_deriv (f := approx) b ?_
  unfold asym
  simp only [id]
  field_simp
  ring

theorem error_deriv {y : ℝ} (h : 0 < y) : HasDerivAt (fun y : ℝ => 3617/122400*(1/y)^15) (-(3617/8160*(1/y)^16)) y := by
  have a := ((hasDerivAt_pow 15 (1/y)).comp y (inv_deriv h)).const_mul (3617/122400)
  convert a using 1
  norm_num; ring

/-- A function that decreases and vanishes along the integers. -/
theorem of_seq {g g' : ℝ → ℝ} (d : ∀ y, 0 < y → HasDerivAt g (g' y) y) (n : ∀ y, 0 < y → g' y ≤ 0)
    (l : Tendsto (fun k : ℕ => g k) atTop (𝓝 0)) {x : ℝ} (hx : 0 < x) : 0 ≤ g x := by
  have anti : AntitoneOn g (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) (fun y hy => (d y hy).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioi]; exact fun y hy => (d y hy).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]; intro y hy; rw [(d y hy).deriv]; exact n y hy
  refine le_of_tendsto l ?_
  filter_upwards [eventually_ge_atTop ⌈x⌉₊] with k hk
  have : x ≤ k := (Nat.le_ceil x).trans (by exact_mod_cast hk)
  exact anti hx (hx.trans_le this) this

theorem ser_limit : Tendsto (fun k : ℕ => ser (1/(k:ℝ))) atTop (𝓝 0) :=
  (poly_limit (p := ser) (by unfold ser; fun_prop) (by norm_num [ser])).comp tendsto_natCast_atTop_atTop

/-- Stirling's formula gives the constant. -/
theorem gap_seq : Tendsto (fun k : ℕ => log (Gamma k) - approx k) atTop (𝓝 0) := by
  have s : Tendsto (fun k : ℕ => log (Stirling.stirlingSeq k) - log √π) atTop (𝓝 0) := by
    have := ((continuousAt_log (by positivity : √π ≠ 0)).tendsto.comp Stirling.tendsto_stirlingSeq_sqrt_pi).sub_const (log √π)
    rwa [sub_self] at this
  have t := s.sub ser_limit
  rw [sub_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  obtain ⟨n, rfl⟩ : ∃ n, k = n+1 := ⟨k-1, by omega⟩
  have k0 : (0:ℝ) < (n+1 : ℕ) := by positivity
  have f : log (((n+1).factorial : ℕ) : ℝ) = log ((n+1 : ℕ):ℝ) + log ((n.factorial : ℕ):ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul k0.ne' (by positivity)]
  have g : Gamma ((n+1 : ℕ):ℝ) = (n.factorial : ℕ) := by push_cast; exact Gamma_nat_eq_factorial n
  rw [Stirling.log_stirlingSeq_formula, f, g, log_sqrt pi_pos.le, log_mul two_ne_zero k0.ne', log_div k0.ne' (exp_pos 1).ne', log_exp]
  unfold approx
  rw [log_mul two_ne_zero pi_ne_zero]
  ring

/-- **The Stirling series of the logarithm of the gamma function.** -/
theorem stirling_near {x : ℝ} (hx : 0 < x) : |lgam x - approx x| ≤ 3617/122400*(1/x)^15 := by
  have D (y : ℝ) (hy : 0 < y) : HasDerivAt (fun y => log (Gamma y) - approx y) (digamma y - (log y - asym (1/y))) y :=
    (logGamma_deriv hy).sub (approx_deriv hy)
  have B : Tendsto (fun k : ℕ => 3617/122400*(1/(k:ℝ))^15) atTop (𝓝 0) :=
    (poly_limit (p := fun w => 3617/122400*w^15) (by fun_prop) (by norm_num)).comp tendsto_natCast_atTop_atTop
  have up := of_seq (g := fun y => 3617/122400*(1/y)^15 + (log (Gamma y) - approx y))
    (g' := fun y => -(3617/8160*(1/y)^16) + (digamma y - (log y - asym (1/y)))) (fun y hy => (error_deriv hy).add (D y hy))
    (fun y hy => by linarith [(abs_le.mp (digamma_near hy)).2]) (by simpa using B.add gap_seq) hx
  have down := of_seq (g := fun y => 3617/122400*(1/y)^15 - (log (Gamma y) - approx y))
    (g' := fun y => -(3617/8160*(1/y)^16) - (digamma y - (log y - asym (1/y)))) (fun y hy => (error_deriv hy).sub (D y hy))
    (fun y hy => by linarith [(abs_le.mp (digamma_near hy)).1]) (by simpa using B.sub gap_seq) hx
  rw [lgam_eq, abs_le]
  constructor <;> linarith

/-! ### The recurrence -/

theorem lgam_add_one {x : ℝ} (hx : 0 < x) : lgam (x+1) = log x + lgam x := by
  rw [lgam_eq, lgam_eq, Gamma_add_one hx.ne', log_mul hx.ne' (Gamma_pos_of_pos hx).ne']

theorem lgam_shift {x : ℝ} (hx : 0 < x) (n : ℕ) : lgam (x+n) = lgam x + log (∏ j ∈ Finset.range n, (x+j)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have p : 0 < ∏ j ∈ Finset.range n, (x+j) := Finset.prod_pos fun j _ => by positivity
    have q : 0 < x + n := by positivity
    rw [Nat.cast_succ, ← add_assoc, lgam_add_one q, ih, Finset.prod_range_succ, log_mul p.ne' q.ne']
    ring

theorem lgam_one : lgam 1 = 0 := by simp [lgam]
theorem lgam_two : lgam 2 = 0 := by simp [lgam]

theorem lgam_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt lgam (digamma x) x := by
  have : lgam = log ∘ Gamma := by funext y; exact lgam_eq y
  rw [this]; exact logGamma_deriv hx

/-! ### Below 0 -/

/-- `log π - log |sin (π*r)|`. -/
noncomputable def gap (r : ℝ) : ℝ := log π - log |sin (π*r)|

theorem gap_add (r : ℝ) (m : ℕ) : gap (m+r) = gap r := by
  unfold gap
  rw [show π*(m+r) = π*r + m*π by ring, sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

theorem gap_neg (r : ℝ) : gap (-r) = gap r := by unfold gap; rw [mul_neg, sin_neg, abs_neg]

theorem gap_flip (r : ℝ) : gap (1-r) = gap r := by
  unfold gap; rw [show π*(1-r) = π - π*r by ring, sin_pi_sub]

/-- **The reflection.** -/
theorem lgam_left {a : ℝ} (a0 : 0 < a) (h : ∀ n : ℤ, a ≠ n) : lgam (-a) = gap a - lgam (1+a) := by
  have g := Gamma_mul_Gamma_one_sub (-a)
  rw [show 1 - -a = 1+a by ring] at g
  have p : 0 < Gamma (1+a) := Gamma_pos_of_pos (by linarith)
  have s : sin (π*a) ≠ 0 := sin_ne h
  have g : |Gamma (-a)| = π/|sin (π*a)|/Gamma (1+a) := by
    rw [eq_div_iff p.ne', ← abs_of_pos p, ← abs_mul, g, abs_div, abs_of_pos pi_pos, mul_neg, sin_neg, abs_neg]
  unfold lgam gap
  rw [g, abs_of_pos p, log_div (by positivity) p.ne', log_div pi_ne_zero (abs_ne_zero.mpr s)]

/-- Between two integers no trigonometric function is needed. -/
theorem gap_eq {r : ℝ} (r0 : 0 < r) (r1 : r < 1) : gap r = lgam (1+r) + lgam (2-r) - log (r*(1-r)) := by
  have q : 0 < 1-r := by linarith
  have g := Gamma_mul_Gamma_one_sub r
  have p1 := Gamma_pos_of_pos r0
  have p2 := Gamma_pos_of_pos q
  have s : 0 < sin (π*r) := sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
  have a := lgam_add_one r0
  have b := lgam_add_one q
  rw [show 1-r+1 = 2-r by ring] at b
  rw [add_comm r 1] at a
  rw [a, b, lgam_eq, lgam_eq, log_mul r0.ne' q.ne']
  have := congrArg log g
  rw [log_mul p1.ne' p2.ne', log_div pi_ne_zero s.ne'] at this
  unfold gap
  rw [abs_of_pos s]
  linarith

end AsIfReal.Lgamma
