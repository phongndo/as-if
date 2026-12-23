import AsIfReal.BesselK
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
`√x*e^x*K_n x` for large `x`: its limit `√(π/2)`, and error bounds for approximate solutions of its differential equation
from infinity down.
-/

namespace AsIfReal
open Real Set Filter Topology MeasureTheory

namespace BesselK

/-! ### The limit -/

theorem scaled_eq {x : ℝ} (hx : 0 < x) (g : ℝ → ℝ) :
    √x*(exp x*J g x) = ∫ r in Ioi (0:ℝ), exp (-(x*(Real.cosh (r/√x) - 1)))*g (r/√x) := by
  have s := sqrt_pos.mpr hx
  have := integral_comp_mul_left_Ioi (fun t => exp (-(x*(Real.cosh t - 1)))*g t) 0 (b := (√x)⁻¹) (by positivity)
  rw [mul_zero, inv_inv, smul_eq_mul] at this
  have e : exp x*J g x = ∫ t in Ioi (0:ℝ), exp (-(x*(Real.cosh t - 1)))*g t := by
    unfold J
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [← mul_assoc, ← exp_add]; ring_nf
  rw [e, ← this]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [show (√x)⁻¹*t = t/√x by ring]

theorem bracket {x r : ℝ} (hx : 0 < x) (hr : 0 ≤ r) :
    r^2/2 ≤ x*(Real.cosh (r/√x) - 1) ∧ x*(Real.cosh (r/√x) - 1) ≤ r^2/2*exp (r^2/2/x) := by
  have s := sqrt_pos.mpr hx
  have e : (r/√x)^2/2 = r^2/2/x := by rw [div_pow, sq_sqrt hx.le]; ring
  have a := cosh_ge (t := r/√x) (by positivity)
  have b := cosh_le_exp_half_sq (r/√x)
  rw [e] at a b
  have c : exp (r^2/2/x) - 1 ≤ r^2/2/x*exp (r^2/2/x) := by
    have h := add_one_le_exp (-(r^2/2/x))
    have p := exp_pos (r^2/2/x)
    have q : exp (r^2/2/x)*exp (-(r^2/2/x)) = 1 := by rw [← exp_add]; simp
    nlinarith
  constructor
  · calc r^2/2 = x*(r^2/2/x) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hx.le
  · calc _ ≤ x*(r^2/2/x*exp (r^2/2/x)) := mul_le_mul_of_nonneg_left (by linarith) hx.le
      _ = _ := by field_simp

theorem tendsto_J {g : ℝ → ℝ} {A m : ℝ} (h : Tame g A m) (m0 : 0 ≤ m) (g0 : g 0 = 1) :
    Tendsto (fun x => √x*(exp x*J g x)) atTop (𝓝 √(π/2)) := by
  have lim : ∫ r in Ioi (0:ℝ), exp (-(1/2)*r^2) = √(π/2) := by
    rw [integral_gaussian_Ioi, show π/(1/2) = π/2*2^2 by ring, sqrt_mul (by positivity), sqrt_sq (by norm_num)]; ring
  rw [← lim]
  have key := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi (0:ℝ))) (l := atTop)
    (F := fun x r => exp (-(x*(Real.cosh (r/√x) - 1)))*g (r/√x)) (f := fun r => exp (-(1/2)*r^2))
    (fun r => A*exp ((m+1)^2/2)*exp (-r))
    (.of_forall fun x => (((continuous_const.mul ((continuous_cosh.comp (continuous_id.div_const _)).sub
      continuous_const)).neg.rexp).mul (h.cont.comp (continuous_id.div_const _))).aestronglyMeasurable)
    ((eventually_ge_atTop 1).mono fun x hx => (ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun r hr => by
      have r0 : 0 ≤ r := le_of_lt hr
      have x0 : 0 < x := by linarith
      have s1 : 1 ≤ √x := one_le_sqrt.mpr hx
      have le : r/√x ≤ r := div_le_self r0 s1
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      have b := h.le (r/√x) (by positivity)
      calc _ ≤ exp (-(r^2/2))*(A*exp (m*r)) := by
            refine mul_le_mul (exp_le_exp.mpr (neg_le_neg (bracket x0 r0).1)) (b.trans ?_) (abs_nonneg _) (exp_pos _).le
            exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left le m0)) h.nonneg
        _ = A*exp (-(r^2/2) + m*r) := by rw [exp_add]; ring
        _ ≤ A*exp ((m+1)^2/2 + -r) := by
            refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) h.nonneg
            nlinarith [sq_nonneg (m+1-r)]
        _ = _ := by rw [exp_add]; ring))
    (majorant _) ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun r hr => by
      have r0 : 0 ≤ r := le_of_lt hr
      have z : Tendsto (fun x : ℝ => r/√x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
      have a : Tendsto (fun x : ℝ => x*(Real.cosh (r/√x) - 1)) atTop (𝓝 (r^2/2)) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => r^2/2) (h := fun x => r^2/2*exp (r^2/2/x))
          tendsto_const_nhds ?_ ((eventually_gt_atTop 0).mono fun x hx => (bracket hx r0).1)
          ((eventually_gt_atTop 0).mono fun x hx => (bracket hx r0).2)
        have : Tendsto (fun x : ℝ => r^2/2/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
        have := ((continuous_exp.tendsto 0).comp this).const_mul (r^2/2)
        simpa using this
      have b := (h.cont.tendsto 0).comp z
      rw [g0] at b
      have := ((continuous_exp.tendsto _).comp a.neg).mul b
      have e : exp (-(r^2/2)) = exp (-(1/2)*r^2) := by ring_nf
      rw [mul_one, e] at this
      exact this))
  exact key.congr' ((eventually_gt_atTop 0).mono fun x hx => (scaled_eq hx g).symm)

/-- `√x*e^x*K_n x`. -/
noncomputable def U (n : ℕ) (x : ℝ) : ℝ := √x*exp (-(-1*x))*besselK n x
/-- The derivative of `U`. -/
noncomputable def U' (n : ℕ) (x : ℝ) : ℝ :=
  √x*exp (-(-1*x))*(cond (n == 0) (-besselK 1 x) (-besselK 0 x - besselK 1 x/x) + (1/(2*x) - -1)*besselK n x)

theorem tendsto_U0 : Tendsto (U 0) atTop (𝓝 √(π/2)) := by
  refine (tendsto_J Tame.one le_rfl rfl).congr fun x => ?_
  unfold U; rw [K0_eq]; ring_nf
theorem tendsto_U1 : Tendsto (U 1) atTop (𝓝 √(π/2)) := by
  refine (tendsto_J Tame.cosh zero_le_one cosh_zero).congr fun x => ?_
  unfold U; rw [K1_eq]; ring_nf

theorem hasDerivAt_U (n : ℕ) (n1 : n ≤ 1) {x : ℝ} (hx : 0 < x) : HasDerivAt (U n) (U' n x) x ∧
    HasDerivAt (U' n) (2*U' n x - (1/4-(n:ℝ)^2)/x^2*U n x) x := by
  have a := hasDerivAt_K0 hx
  have b := hasDerivAt_K1 hx
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · have h : HasDerivAt (fun x => -besselK 1 x) ((1+(0:ℝ)^2/x^2)*besselK 0 x - -besselK 1 x/x) x :=
      b.neg.congr_deriv (by field_simp; ring)
    have := BesselI.liouville (σ := -1) hx (by norm_num) a h
    refine ⟨this.1, this.2.congr_deriv ?_⟩
    simp only [U, U', beq_self_eq_true, Bool.cond_true]; push_cast; ring
  · have h : HasDerivAt (fun x => -besselK 0 x - besselK 1 x/x) ((1+(1:ℝ)^2/x^2)*besselK 1 x - (-besselK 0 x - besselK 1 x/x)/x) x :=
      (a.neg.sub (b.div (hasDerivAt_id x) hx.ne')).congr_deriv (by simp only [id]; field_simp; ring)
    have := BesselI.liouville (σ := -1) hx (by norm_num) b h
    refine ⟨this.1, this.2.congr_deriv ?_⟩
    simp only [U, U', Nat.reduceBEq, Bool.cond_false]; push_cast; ring

theorem tendsto_U (n : ℕ) (n1 : n ≤ 1) : Tendsto (U n) atTop (𝓝 √(π/2)) ∧ Tendsto (U' n) atTop (𝓝 0) := by
  have z : Tendsto (fun x : ℝ => 1/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · refine ⟨tendsto_U0, ?_⟩
    have := (tendsto_U1.neg).add (((z.const_mul (1/2)).add_const 1).mul tendsto_U0)
    simp only [mul_zero, zero_add, one_mul, neg_add_cancel] at this
    refine this.congr' ((eventually_gt_atTop 0).mono fun x hx => ?_)
    simp only [U, U', beq_self_eq_true, Bool.cond_true]; field_simp; ring
  · refine ⟨tendsto_U1, ?_⟩
    have := ((tendsto_U0.neg).sub (z.mul tendsto_U1)).add (((z.const_mul (1/2)).add_const 1).mul tendsto_U1)
    simp only [mul_zero, zero_mul, zero_add, one_mul, sub_zero, neg_add_cancel] at this
    refine this.congr' ((eventually_gt_atTop 0).mono fun x hx => ?_)
    simp only [U, U', Nat.reduceBEq, Bool.cond_false]; field_simp; ring

/-! ### From above -/

/-- An approximate solution of `u'' - 2u' + κu/x² = 0`, from `b` down. The residual is at most `ρ/x²`. -/
theorem liouville_down {d d' : ℝ → ℝ} {r : ℝ → ℝ} {a b κ β ρ : ℝ} (ha : 0 < a) (hβ : |κ| ≤ 2*β) (ρ0 : 0 ≤ ρ)
    (hd : ∀ x ∈ Icc a b, HasDerivAt d (d' x) x)
    (hd' : ∀ x ∈ Icc a b, HasDerivAt d' (2*d' x - κ/x^2*d x + r x/x^2) x) (hr : ∀ x ∈ Icc a b, |r x| ≤ ρ)
    {x : ℝ} (hx : x ∈ Icc a b) :
    |d x| ≤ exp (β*(1/x-1/b))*((|2*d b - d' b| + |d' b|) + 2*ρ*(1/x-1/b)) ∧
      |d' x| ≤ exp (β*(1/x-1/b))*((|2*d b - d' b| + |d' b|) + 2*ρ*(1/x-1/b)) := by
  have β0 : 0 ≤ β := by linarith [abs_nonneg κ]
  have m : ∀ {y}, y ∈ Icc (-b) (-a) → -y ∈ Icc a b := fun hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have n0 : ∀ {y}, y ∈ Icc (-b) (-a) → y ≠ 0 := fun hy => by have := hy.2; intro h; subst h; linarith
  have e := BesselI.energy (V := fun y => (2*d (-y) - d' (-y))^2 + (d' (-y))^2)
    (V' := fun y => -(2*(2*d (-y) - d' (-y))*(2*d' (-y) - (2*d' (-y) - κ/y^2*d (-y) + r (-y)/y^2)) +
      2*d' (-y)*(2*d' (-y) - κ/y^2*d (-y) + r (-y)/y^2))) (G := fun y => -(1/y)) (g := fun y => 1/y^2) (β := β) (ρ := 2*ρ)
    (a := -b) (b := -a)
    (fun y hy => ?_) (fun y hy => ?_) (fun y _ => by positivity) (fun y _ => by positivity) β0 (by positivity) (fun y hy => ?_)
    (x := -x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · simp only [neg_neg] at e
    have h2 := abs_le_sqrt (x := d' x) (y := (2*d x - d' x)^2 + (d' x)^2) (by nlinarith [sq_nonneg (2*d x - d' x)])
    have l : |2*d x| ≤ 2*√((2*d x - d' x)^2 + (d' x)^2) := by
      have h1 := abs_le_sqrt (x := 2*d x - d' x) (y := (2*d x - d' x)^2 + (d' x)^2) (by nlinarith [sq_nonneg (d' x)])
      have h3 := abs_add_le (2*d x - d' x) (d' x)
      rw [sub_add_cancel] at h3
      linarith
    have m : √((2*d b - d' b)^2 + (d' b)^2) ≤ |2*d b - d' b| + |d' b| := by
      rw [sqrt_le_left (by positivity)]
      nlinarith [sq_abs (2*d b - d' b), sq_abs (d' b), mul_nonneg (abs_nonneg (2*d b - d' b)) (abs_nonneg (d' b))]
    rw [abs_mul, abs_of_pos (two_pos : (0:ℝ) < 2)] at l
    have k : -(1/(-x)) - -(1/(-b)) = 1/x-1/b := by rw [div_neg, div_neg]; ring
    rw [k] at e
    have g := e.trans (mul_le_mul_of_nonneg_left (add_le_add m le_rfl) (exp_pos (β*(1/x-1/b))).le)
    exact ⟨by linarith, h2.trans g⟩
  · have a1 := (hd _ (m hy)).comp y (hasDerivAt_neg y)
    have a2 := (hd' _ (m hy)).comp y (hasDerivAt_neg y)
    have h : HasDerivAt (fun y => (2*d (-y) - d' (-y))^2 + (d' (-y))^2)
        ((2:ℕ)*(2*d (-y) - d' (-y))^(2-1)*(2*(d' (-y)*(-1)) - (2*d' (-y) - κ/(-y)^2*d (-y) + r (-y)/(-y)^2)*(-1)) +
          (2:ℕ)*(d' (-y))^(2-1)*((2*d' (-y) - κ/(-y)^2*d (-y) + r (-y)/(-y)^2)*(-1))) y :=
      (((a1.const_mul 2).sub a2).pow 2).add (a2.pow 2)
    refine h.congr_deriv ?_
    rw [neg_sq]; push_cast; ring
  · have := ((hasDerivAt_const y (1:ℝ)).div (hasDerivAt_id y) (n0 hy)).neg
    exact this.congr_deriv (by simp only [id]; field_simp; ring)
  · have y0 := n0 hy
    have y2 : 0 < y^2 := by positivity
    generalize hs : 2*d (-y) - d' (-y) = s
    generalize ht : d' (-y) = t
    have dy : d (-y) = (s+t)/2 := by rw [← hs, ← ht]; ring
    rw [dy]
    have S := sq_sqrt (show 0 ≤ s^2+t^2 by positivity)
    have S0 := sqrt_nonneg (s^2+t^2)
    have c1 : (s-t)*r (-y) ≤ 2*ρ*√(s^2+t^2) := by
      have h1 : |s-t| ≤ 2*√(s^2+t^2) := by
        have := abs_le_sqrt (x := s) (y := s^2+t^2) (by nlinarith [sq_nonneg t])
        have := abs_le_sqrt (x := t) (y := s^2+t^2) (by nlinarith [sq_nonneg s])
        linarith [abs_sub s t]
      have := mul_le_mul h1 (hr _ (m hy)) (abs_nonneg _) (by positivity)
      rw [← abs_mul] at this
      linarith [le_abs_self ((s-t)*r (-y))]
    have c2 : -(κ*(s^2-t^2)) ≤ 2*β*(s^2+t^2) := by
      have : |κ*(s^2-t^2)| ≤ 2*β*(s^2+t^2) := by
        rw [abs_mul]
        exact mul_le_mul hβ (abs_le.mpr ⟨by nlinarith [sq_nonneg s], by nlinarith [sq_nonneg t]⟩) (abs_nonneg _) (by positivity)
      linarith [neg_abs_le (κ*(s^2-t^2))]
    have e1 : -(2*s*(2*t - (2*t - κ/y^2*((s+t)/2) + r (-y)/y^2)) + 2*t*(2*t - κ/y^2*((s+t)/2) + r (-y)/y^2)) =
        (-(κ*(s^2-t^2)) + 2*((s-t)*r (-y)))/y^2 - 4*t^2 := by field_simp; ring
    rw [e1, show 2*(1/y^2)*(β*(s^2+t^2) + 2*ρ*√(s^2+t^2)) = (2*β*(s^2+t^2) + 4*ρ*√(s^2+t^2))/y^2 by field_simp; ring]
    have := div_le_div_of_nonneg_right (show -(κ*(s^2-t^2)) + 2*((s-t)*r (-y)) ≤ 2*β*(s^2+t^2) + 4*ρ*√(s^2+t^2) by linarith)
      y2.le
    nlinarith [sq_nonneg t]

/-- The same from infinity, where the error and its derivative vanish. -/
theorem liouville_top {d d' : ℝ → ℝ} {r : ℝ → ℝ} {a κ β ρ : ℝ} (ha : 0 < a) (hβ : |κ| ≤ 2*β) (ρ0 : 0 ≤ ρ)
    (hd : ∀ x ∈ Ici a, HasDerivAt d (d' x) x)
    (hd' : ∀ x ∈ Ici a, HasDerivAt d' (2*d' x - κ/x^2*d x + r x/x^2) x) (hr : ∀ x ∈ Ici a, |r x| ≤ ρ)
    (l : Tendsto d atTop (𝓝 0)) (l' : Tendsto d' atTop (𝓝 0)) {x : ℝ} (hx : a ≤ x) :
    |d x| ≤ exp (β/x)*(2*ρ/x) ∧ |d' x| ≤ exp (β/x)*(2*ρ/x) := by
  have z : Tendsto (fun b : ℝ => 1/x-1/b) atTop (𝓝 (1/x-0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
  have s : Tendsto (fun b => |2*d b - d' b| + |d' b|) atTop (𝓝 (|2*0-0| + |0|)) :=
    ((l.const_mul 2).sub l').abs.add l'.abs
  have t := (((continuous_exp.tendsto _).comp (z.const_mul β))).mul (s.add (z.const_mul (2*ρ)))
  have e : exp (β*(1/x-0))*((|2*0-0| + |0|) + 2*ρ*(1/x-0)) = exp (β/x)*(2*ρ/x) := by
    simp only [mul_zero, sub_zero, abs_zero, add_zero, zero_add]; ring_nf
  rw [e] at t
  have k (b : ℝ) (hb : x ≤ b) := liouville_down (b := b) ha hβ ρ0 (fun y hy => hd y hy.1) (fun y hy => hd' y hy.1)
    (fun y hy => hr y hy.1) ⟨hx, hb⟩
  exact ⟨ge_of_tendsto t ((eventually_ge_atTop x).mono fun b hb => (k b hb).1),
    ge_of_tendsto t ((eventually_ge_atTop x).mono fun b hb => (k b hb).2)⟩

end BesselK
end AsIfReal
