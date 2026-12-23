import AsIfReal.BesselI
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
The modified Bessel functions of the second kind on real numbers: the integral, the differential equation, the limits at
zero and at infinity, and error bounds for approximate solutions from infinity down. Nothing here depends on the C code.
-/

namespace AsIfReal
open Real Set Filter Topology MeasureTheory

/-- The modified Bessel function of the second kind of order `n`, for `x > 0`: `∫_0^∞ e^(-x*cosh t)*cosh (n*t) dt`. -/
noncomputable def besselK (n : ℕ) (x : ℝ) : ℝ := ∫ t in Ioi (0:ℝ), exp (-x*cosh t)*cosh (n*t)

namespace BesselK

/-! ### Integrals with the weight `e^(-x*cosh t)` -/

noncomputable def J (g : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in Ioi (0:ℝ), exp (-x*cosh t)*g t

/-- Continuous functions that grow at most like `e^(m*t)`. -/
structure Tame (g : ℝ → ℝ) (A m : ℝ) : Prop where
  cont : Continuous g
  le : ∀ t, 0 ≤ t → |g t| ≤ A*exp (m*t)

theorem cosh_ge {t : ℝ} (h : 0 ≤ t) : 1 + t^2/2 ≤ cosh t := by
  have a : t/2 ≤ sinh (t/2) := self_le_sinh_iff.mpr (by linarith)
  have b := cosh_two_mul (t/2)
  rw [cosh_sq, show 2*(t/2) = t by ring] at b
  nlinarith

theorem cosh_le {t : ℝ} (h : 0 ≤ t) : cosh t ≤ exp t := by
  rw [cosh_eq]; have : exp (-t) ≤ exp t := exp_le_exp.mpr (by linarith)
  linarith

theorem Tame.one : Tame (fun _ => 1) 1 0 := ⟨continuous_const, fun t _ => by simp⟩
theorem Tame.cosh_mul {g : ℝ → ℝ} {A m : ℝ} (h : Tame g A m) : Tame (fun t => cosh t*g t) A (m+1) :=
  ⟨continuous_cosh.mul h.cont, fun t ht => by
    rw [abs_mul, abs_of_pos (cosh_pos t), show (m+1)*t = t + m*t by ring, exp_add]
    calc _ ≤ exp t*(A*exp (m*t)) := mul_le_mul (cosh_le ht) (h.le t ht) (abs_nonneg _) (exp_pos _).le
      _ = _ := by ring⟩
theorem Tame.cosh : Tame cosh 1 1 := ⟨continuous_cosh, fun t ht => by
  rw [abs_of_pos (cosh_pos t), one_mul, one_mul]; exact cosh_le ht⟩

theorem Tame.nonneg {g : ℝ → ℝ} {A m : ℝ} (h : Tame g A m) : 0 ≤ A := by
  have := (abs_nonneg _).trans (h.le 0 le_rfl); simpa using this

theorem weight_le {a x m t : ℝ} (ha : 0 < a) (h : a ≤ x) (ht : 0 ≤ t) :
    exp (-x*Real.cosh t)*exp (m*t) ≤ exp ((m+1)^2/(2*a))*exp (-t) := by
  rw [← exp_add, ← exp_add, exp_le_exp]
  have c := cosh_ge ht
  have : (m+1)*t ≤ (m+1)^2/(2*a) + a*(t^2/2) := by
    have e : (m+1)^2/(2*a) + a*(t^2/2) - (m+1)*t = (m+1-a*t)^2/(2*a) := by field_simp; ring
    have : 0 ≤ (m+1-a*t)^2/(2*a) := by positivity
    linarith
  have : a*(t^2/2) ≤ x*Real.cosh t := by
    calc _ ≤ a*Real.cosh t := by gcongr; linarith
      _ ≤ _ := by gcongr
  linarith

theorem Tame.bound {g : ℝ → ℝ} {A m : ℝ} (h : Tame g A m) {a x t : ℝ} (ha : 0 < a) (hx : a ≤ x) (ht : 0 ≤ t) :
    ‖exp (-x*Real.cosh t)*g t‖ ≤ A*exp ((m+1)^2/(2*a))*exp (-t) := by
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  calc _ ≤ exp (-x*Real.cosh t)*(A*exp (m*t)) := mul_le_mul_of_nonneg_left (h.le t ht) (exp_pos _).le
    _ = A*(exp (-x*Real.cosh t)*exp (m*t)) := by ring
    _ ≤ A*(exp ((m+1)^2/(2*a))*exp (-t)) := mul_le_mul_of_nonneg_left (weight_le ha hx ht) h.nonneg
    _ = _ := by ring

theorem Tame.cont' {g : ℝ → ℝ} {A m : ℝ} (h : Tame g A m) (x : ℝ) : Continuous fun t => exp (-x*Real.cosh t)*g t :=
  (continuous_exp.comp (continuous_const.mul continuous_cosh)).mul h.cont

theorem majorant (C : ℝ) : IntegrableOn (fun t : ℝ => C*exp (-t)) (Ioi 0) := (integrableOn_exp_neg_Ioi 0).const_mul C

theorem Tame.integrable {g : ℝ → ℝ} {A m : ℝ} (h : Tame g A m) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t => exp (-x*Real.cosh t)*g t) (Ioi 0) :=
  Integrable.mono' (majorant _) (h.cont' x).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun _ ht => h.bound hx le_rfl (le_of_lt ht)))

theorem hasDerivAt_J {g : ℝ → ℝ} {A m : ℝ} (h : Tame g A m) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (J g) (-J (fun t => Real.cosh t*g t) x) x := by
  have h' := h.cosh_mul
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi (0:ℝ))) (x₀ := x)
    (F := fun x t => exp (-x*Real.cosh t)*g t) (F' := fun x t => -(exp (-x*Real.cosh t)*(Real.cosh t*g t)))
    (s := Ioi (x/2)) (Ioi_mem_nhds (by linarith)) (.of_forall fun y => (h.cont' y).aestronglyMeasurable)
    (h.integrable hx) (h'.cont' x).neg.aestronglyMeasurable
    (bound := fun t => A*exp ((m+1+1)^2/(2*(x/2)))*exp (-t))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht y hy => by
      rw [norm_neg]; exact h'.bound (by linarith) (le_of_lt hy) (le_of_lt ht)))
    (majorant _) (.of_forall fun t y _ => by
      have : HasDerivAt (fun y => exp (-y*Real.cosh t)*g t) (exp (-y*Real.cosh t)*(-1*Real.cosh t)*g t) y :=
        ((((hasDerivAt_id y).neg).mul_const (Real.cosh t)).exp).mul_const (g t)
      exact this.congr_deriv (by ring))).2
  refine this.congr_deriv ?_
  rw [integral_neg]; rfl

theorem J_mono {f g : ℝ → ℝ} {A m B k : ℝ} (hf : Tame f A m) (hg : Tame g B k) {x : ℝ} (hx : 0 < x)
    (h : ∀ t, 0 < t → f t ≤ g t) : J f x ≤ J g x :=
  setIntegral_mono_on (hf.integrable hx) (hg.integrable hx) measurableSet_Ioi fun t ht =>
    mul_le_mul_of_nonneg_left (h t ht) (exp_pos _).le

/-- `∫ (e^(-x*cosh t)*sinh t)' = 0`. -/
theorem parts {x : ℝ} (hx : 0 < x) : J Real.cosh x = x*J (fun t => sinh t^2) x := by
  have t2 : Tame (fun t => sinh t^2) 1 2 := ⟨continuous_sinh.pow 2, fun t ht => by
    rw [abs_of_nonneg (sq_nonneg _), one_mul, show 2*t = t+t by ring, exp_add, ← sq]
    have := cosh_le ht
    have := sinh_lt_cosh t
    have : 0 ≤ sinh t := sinh_nonneg_iff.mpr ht
    gcongr; linarith⟩
  have ts : Tame sinh 1 1 := ⟨continuous_sinh, fun t ht => by
    rw [abs_of_nonneg (sinh_nonneg_iff.mpr ht), one_mul, one_mul]
    linarith [cosh_le ht, sinh_lt_cosh t]⟩
  have lim : Tendsto (fun t => exp (-x*Real.cosh t)*sinh t) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun t ht => ts.bound hx le_rfl ht) ?_
    have : Tendsto (fun t : ℝ => 1*exp ((1+1)^2/(2*x))*exp (-t)) atTop (𝓝 (1*exp ((1+1)^2/(2*x))*0)) :=
      tendsto_exp_neg_atTop_nhds_zero.const_mul _
    rwa [mul_zero] at this
  have i1 := Tame.cosh.integrable hx
  have i2 := (t2.integrable hx).const_mul x
  have key := integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun t => exp (-x*Real.cosh t)*sinh t)
    (f' := fun t => exp (-x*Real.cosh t)*Real.cosh t - x*(exp (-x*Real.cosh t)*sinh t^2)) (a := 0) (fun t _ => by
      have : HasDerivAt (fun t => exp (-x*Real.cosh t)*sinh t)
          (exp (-x*Real.cosh t)*(-x*sinh t)*sinh t + exp (-x*Real.cosh t)*Real.cosh t) t :=
        (((hasDerivAt_cosh t).const_mul (-x)).exp).mul (hasDerivAt_sinh t)
      exact this.congr_deriv (by ring)) (i1.sub i2) lim
  rw [integral_sub i1 i2, integral_const_mul, sinh_zero, mul_zero, sub_zero] at key
  unfold J; linarith

/-! ### The functions -/

theorem K0_eq : besselK 0 = J fun _ => 1 := by
  funext x; unfold besselK J; simp
theorem K1_eq : besselK 1 = J Real.cosh := by
  funext x; unfold besselK J; simp

theorem hasDerivAt_K0 {x : ℝ} (hx : 0 < x) : HasDerivAt (besselK 0) (-besselK 1 x) x := by
  rw [K0_eq, K1_eq]
  have := hasDerivAt_J Tame.one hx
  simpa using this

theorem hasDerivAt_K1 {x : ℝ} (hx : 0 < x) : HasDerivAt (besselK 1) (-besselK 0 x - besselK 1 x/x) x := by
  rw [K0_eq, K1_eq]
  refine (hasDerivAt_J Tame.cosh hx).congr_deriv ?_
  have p := parts hx
  have i1 := Tame.one.integrable hx
  have i2 := Tame.cosh.cosh_mul.integrable hx
  have e : J (fun t => Real.cosh t*Real.cosh t) x - J (fun _ => 1) x = J (fun t => sinh t^2) x := by
    unfold J
    rw [← integral_sub i2 i1]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    dsimp only
    rw [← sq, cosh_sq]; ring
  rw [p, mul_div_cancel_left₀ _ hx.ne', ← e]; ring

theorem J_pos {g : ℝ → ℝ} {A m : ℝ} (h : Tame g A m) (pos : ∀ t, 0 < g t) {x : ℝ} (hx : 0 < x) : 0 < J g x := by
  unfold J
  rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun t => (mul_pos (exp_pos _) (pos t)).le) (h.integrable hx)]
  have : Function.support (fun t => exp (-x*Real.cosh t)*g t) = univ := by
    ext t; simp [(pos t).ne']
  rw [this, univ_inter]; simp

theorem K0_pos {x : ℝ} (hx : 0 < x) : 0 < besselK 0 x := by rw [K0_eq]; exact J_pos Tame.one (fun _ => one_pos) hx
theorem K1_pos {x : ℝ} (hx : 0 < x) : 0 < besselK 1 x := by rw [K1_eq]; exact J_pos Tame.cosh cosh_pos hx

theorem K0_le_K1 {x : ℝ} (hx : 0 < x) : besselK 0 x ≤ besselK 1 x := by
  rw [K0_eq, K1_eq]; exact J_mono Tame.one Tame.cosh hx fun t _ => one_le_cosh t

/-- `x*K_1 x` is between `e^(-x)` and `e^(-x)+x`. -/
theorem K1_near {x : ℝ} (hx : 0 < x) : exp (-x)/x ≤ besselK 1 x ∧ besselK 1 x ≤ exp (-x)/x + 1 := by
  have ts : Tame sinh 1 1 := ⟨continuous_sinh, fun t ht => by
    rw [abs_of_nonneg (sinh_nonneg_iff.mpr ht), one_mul, one_mul]
    linarith [cosh_le ht, sinh_lt_cosh t]⟩
  have te : Tame (fun t => exp (-t)) 1 0 := ⟨continuous_exp.comp continuous_neg, fun t ht => by
    rw [abs_of_pos (exp_pos _), zero_mul, exp_zero, mul_one]; exact exp_le_one_iff.mpr (by linarith)⟩
  have lim : Tendsto (fun t => -(1/x)*exp (-x*Real.cosh t)) atTop (𝓝 0) := by
    have : Tendsto (fun t => exp (-x*Real.cosh t)*1) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun t ht => Tame.one.bound hx le_rfl ht) ?_
      have : Tendsto (fun t : ℝ => 1*exp ((0+1)^2/(2*x))*exp (-t)) atTop (𝓝 (1*exp ((0+1)^2/(2*x))*0)) :=
        tendsto_exp_neg_atTop_nhds_zero.const_mul _
      rwa [mul_zero] at this
    have := this.const_mul (-(1/x))
    simpa using this
  have s : J sinh x = exp (-x)/x := by
    have := integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun t => -(1/x)*exp (-x*Real.cosh t))
      (f' := fun t => exp (-x*Real.cosh t)*sinh t) (a := 0) (fun t _ => by
        have : HasDerivAt (fun t => -(1/x)*exp (-x*Real.cosh t)) (-(1/x)*(exp (-x*Real.cosh t)*(-x*sinh t))) t :=
          (((hasDerivAt_cosh t).const_mul (-x)).exp).const_mul _
        exact this.congr_deriv (by field_simp)) (ts.integrable hx) lim
    unfold J
    rw [this, cosh_zero]; ring_nf
  have c : J Real.cosh x = J sinh x + J (fun t => exp (-t)) x := by
    unfold J
    rw [← integral_add (ts.integrable hx) (te.integrable hx)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [← cosh_sub_sinh]; ring
  have p := J_pos te (fun _ => exp_pos _) hx
  have q : J (fun t => exp (-t)) x ≤ 1 := by
    unfold J
    rw [← integral_exp_neg_Ioi_zero]
    refine setIntegral_mono_on (te.integrable hx) (integrableOn_exp_neg_Ioi 0) measurableSet_Ioi fun t _ => ?_
    exact mul_le_of_le_one_left (exp_pos _).le (exp_le_one_iff.mpr (by nlinarith [cosh_pos t]))
  rw [K1_eq, c, s]
  constructor <;> linarith

end BesselK
end AsIfReal
