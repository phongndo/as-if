import AsIfReal.Expm1
import AsIfReal.Softsign
import AsIfReal.Pi
import AsIf.MathCore.ErffPoly
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
The error function on real numbers, and tools for the C functions that approximate it: its
derivative, its Maclaurin series with a remainder, the differential equation of `e^(x^2)*erfc x`,
bounds of integer polynomials, and the error of Horner's scheme on pairs of words.
-/

namespace AsIfReal
open Real MeasureTheory Set Filter Topology

/-- The error function. -/
noncomputable def erf (x : ℝ) : ℝ := 2/√π * ∫ t in (0:ℝ)..x, exp (-t^2)

/-- The complementary error function. `Erf.erfc_eq` gives it as an integral up to infinity. -/
noncomputable def erfc (x : ℝ) : ℝ := 1 - erf x

/-- The scaled complementary error function. -/
noncomputable def erfcx (x : ℝ) : ℝ := exp (x^2)*erfc x

namespace Erf

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-- Equations between fractions. -/
macro "fractions" : tactic => `(tactic| first | (field_simp; done) | (field_simp; ring) | ring)

/-! ### The integral -/

theorem gauss_continuous : Continuous fun t : ℝ => exp (-t^2) := by fun_prop

theorem factor_pos : 0 < 2/√π := div_pos two_pos (sqrt_pos.mpr pi_pos)

theorem hasDerivAt_erf (x : ℝ) : HasDerivAt erf (2/√π * exp (-x^2)) x :=
  (gauss_continuous.integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul (2/√π)

theorem erf_zero : erf 0 = 0 := by simp [erf]

theorem erf_neg (x : ℝ) : erf (-x) = -erf x := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x) fun t : ℝ => exp (-t^2)
  simp only [neg_sq, neg_zero] at h
  have s := intervalIntegral.integral_symm (f := fun t : ℝ => exp (-t^2)) (μ := volume) 0 (-x)
  unfold erf
  rw [h, s]; ring

theorem erf_strictMono : StrictMono erf := strictMono_of_deriv_pos fun x => by
  rw [(hasDerivAt_erf x).deriv]
  exact mul_pos factor_pos (exp_pos _)

theorem gauss_integrable : Integrable fun t : ℝ => exp (-t^2) := by
  simpa using integrable_exp_neg_mul_sq one_pos

/-- **The complementary error function is the rest of the Gaussian integral.** -/
theorem erfc_eq (x : ℝ) : erfc x = 2/√π * ∫ t in Ioi x, exp (-t^2) := by
  have h := intervalIntegral.integral_interval_add_Ioi (a := 0) (b := x) (μ := volume)
    gauss_integrable.integrableOn gauss_integrable.integrableOn
  have g := integral_gaussian_Ioi 1
  simp only [neg_mul, one_mul, div_one] at g
  rw [g] at h
  have s : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have one : 2/√π*(√π/2) = 1 := by field_simp
  unfold erfc erf
  rw [← h] at one
  linarith

theorem erfc_nonneg (x : ℝ) : 0 ≤ erfc x := by
  rw [erfc_eq]
  exact mul_nonneg factor_pos.le (setIntegral_nonneg measurableSet_Ioi fun t _ => (exp_pos _).le)

theorem erfc_pos (x : ℝ) : 0 < erfc x := by
  have a := erfc_nonneg (x+1)
  have b := erf_strictMono (show x < x+1 by linarith)
  unfold erfc at *
  linarith

theorem erf_lt_one (x : ℝ) : erf x < 1 := by have := erfc_pos x; unfold erfc at this; linarith

theorem erf_pos {x : ℝ} (h : 0 < x) : 0 < erf x := erf_zero ▸ erf_strictMono h

theorem erfc_neg (x : ℝ) : erfc (-x) = 2 - erfc x := by unfold erfc; rw [erf_neg]; ring

theorem erfc_tendsto : Tendsto erfc atTop (𝓝 0) := by
  have h := intervalIntegral_tendsto_integral_Ioi (μ := volume) 0 gauss_integrable.integrableOn tendsto_id
  have h := (h.const_mul (2/√π)).const_sub 1
  have z : 1 - 2/√π * ∫ t in Ioi (0:ℝ), exp (-t^2) = 0 := by
    rw [← erfc_eq]; unfold erfc; rw [erf_zero]; ring
  rw [z] at h
  exact h

theorem hasDerivAt_erfc (x : ℝ) : HasDerivAt erfc (-(2/√π * exp (-x^2))) x :=
  (hasDerivAt_erf x).const_sub 1

theorem hasDerivAt_gauss (x : ℝ) : HasDerivAt (fun t : ℝ => exp (-t^2)) (-(2*x)*exp (-x^2)) x := by
  have h := ((hasDerivAt_pow 2 x).neg).exp
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
  refine h.congr_deriv ?_
  change exp (-x^2)*(-(2*x)) = _; ring

theorem factor_le : 2/√π ≤ 1.15 := by
  have : (1.74:ℝ) ≤ √π := le_sqrt_of_sq_le (by norm_num; linarith [pi_gt_d2])
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- A crude bound. The walk over the cells makes it sharp. -/
theorem erfc_le {x : ℝ} (h : 1 ≤ x) : erfc x ≤ exp (-x^2) := by
  have d (t : ℝ) : HasDerivAt (fun t => exp (-t^2) - erfc t) ((2/√π - 2*t)*exp (-t^2)) t := by
    convert! (hasDerivAt_gauss t).sub (hasDerivAt_erfc t) using 1; ring
  have anti : AntitoneOn (fun t => exp (-t^2) - erfc t) (Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1) (fun t _ => (d t).continuousAt.continuousWithinAt)
      (fun t _ => (d t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(d t).deriv]
    have ht : 1 < t := ht
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [factor_le]) (exp_pos _).le
  have lim : Tendsto (fun t => exp (-t^2) - erfc t) atTop (𝓝 0) := by
    have g : Tendsto (fun t : ℝ => exp (-t^2)) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop two_ne_zero)
    simpa using g.sub erfc_tendsto
  have := ge_of_tendsto lim (b := exp (-x^2) - erfc x) (a := 0)
  have low : 0 ≤ exp (-x^2) - erfc x := le_of_tendsto lim (by
    filter_upwards [eventually_ge_atTop x] with t ht
    exact anti h (h.trans ht) ht)
  linarith

/-! ### The Maclaurin series -/

/-- A function stays below another one whose derivative dominates. -/
theorem dominated {f f' B B' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hB : ∀ x, HasDerivAt B (B' x) x)
    (h0 : |f 0| ≤ B 0) (le : ∀ x, 0 ≤ x → |f' x| ≤ B' x) {x : ℝ} (hx : 0 ≤ x) : |f x| ≤ B x :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := x)
    (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => (hf t).hasDerivWithinAt) h0 hB
    (fun t ht => le t ht.1) ⟨hx, le_rfl⟩

/-- The Taylor polynomial of `exp (-y)`. -/
noncomputable def expNeg : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, y => expNeg n y + (-y)^n/n.factorial

theorem hasDerivAt_expNeg (n : ℕ) (y : ℝ) : HasDerivAt (expNeg (n+1)) (-expNeg n y) y := by
  induction n with
  | zero =>
    have : expNeg 1 = fun _ => (1:ℝ) := by funext y; simp [expNeg]
    rw [this]; simpa [expNeg] using hasDerivAt_const y (1:ℝ)
  | succ n ih =>
    have p : HasDerivAt (fun y : ℝ => (-y)^(n+1)/((n+1).factorial : ℝ)) (-((-y)^n/n.factorial)) y := by
      have h := (((hasDerivAt_id y).neg).pow (n+1)).div_const ((n+1).factorial : ℝ)
      have f : ((n:ℝ)+1) ≠ 0 := by positivity
      have g : (n.factorial : ℝ) ≠ 0 := by positivity
      refine h.congr_deriv ?_
      change ((n+1 : ℕ) : ℝ)*(-y)^n*(-1)/((n+1).factorial : ℝ) = _
      rw [Nat.factorial_succ]; push_cast
      fractions
    have h := ih.add p
    convert! h using 1
    rw [expNeg]; ring

theorem expNeg_near (n : ℕ) {y : ℝ} (h : 0 ≤ y) : |exp (-y) - expNeg n y| ≤ y^n/n.factorial := by
  induction n generalizing y with
  | zero => simpa [expNeg, abs_of_pos (exp_pos _)] using h
  | succ n ih =>
    refine dominated (f := fun y => exp (-y) - expNeg (n+1) y) (f' := fun y => -(exp (-y) - expNeg n y))
      (B := fun y => y^(n+1)/(n+1).factorial) (B' := fun y => y^n/n.factorial) (fun x => ?_) (fun x => ?_)
      ?_ (fun x hx => ?_) h
    · have e := ((hasDerivAt_id x).neg).exp
      refine (e.sub (hasDerivAt_expNeg n x)).congr_deriv ?_
      change exp (-x)*(-1) - -expNeg n x = _; ring
    · have p := (hasDerivAt_pow (n+1) x).div_const ((n+1).factorial : ℝ)
      have f : ((n:ℝ)+1) ≠ 0 := by positivity
      have g : (n.factorial : ℝ) ≠ 0 := by positivity
      refine p.congr_deriv ?_
      change ((n+1 : ℕ) : ℝ)*x^n/((n+1).factorial : ℝ) = _
      rw [Nat.factorial_succ]; push_cast
      fractions
    · have z (n : ℕ) : expNeg (n+1) 0 = 1 := by
        induction n with
        | zero => simp [expNeg]
        | succ n ih => rw [expNeg, ih]; simp
      simp [z]
    · rw [abs_neg]; exact ih hx

/-- The Maclaurin polynomial of `∫ exp (-t^2)`. -/
noncomputable def macl : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, x => macl n x + (-1)^n*x^(2*n+1)/(n.factorial*(2*n+1))

theorem hasDerivAt_macl (n : ℕ) (x : ℝ) : HasDerivAt (macl n) (expNeg n (x^2)) x := by
  induction n with
  | zero =>
    have : macl 0 = fun _ => (0:ℝ) := by funext y; simp [macl]
    rw [this]; simpa [expNeg] using hasDerivAt_const x (0:ℝ)
  | succ n ih =>
    have p := ((hasDerivAt_pow (2*n+1) x).const_mul ((-1:ℝ)^n)).div_const ((n.factorial:ℝ)*(2*n+1))
    refine (ih.add p).congr_deriv ?_
    have f : (2*(n:ℝ)+1) ≠ 0 := by positivity
    have g : (n.factorial : ℝ) ≠ 0 := by positivity
    change expNeg n (x^2) + (-1:ℝ)^n*(((2*n+1 : ℕ) : ℝ)*x^(2*n))/((n.factorial:ℝ)*(2*n+1)) = expNeg n (x^2) + (-x^2)^n/n.factorial
    push_cast
    rw [neg_pow (x^2), pow_mul]
    fractions

theorem macl_near (n : ℕ) {x : ℝ} (h : 0 ≤ x) :
    |(∫ t in (0:ℝ)..x, exp (-t^2)) - macl n x| ≤ x^(2*n+1)/(n.factorial*(2*n+1)) := by
  refine dominated (f := fun x => (∫ t in (0:ℝ)..x, exp (-t^2)) - macl n x)
    (f' := fun x => exp (-x^2) - expNeg n (x^2)) (B := fun x => x^(2*n+1)/(n.factorial*(2*n+1)))
    (B' := fun x => (x^2)^n/n.factorial) (fun x => ?_) (fun x => ?_) ?_ (fun x _ => ?_) h
  · exact (gauss_continuous.integral_hasStrictDerivAt 0 x).hasDerivAt.sub (hasDerivAt_macl n x)
  · have p := (hasDerivAt_pow (2*n+1) x).div_const ((n.factorial:ℝ)*(2*n+1))
    refine p.congr_deriv ?_
    have f : (2*(n:ℝ)+1) ≠ 0 := by positivity
    have g : (n.factorial : ℝ) ≠ 0 := by positivity
    change ((2*n+1 : ℕ) : ℝ)*x^(2*n)/((n.factorial:ℝ)*(2*n+1)) = _
    push_cast
    rw [pow_mul]
    fractions
  · have z (n : ℕ) : macl n 0 = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [macl, ih]; simp
    simp [z]
  · exact expNeg_near n (sq_nonneg x)

/-! ### The differential equation of `erfcx` -/

theorem hasDerivAt_erfcx (x : ℝ) : HasDerivAt erfcx (2*x*erfcx x - 2/√π) x := by
  have e : HasDerivAt (fun t : ℝ => exp (t^2)) (2*x*exp (x^2)) x := by
    have h := (hasDerivAt_pow 2 x).exp
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
    convert! h using 1; ring
  convert! e.mul (hasDerivAt_erfc x) using 1
  have : exp (x^2)*exp (-x^2) = 1 := by rw [← exp_add]; simp
  unfold erfcx
  linear_combination (2/√π)*this

theorem erfcx_pos (x : ℝ) : 0 < erfcx x := mul_pos (exp_pos _) (erfc_pos x)

theorem erfcx_le {x : ℝ} (h : 1 ≤ x) : erfcx x ≤ 1 := by
  have := mul_le_mul_of_nonneg_left (erfc_le h) (exp_pos (x^2)).le
  rwa [← exp_add, add_neg_cancel, exp_zero] at this

theorem erfc_eq_erfcx (x : ℝ) : erfc x = exp (-x^2)*erfcx x := by
  unfold erfcx; rw [← mul_assoc, ← exp_add]; simp

/-- A function that nearly satisfies the equation of `erfcx` and is right at the end of an interval is
right on all of it. The error at the end shrinks on the way down. -/
theorem erfcx_walk {q q' : ℝ → ℝ} {a b ρ ε : ℝ} (hq : ∀ x, HasDerivAt q (q' x) x) (a0 : 0 ≤ a)
    (res : ∀ x ∈ Icc a b, |q' x - (2*x*q x - 2/√π)| ≤ ρ) (hb : |q b - erfcx b| ≤ ε) {x : ℝ}
    (hx : x ∈ Icc a b) : |q x - erfcx x| ≤ exp (x^2 - b^2)*ε + ρ*(b - x) := by
  have d (t : ℝ) : HasDerivAt (fun t => (q t - erfcx t)*exp (-t^2))
      ((q' t - (2*t*q t - 2/√π))*exp (-t^2)) t := by
    refine (((hq t).sub (hasDerivAt_erfcx t)).mul (hasDerivAt_gauss t)).congr_deriv ?_
    simp only [Pi.sub_apply]; ring
  have ρ0 : 0 ≤ ρ := (abs_nonneg _).trans (res x hx)
  have m := norm_image_sub_le_of_norm_deriv_le_segment' (C := ρ*exp (-x^2)) (a := x) (b := b)
    (fun t _ => (d t).hasDerivWithinAt) (fun t ht => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      refine mul_le_mul (res t ⟨hx.1.trans ht.1, ht.2.le⟩) ?_ (exp_pos _).le ρ0
      exact exp_le_exp.mpr (neg_le_neg (pow_le_pow_left₀ (a0.trans hx.1) ht.1 2))) b ⟨hx.2, le_rfl⟩
  rw [Real.norm_eq_abs] at m
  have t := abs_sub_abs_le_abs_sub ((q x - erfcx x)*exp (-x^2)) ((q b - erfcx b)*exp (-b^2))
  rw [abs_sub_comm, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_pos (exp_pos _)] at t
  have k := mul_le_mul_of_nonneg_right hb (exp_pos (-b^2)).le
  have all : |q x - erfcx x| * exp (-x^2) ≤ ε*exp (-b^2) + ρ*exp (-x^2)*(b-x) := by linarith
  have := mul_le_mul_of_nonneg_right all (exp_pos (x^2)).le
  have one : exp (-x^2)*exp (x^2) = 1 := by rw [← exp_add]; simp
  have two : exp (-b^2)*exp (x^2) = exp (x^2 - b^2) := by rw [← exp_add]; ring_nf
  calc |q x - erfcx x| = |q x - erfcx x| * exp (-x^2)*exp (x^2) := by rw [mul_assoc, one, mul_one]
    _ ≤ _ := this
    _ = _ := by rw [← two]; linear_combination (ρ*(b-x))*one

/-! ### Integer polynomials at real arguments -/

section
open AsIf AsIf.Erf AsIf.MathCore AsIf.EFT.Lane
open AsIf.Arc (lineFrom)

/-- The value of an integer polynomial at a real number. -/
noncomputable def ev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a::l, x => a + x*ev l x

theorem ev_int (l : List ℤ) (n : ℤ) : ev l n = ((Poly.eval l n : ℤ) : ℝ) := by
  induction l with
  | nil => simp [ev, Poly.eval]
  | cons a l ih => rw [ev, ih, Poly.eval]; push_cast; ring

theorem ev_blend (s : ℤ) {x y : List ℤ} (h : y.length ≤ x.length) (t : ℝ) :
    ev (Sweep.blend s x y) t = ev x t + s*ev y t := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [Sweep.blend, ev]
  | cons a x ih =>
    cases y with
    | nil => simp [Sweep.blend, ev]
    | cons b y => simp only [Sweep.blend, ev, ih (by simpa using h)]; push_cast; ring

theorem ev_move (s : ℤ) (l : List ℤ) (t : ℝ) : ev (Sweep.move s l) t = ev l (t+s) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [Sweep.move, ev_blend s (by simp), ev, ev, ih]; ring

theorem ev_line (g n : ℕ) (l : List ℤ) (x : ℝ) (h : l.length ≤ n+1) :
    ev (lineFrom g n l) x = 2^(g*n)*ev l (x/2^g) := by
  induction l generalizing n with
  | nil => simp [lineFrom, ev]
  | cons c l ih =>
    rcases n with - | n
    · have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
      subst this; simp [lineFrom, ev]
    · have ih := ih n (by simpa using h)
      simp only [lineFrom, ev, Nat.add_sub_cancel, ih]
      push_cast
      rw [mul_add g, mul_one, pow_add]
      field_simp

theorem unit_mul {x a b : ℝ} (hx : |x| ≤ 1) (h : |a| ≤ b) : |x*a| ≤ b := by
  rw [abs_mul]; calc |x| * |a| ≤ 1*b := mul_le_mul hx h (abs_nonneg _) zero_le_one
    _ = b := one_mul b

theorem ev_total (l : List ℤ) {x : ℝ} (hx : |x| ≤ 1) : |ev l x| ≤ total l := by
  induction l with
  | nil => simp [ev, total]
  | cons a l ih =>
    have := unit_mul hx ih
    have t := abs_add_le (a:ℝ) (x*ev l x)
    rw [ev, total]; push_cast
    rw [Nat.cast_natAbs, Int.cast_abs]; linarith

theorem floor_near (a : ℤ) {M : ℕ} (hM : 0 < M) : |((a/(M:ℤ) : ℤ) : ℝ) - a/M| ≤ 1 := by
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  have e := Int.mul_ediv_add_emod a M
  have l := Int.emod_nonneg a (show (M:ℤ) ≠ 0 by omega)
  have u := Int.emod_lt_of_pos a (show (0:ℤ) < M by omega)
  have e : (M:ℝ)*((a/(M:ℤ) : ℤ) : ℝ) + ((a%(M:ℤ) : ℤ) : ℝ) = a := by exact_mod_cast e
  have l : (0:ℝ) ≤ ((a%(M:ℤ) : ℤ) : ℝ) := by exact_mod_cast l
  have u : ((a%(M:ℤ) : ℤ) : ℝ) < M := by exact_mod_cast u
  have k : ((a/(M:ℤ) : ℤ) : ℝ) - a/M = -(((a%(M:ℤ) : ℤ) : ℝ)/M) := by rw [← e]; field_simp; ring
  rw [k, abs_neg, abs_of_nonneg (div_nonneg l M0.le), div_le_one M0]; exact u.le

theorem ev_floor {M : ℕ} (hM : 0 < M) (l : List ℤ) {x : ℝ} (hx : |x| ≤ 1) :
    |ev (floorAll M l) x - ev l x/M| ≤ l.length := by
  induction l with
  | nil => simp [floorAll, ev]
  | cons a l ih =>
    have t := abs_add_le (((a/(M:ℤ) : ℤ) : ℝ) - a/M) (x*(ev (floorAll M l) x - ev l x/M))
    have := unit_mul hx ih
    have := floor_near a hM
    simp only [floorAll, ev, List.length_cons]
    push_cast
    rw [show ((a/(M:ℤ) : ℤ) : ℝ) + x*ev (floorAll M l) x - (a + x*ev l x)/M =
      (((a/(M:ℤ) : ℤ) : ℝ) - a/M) + x*(ev (floorAll M l) x - ev l x/M) by ring]
    linarith

theorem line_length (g n : ℕ) (l : List ℤ) : (lineFrom g n l).length = l.length := by
  induction l generalizing n with
  | nil => rfl
  | cons c l ih => simp [lineFrom, ih]

theorem ev_zoom (g : ℕ) (c : ℤ) (l : List ℤ) {x : ℝ} (hx : |x| ≤ 1) :
    |ev (zoom g c l) x - ev l ((x+c)/2^g)| ≤ l.length := by
  have h := ev_floor (M := 2^(g*(l.length-1))) (by positivity)
    (Sweep.move c (lineFrom g (l.length-1) l)) hx
  rw [ev_move, ev_line _ _ _ _ (by omega), Sweep.move_length, line_length] at h
  push_cast at h
  rwa [mul_div_cancel_left₀ _ (by positivity)] at h

theorem ev_fall (g i : ℕ) (l : List ℤ) {x : ℝ} (hx : |x| ≤ 1) :
    |ev (fall g i l) x - ev l (x/2^g)/2^(g*i)| ≤ l.length := by
  induction l generalizing i with
  | nil => simp [fall, ev]
  | cons a l ih =>
    have t := abs_add_le (((a/((2^(g*i) : ℕ) : ℤ) : ℤ) : ℝ) - a/((2^(g*i) : ℕ) : ℝ))
      (x*(ev (fall g (i+1) l) x - ev l (x/2^g)/2^(g*(i+1))))
    have := unit_mul hx (ih (i+1))
    have := floor_near a (M := 2^(g*i)) (by positivity)
    simp only [fall, ev, List.length_cons]
    push_cast at *
    rw [show ((a/(2^(g*i) : ℤ) : ℤ) : ℝ) + x*ev (fall g (i+1) l) x - (a + x/2^g*ev l (x/2^g))/2^(g*i) =
      (((a/(2^(g*i) : ℤ) : ℤ) : ℝ) - a/2^(g*i)) +
        x*(ev (fall g (i+1) l) x - ev l (x/2^g)/2^(g*(i+1))) by
      rw [mul_add g, mul_one, pow_add]; field_simp; ring]
    linarith

theorem ev_lower (c : ℕ) (l : List ℤ) (x : ℝ) : ev (lower c l) x = ev l x - c := by
  cases l with
  | nil => simp [lower, ev]
  | cons a l => simp only [lower, ev]; push_cast; ring

theorem ev_neg (l : List ℤ) (x : ℝ) : ev (l.map fun a => -a) x = -ev l x := by
  induction l with
  | nil => simp [ev]
  | cons a l ih => simp only [List.map_cons, ev, ih]; push_cast; ring

theorem ev_sub (l r : List ℤ) (x : ℝ) : ev (AsIf.Erf.sub l r) x = ev l x - ev r x := by
  induction l generalizing r with
  | nil => rw [show AsIf.Erf.sub [] r = r.map fun a => -a by cases r <;> rfl, ev_neg]; simp [ev]
  | cons a l ih =>
    cases r with
    | nil => simp [AsIf.Erf.sub, ev]
    | cons b r => simp only [AsIf.Erf.sub, ev, ih]; push_cast; ring

theorem ev_take (n : ℕ) (l : List ℤ) {x : ℝ} (hx : |x| ≤ 1) :
    |ev l x - ev (l.take n) x| ≤ total (l.drop n) := by
  induction n generalizing l with
  | zero => simpa [ev] using ev_total l hx
  | succ n ih =>
    cases l with
    | nil => simp [ev, total]
    | cons a l =>
      simp only [List.take_succ_cons, List.drop_succ_cons, ev]
      rw [show (a:ℝ) + x*ev l x - (a + x*ev (l.take n) x) = x*(ev l x - ev (l.take n) x) by ring]
      exact unit_mul hx (ih l)

theorem plain_sound {b p : List ℤ} (h : plain b p = true) {x : ℝ} (hx : |x| ≤ 1) :
    |ev p x| ≤ ev b x := by
  cases b with
  | nil => cases h
  | cons a r =>
    simp only [plain, totalN_eq, decide_eq_true_eq] at h
    have h : ((total p : ℕ) : ℝ) + total r ≤ a := by
      have : ((total p + (total r + 0) : ℕ) : ℤ) ≤ a := h
      exact_mod_cast this
    have a1 := ev_total p hx
    have a2 := abs_le.mp (unit_mul hx (ev_total r hx))
    rw [ev]; linarith [a2.1]

theorem below_sound {n : ℕ} {b p : List ℤ} (h : below n b p = true) {x : ℝ} (hx : |x| ≤ 1) :
    |ev p x| ≤ ev b x := by
  induction n generalizing b p x with
  | zero => exact plain_sound h hx
  | succ n ih =>
    simp only [below, Bool.or_eq_true, Bool.and_eq_true, Sweep.forceNat_eq, zoomI_eq, Cell.forceInts_eq] at h
    rcases h with h | h
    · exact plain_sound h hx
    · obtain ⟨x1, x2⟩ := abs_le.mp hx
      have half (s : ℤ) (y : ℝ) (hy : |y| ≤ 1) (e : (y+s)/2^1 = x)
          (h : below n (lower (b.length + p.length) (zoom 1 s b)) (zoom 1 s p) = true) :
          |ev p x| ≤ ev b x := by
        have r := ih h hy
        have a1 := abs_le.mp (ev_zoom 1 s b hy)
        have a2 := ev_zoom 1 s p hy
        rw [e] at a1 a2
        rw [ev_lower] at r
        rw [abs_sub_comm] at a2
        have := abs_sub_abs_le_abs_sub (ev p x) (ev (zoom 1 s p) y)
        push_cast at r
        linarith [a1.2]
      rcases le_total 0 x with s | s
      · exact half 1 (2*x-1) (by rw [abs_le]; constructor <;> linarith) (by push_cast; ring) h.1
      · exact half (-1) (2*x+1) (by rw [abs_le]; constructor <;> linarith) (by push_cast; ring) h.2

/-! ### The Maclaurin series as an integer polynomial -/

/-- The exact coefficients of `series`. -/
noncomputable def term (k : ℕ) : ℝ := (-1)^k*(kappa*2^(32+4*k)/(k.factorial*(2*k+1)))

noncomputable def terms : ℕ → ℕ → ℝ → ℝ
  | 0, _, _ => 0
  | n+1, k, w => term k + w*terms n (k+1) w

theorem terms_last (n k : ℕ) (w : ℝ) : terms (n+1) k w = terms n k w + w^n*term (k+n) := by
  induction n generalizing k with
  | zero => simp [terms]
  | succ n ih =>
    rw [terms, ih (k+1), terms, show k+1+n = k+(n+1) by omega]; ring

theorem terms_macl (n : ℕ) (v : ℝ) : v*terms n 0 (v^2) = kappa*2^30*macl n (4*v) := by
  induction n with
  | zero => simp [terms, macl]
  | succ n ih =>
    rw [terms_last, mul_add, ih, macl, Nat.zero_add, term]
    have f : (2*(n:ℝ)+1) ≠ 0 := by positivity
    have g : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [mul_pow, show (4:ℝ)^(2*n+1) = 2^(4*n)*4 by
      rw [pow_succ, pow_mul, show (4:ℝ)^2 = 2^4 by norm_num, ← pow_mul], pow_add 2 32]
    field_simp
    ring

theorem series_near (n k : ℕ) {w : ℝ} (hw : |w| ≤ 1) :
    |ev (AsIf.Erf.series n k k.factorial) w - terms n k w| ≤ n := by
  induction n generalizing k with
  | zero => simp [AsIf.Erf.series, ev, terms]
  | succ n ih =>
    have ih := unit_mul hw (ih (k+1))
    rw [Nat.factorial_succ, Nat.mul_comm (k+1)] at ih
    have fl : |((kappa*2^(32+4*k)/(k.factorial*(2*k+1)) : ℕ) : ℝ) -
        kappa*2^(32+4*k)/(k.factorial*(2*k+1))| ≤ 1 := by
      have p : 0 < k.factorial*(2*k+1) := by positivity
      have := floor_near ((kappa*2^(32+4*k) : ℕ) : ℤ) p
      rw [← Int.natCast_ediv, Int.cast_natCast, Int.cast_natCast] at this
      push_cast at this ⊢; exact this
    simp only [AsIf.Erf.series, ev, terms]
    have head : |(((cond (Nat.beq (k%2) 0) ((kappa*2^(32+4*k)/(k.factorial*(2*k+1)) : ℕ) : ℤ)
        (-((kappa*2^(32+4*k)/(k.factorial*(2*k+1)) : ℕ) : ℤ)) : ℤ)) : ℝ) - term k| ≤ 1 := by
      unfold term
      rcases Nat.even_or_odd k with e | e
      · rw [show Nat.beq (k%2) 0 = true by rw [Nat.even_iff.mp e]; rfl, Bool.cond_true, e.neg_one_pow, one_mul,
          Int.cast_natCast]
        exact fl
      · rw [show Nat.beq (k%2) 0 = false by rw [Nat.odd_iff.mp e]; rfl, Bool.cond_false, e.neg_one_pow,
          Int.cast_neg, Int.cast_natCast, neg_one_mul, ← neg_sub', abs_neg]
        exact fl
    generalize (((cond (Nat.beq (k%2) 0) ((kappa*2^(32+4*k)/(k.factorial*(2*k+1)) : ℕ) : ℤ)
        (-((kappa*2^(32+4*k)/(k.factorial*(2*k+1)) : ℕ) : ℤ)) : ℤ)) : ℝ) = c at *
    have t := abs_add_le (c - term k) (w*(ev (AsIf.Erf.series n (k+1) (k.factorial*(k+1))) w - terms n (k+1) w))
    rw [show c + w*ev (AsIf.Erf.series n (k+1) (k.factorial*(k+1))) w - (term k + w*terms n (k+1) w) =
      (c - term k) + w*(ev (AsIf.Erf.series n (k+1) (k.factorial*(k+1))) w - terms n (k+1) w) by ring]
    push_cast
    linarith

theorem kappa_near : |2/√π - kappa/2^98| ≤ 1/2^97 := by
  have p := abs_le.mp pi_near
  have s0 := sqrt_pos.mpr pi_pos
  have sq : (2/√π)^2*π = 4 := by
    rw [div_pow, sq_sqrt pi_pos.le]; field_simp; norm_num
  have lo : (((kappa:ℚ) - 2)/2^98)^2*(piQ + 1/2^100) ≤ 4 := by decide +kernel
  have hi : 4 ≤ (((kappa:ℚ) + 2)/2^98)^2*(piQ - 1/2^100) := by decide +kernel
  have lo : (((kappa:ℝ) - 2)/2^98)^2*((piQ:ℝ) + 1/2^100) ≤ 4 := by
    have := (Rat.cast_le (K := ℝ)).mpr lo; push_cast at this; exact this
  have hi : 4 ≤ (((kappa:ℝ) + 2)/2^98)^2*((piQ:ℝ) - 1/2^100) := by
    have := (Rat.cast_le (K := ℝ)).mpr hi; push_cast at this; exact this
  have k2 : (2:ℝ) ≤ kappa := by exact_mod_cast (by decide +kernel : 2 ≤ kappa)
  have P := pi_pos
  have l : ((kappa:ℝ) - 2)/2^98 ≤ 2/√π := by
    refine le_of_sq_le_sq ?_ factor_pos.le
    refine le_of_mul_le_mul_right ?_ P
    rw [sq]
    refine le_trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)) lo
  have u : 2/√π ≤ ((kappa:ℝ) + 2)/2^98 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    refine le_of_mul_le_mul_right ?_ P
    rw [sq]
    refine le_trans hi (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
  have e : (1:ℝ)/2^97 = 2/2^98 := by norm_num
  rw [e, abs_le]
  constructor
  · have := sub_div (kappa:ℝ) 2 (2^98); linarith
  · have := add_div (kappa:ℝ) 2 (2^98); linarith

theorem factor_ge : 1.12 ≤ 2/√π := by
  have : √π ≤ (1.78:ℝ) := by
    rw [sqrt_le_left (by norm_num)]; norm_num; linarith [pi_lt_d2]
  rw [le_div_iff₀ (sqrt_pos.mpr pi_pos)]
  linarith

/-- The first term of the series. -/
theorem erf_linear {x : ℝ} (h : 0 ≤ x) : |erf x - 2/√π*x| ≤ 2/√π*(x^3/3) := by
  have m := macl_near 1 h
  have e : macl 1 x = x := by simp [macl]
  rw [e] at m
  unfold erf
  rw [← mul_sub, abs_mul, abs_of_pos factor_pos]
  refine mul_le_mul_of_nonneg_left (m.trans (le_of_eq ?_)) factor_pos.le
  norm_num

theorem head_low {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/2) : x*(1/2) ≤ erf x := by
  have a := (abs_le.mp (erf_linear h0)).1
  have b := factor_ge
  have c : x^3/3 ≤ x*(1/12) := by
    have : x^2 ≤ 1/4 := by nlinarith
    nlinarith
  have d : 2/√π*(x^3/3) ≤ 2/√π*(x*(1/12)) := mul_le_mul_of_nonneg_left c factor_pos.le
  nlinarith

/-- **The error function as an integer polynomial**, for arguments up to 4. -/
theorem erf_series {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    |erf (4*v) - v*ev erfList (v^2)/2^128| ≤ v/2^94 := by
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ t in (0:ℝ)..(4*v), exp (-t^2) := ⟨_, rfl⟩
  have e : erf (4*v) = 2/√π*J := by rw [hJ]; rfl
  have j1 : |J| ≤ 4*v := by
    have := macl_near 0 (show 0 ≤ 4*v by linarith)
    rw [← hJ] at this
    simpa [macl] using this
  have j2 : |J - macl 90 (4*v)| ≤ v/2^100 := by
    have h := macl_near 90 (show 0 ≤ 4*v by linarith)
    rw [← hJ] at h
    refine h.trans ?_
    have big : (4:ℝ)^181*2^100 ≤ ((90).factorial : ℝ)*(2*((90:ℕ):ℝ)+1) := by
      exact_mod_cast (by decide +kernel : 4^181*2^100 ≤ (90).factorial*(2*90+1))
    have f : (0:ℝ) < ((90).factorial : ℝ)*(2*((90:ℕ):ℝ)+1) := by positivity
    rw [div_le_div_iff₀ f (by positivity), mul_pow]
    have p : v^(2*90+1) ≤ v := by
      calc v^(2*90+1) = v*v^180 := by ring
        _ ≤ v*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ h0 h1) h0
        _ = v := mul_one v
    calc (4:ℝ)^(2*90+1)*v^(2*90+1)*2^100 = v^(2*90+1)*(4^181*2^100) := by ring
      _ ≤ v*(((90).factorial : ℝ)*(2*((90:ℕ):ℝ)+1)) := mul_le_mul p big (by positivity) h0
      _ ≤ _ := by exact le_rfl
  have w1 : |v^2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg v)]; exact pow_le_one₀ h0 h1
  have s := series_near 90 0 w1
  rw [Nat.factorial_zero, show AsIf.Erf.series 90 0 1 = erfList from rfl] at s
  have t := terms_macl 90 v
  have s' : |v*ev erfList (v^2) - kappa*2^30*macl 90 (4*v)| ≤ v*90 := by
    rw [← t, ← mul_sub, abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast s) h0
  have k := kappa_near
  have K : (0:ℝ) ≤ kappa/2^98 ∧ (kappa:ℝ)/2^98 ≤ 2 := by
    constructor
    · positivity
    · rw [div_le_iff₀ (by positivity)]
      exact_mod_cast (by decide +kernel : kappa ≤ 2*2^98)
  rw [e]
  generalize macl 90 (4*v) = m at *
  generalize ev erfList (v^2) = E at *
  have a1 : |(2/√π - kappa/2^98)*J| ≤ 1/2^97*(4*v) := by
    rw [abs_mul]; exact mul_le_mul k j1 (abs_nonneg _) (by positivity)
  have a2 : |kappa/2^98*(J - m)| ≤ 2*(v/2^100) := by
    rw [abs_mul, abs_of_nonneg K.1]; exact mul_le_mul K.2 j2 (abs_nonneg _) (by norm_num)
  have a3 : |(kappa*2^30*m - v*E)/2^128| ≤ v*90/2^128 := by
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2^128 by positivity), abs_sub_comm]
    exact div_le_div_of_nonneg_right s' (by positivity)
  rw [show 2/√π*J - v*E/2^128 = (2/√π - kappa/2^98)*J + kappa/2^98*(J - m) +
    (kappa*2^30*m - v*E)/2^128 by ring]
  have b1 := abs_add_le ((2/√π - kappa/2^98)*J + kappa/2^98*(J - m)) ((kappa*2^30*m - v*E)/2^128)
  have b2 := abs_add_le ((2/√π - kappa/2^98)*J) (kappa/2^98*(J - m))
  have c : 1/2^97*(4*v) + 2*(v/2^100) + v*90/2^128 ≤ v/2^94 := by
    have : 1/2^97*(4*v) + 2*(v/2^100) + v*90/2^128 = v*(4/2^97 + 2/2^100 + 90/2^128) := by ring
    rw [this, show v/2^94 = v*(1/2^94) by ring]
    exact mul_le_mul_of_nonneg_left (by norm_num) h0
  linarith

theorem ev_odd (l : List ℤ) (v : ℝ) : ev (odd l) v = v*ev l (v^2) := by
  induction l with
  | nil => simp [odd, ev]
  | cons a l ih => simp only [odd, ev, ih]; push_cast; ring

theorem odd_length (l : List ℤ) : (odd l).length = 2*l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [odd, List.length_cons, ih]; omega

theorem series_length (n k d : ℕ) : (AsIf.Erf.series n k d).length = n := by
  induction n generalizing k d with
  | zero => rfl
  | succ n ih => simp [AsIf.Erf.series, ih]

/-! ### The polynomials of the C code -/

open Softsign (dv real_rv)

theorem ints_near (c : DF) : ((val c.hi + val c.lo : ℤ) : ℝ) = dv c*2^149 := by
  unfold dv real; push_cast; field_simp

/-- The value of a table of pairs as a polynomial. -/
noncomputable def poly : List DF → ℝ → ℝ
  | [], _ => 0
  | c::l, x => dv c + x*poly l x

theorem ev_ints (l : List DF) (x : ℝ) : ev (ints l) x = poly l x*2^149 := by
  induction l with
  | nil => simp [ints, ev, poly]
  | cons c l ih => simp only [ints, ev, poly, ih, ints_near]; ring

theorem ints_length (l : List DF) : (ints l).length = l.length := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [ints, ih]

theorem fall_length (g i : ℕ) (l : List ℤ) : (fall g i l).length = l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons c l ih => simp [fall, ih]

/-- **The polynomial for small arguments**, against the error function. -/
theorem head_near {δ : ℕ} (ok : headOk δ = true) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/2) :
    |x*poly headT (x^2) - erf x| ≤ x*((δ + 2^38)/2^130) := by
  simp only [headOk, headFit, Cell.forceInts_eq, floorI_eq, zoomI_eq] at ok
  obtain ⟨w, hw⟩ : ∃ w, w = 8*x^2 - 1 := ⟨_, rfl⟩
  have x2 : x^2 ≤ 1/4 := by nlinarith
  have w1 : |w| ≤ 1 := by rw [hw, abs_le]; constructor <;> nlinarith [sq_nonneg x]
  have z1 : |4*x^2| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; linarith
  have b := below_sound ok w1
  have m := ev_zoom 1 1 (sub (fall 6 0 erfList) (floorAll (2^19) (fall 2 0 (ints headT)))) w1
  rw [show (w + ((1:ℤ):ℝ))/2^1 = 4*x^2 by rw [hw]; push_cast; ring, ev_sub] at m
  have a1 := ev_fall 6 0 erfList z1
  have a2 := ev_fall 2 0 (ints headT) z1
  have a3 := ev_floor (M := 2^19) (by norm_num) (fall 2 0 (ints headT)) z1
  rw [fall_length] at a3
  rw [show 4*x^2/2^6 = (x/4)^2 by ring] at a1
  rw [show 4*x^2/2^2 = x^2 by ring, ev_ints] at a2
  have s := erf_series (v := x/4) (by linarith) (by linarith)
  rw [show 4*(x/4) = x by ring] at s
  have n1 : ((sub (fall 6 0 erfList) (floorAll (2^19) (fall 2 0 (ints headT)))).length : ℝ) ≤ 90 := by
    exact_mod_cast (by decide +kernel :
      (sub (fall 6 0 erfList) (floorAll (2^19) (fall 2 0 (ints headT)))).length ≤ 90)
  have n2 : (erfList.length : ℝ) = 90 := by rw [erfList, series_length]; norm_num
  have n3 : ((ints headT).length : ℝ) = 11 := by exact_mod_cast (by decide +kernel : (ints headT).length = 11)
  generalize ((sub (fall 6 0 erfList) (floorAll (2^19) (fall 2 0 (ints headT)))).length : ℝ) = n0 at *
  rw [n2] at a1
  rw [n3] at a2 a3
  simp only [mul_zero, pow_zero, div_one, Nat.cast_pow, Nat.cast_ofNat, ev, Int.cast_natCast, add_zero] at a1 a2 a3 b
  generalize ev (zoom 1 1 (sub (fall 6 0 erfList) (floorAll (2^19) (fall 2 0 (ints headT))))) w = Z at *
  generalize ev (fall 6 0 erfList) (4*x^2) = A at *
  generalize ev (floorAll (2^19) (fall 2 0 (ints headT))) (4*x^2) = B at *
  generalize ev (fall 2 0 (ints headT)) (4*x^2) = C at *
  generalize ev erfList ((x/4)^2) = E at *
  generalize poly headT (x^2) = P at *
  have key : |P*2^130 - E| ≤ (δ:ℝ) + 250 := by
    rw [abs_le] at *
    constructor <;> norm_num at * <;> linarith [b.1, b.2, m.1, m.2, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  have e : x*P - erf x = x*((P*2^130 - E)/2^130) - (erf x - x/4*E/2^128) := by ring
  rw [e]
  have t := abs_sub (x*((P*2^130 - E)/2^130)) (erf x - x/4*E/2^128)
  rw [abs_mul, abs_of_nonneg h0, abs_div, abs_of_pos (show (0:ℝ) < 2^130 by positivity)] at t
  have k : x*(|P*2^130 - E|/2^130) ≤ x*((δ+250)/2^130) := by gcongr
  have l : x*((δ+250)/2^130) + x/4/2^94 ≤ x*((δ+2^38)/2^130) := by
    rw [show x*((δ+250)/2^130) + x/4/2^94 = x*((δ+250)/2^130 + 1/2^96) by ring]
    refine mul_le_mul_of_nonneg_left ?_ h0
    rw [show ((δ:ℝ)+250)/2^130 + 1/2^96 = (δ + (250+2^34))/2^130 by ring]
    gcongr; norm_num
  linarith

set_option maxHeartbeats 1000000 in
/-- **The polynomial of a segment**, against the error function. -/
theorem seg_near {s δ : ℕ} (ok : segOk s δ = true) (hs : s ≤ 6) (len : (segT s).length = 12) {u : ℝ}
    (hu : |u| ≤ 1/4) : |poly (segT s) u - erf ((2*s+3)/4 + u)| ≤ (δ + 2^36)/2^128 := by
  simp only [segOk, segFit, Cell.forceInts_eq, floorI_eq, zoomI_eq, totalN_eq, Bool.and_eq_true, Nat.ble_eq,
    Nat.add_zero] at ok
  obtain ⟨r, ok⟩ := ok
  obtain ⟨w, hw⟩ : ∃ w, w = 4*u := ⟨_, rfl⟩
  have w1 : |w| ≤ 1 := by rw [hw, abs_mul]; norm_num; linarith
  have hu' := abs_le.mp hu
  have s6 : (s:ℝ) ≤ 6 := by exact_mod_cast hs
  have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have b := below_sound ok w1
  rw [ev_sub] at b
  have a1 := ev_zoom 4 ((2*s+3 : ℕ) : ℤ) (odd erfList) w1
  have a4 := ev_take 40 (zoom 4 ((2*s+3 : ℕ) : ℤ) (odd erfList)) w1
  have a2 := ev_fall 2 0 (ints (segT s)) w1
  have a3 := ev_floor (M := 2^21) (by norm_num) (fall 2 0 (ints (segT s))) w1
  obtain ⟨v, hv⟩ : ∃ v, v = ((2*s+3)/4 + u)/4 := ⟨_, rfl⟩
  have v1 : (w + (((2*s+3 : ℕ) : ℤ) : ℝ))/2^4 = v := by rw [hw, hv]; push_cast; ring
  rw [v1, ev_odd, odd_length, erfList, series_length, ← erfList] at a1
  rw [fall_length, ints_length, len] at a3
  rw [ints_length, len, ev_ints, show w/2^2 = u by rw [hw]; ring] at a2
  have S := erf_series (v := v) (by rw [hv]; linarith) (by rw [hv]; linarith)
  have v2 : v ≤ 1 := by rw [hv]; linarith
  rw [show 4*v = (2*s+3)/4 + u by rw [hv]; ring] at S
  generalize total ((zoom 4 ((2*s+3 : ℕ) : ℤ) (odd erfList)).drop 40) = R at *
  simp only [mul_zero, pow_zero, div_one, Nat.cast_pow, Nat.cast_ofNat, ev, Int.cast_natCast, add_zero] at a2 a3 b
  rw [Nat.cast_sub r] at b
  generalize ev ((zoom 4 ((2*s+3 : ℕ) : ℤ) (odd erfList)).take 40) w = A at *
  generalize ev (zoom 4 ((2*s+3 : ℕ) : ℤ) (odd erfList)) w = Z at *
  generalize ev (floorAll (2^21) (fall 2 0 (ints (segT s)))) w = B at *
  generalize ev (fall 2 0 (ints (segT s))) w = C at *
  generalize ev erfList (v^2) = E at *
  generalize poly (segT s) u = P at *
  generalize erf ((2*s+3)/4 + u) = F at *
  have key : |P*2^128 - v*E| ≤ (δ:ℝ) + 250 := by
    rw [abs_le] at *
    constructor <;> norm_num at * <;>
      linarith [b.1, b.2, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
  have e : P - F = (P*2^128 - v*E)/2^128 - (F - v*E/2^128) := by ring
  rw [e]
  have t := abs_sub ((P*2^128 - v*E)/2^128) (F - v*E/2^128)
  rw [abs_div, abs_of_pos (show (0:ℝ) < 2^128 by positivity)] at t
  have k : |P*2^128 - v*E|/2^128 ≤ ((δ:ℝ)+250)/2^128 := by gcongr
  have l : ((δ:ℝ)+250)/2^128 + 1/2^94 ≤ (δ+2^36)/2^128 := by
    rw [show ((δ:ℝ)+250)/2^128 + 1/2^94 = (δ + (250+2^34))/2^128 by ring]
    gcongr; norm_num
  have m : v/2^94 ≤ 1/2^94 := by gcongr
  linarith

end

/-! ### Horner's scheme on pairs of words -/

section
open AsIf AsIf.Erf AsIf.MathCore AsIf.EFT.Lane AsIf.Alg Softsign

/-- Both words of a pair are finite. `A` bounds the first one, and the second one is much smaller. -/
structure Fit (A : ℝ) (r : DF) : Prop where
  hi : finite r.hi
  lo : finite r.lo
  big : |real r.hi| ≤ A
  small : |real r.lo| ≤ (1+1/2^9)/2^24*A

theorem parts_of {r : DF} (o : Ok r) : |real r.hi| ≤ (1+1/2^23) * |dv r| ∧ |real r.lo| ≤ 1/2^23 * |dv r| := by
  have s := o.small
  have t1 := abs_add_le (dv r) (-real r.lo)
  rw [abs_neg, show dv r + -real r.lo = real r.hi by unfold dv; ring] at t1
  have := abs_nonneg (real r.lo)
  constructor <;> norm_num [-abs_nonneg] at * <;> linarith

theorem Fit.of_ok {r : DF} {A B : ℝ} (o : Ok r) (h : |dv r| ≤ B) (le : B*(1+1/2^22) ≤ A) (B0 : 0 ≤ B) :
    Fit A r := by
  have p := parts_of o
  have s := o.small
  refine ⟨o.hi, o.lo, ?_, ?_⟩ <;> crunch

/-- `FastTwoSum` in any order. -/
theorem fast_any {a b : W} (ha : finite a) (hb : finite b) (h : |real a| + |real b| ≤ 2^98) :
    finite (asif_df_fast2sum a b).hi ∧ finite (asif_df_fast2sum a b).lo ∧
    |dv (asif_df_fast2sum a b) - (real a + real b)| ≤ (1/2^24+1/2^44) * |real b| + 1/2^45 * |real a| ∧
    |real (asif_df_fast2sum a b).hi| ≤ (1 + 1/2^23) * (|real a| + |real b|) ∧
    |real (asif_df_fast2sum a b).lo| ≤ 1/2^22 * (|real a| + |real b|) := by
  have big : (2:ℝ)^98 ≤ 2^100 / 4 := by norm_num
  have t := abs_add_le (real a) (real b)
  have ab0 := abs_nonneg (real a + real b)
  have a0 := abs_nonneg (real a)
  have b0 := abs_nonneg (real b)
  obtain ⟨fs, es⟩ := add_real ha hb (by linarith)
  have S := abs_near es
  have e1 : |real (fadd a b) - (real a + real b)| ≤ (1/2^24+1/2^47) * |real a + real b| := by
    norm_num [-abs_mul, -abs_nonneg] at S es ⊢; linarith [abs_nonneg (real a + real b)]
  have z1 : |real (fadd a b) - real a| ≤ |real b| + (1/2^24+1/2^47) * |real a + real b| := by
    have := abs_add_le (real b) (real (fadd a b) - (real a + real b))
    rw [show real b + (real (fadd a b) - (real a + real b)) = real (fadd a b) - real a by ring] at this
    linarith
  obtain ⟨fz, ez⟩ := add_real fs (finite_neg ha) (by
    change |_ + real (fneg a)| ≤ _
    rw [real_neg, ← sub_eq_add_neg]; norm_num [-abs_mul, -abs_nonneg] at z1 h t ⊢; linarith)
  change finite (fsub (fadd a b) a) at fz
  change |real (fsub (fadd a b) a) - (_ + real (fneg a))| ≤ 1/2^24 * |real (fsub (fadd a b) a)| at ez
  rw [real_neg, ← sub_eq_add_neg] at ez
  have Z := abs_near ez
  have e2 : |real (fsub (fadd a b) a) - (real (fadd a b) - real a)| ≤
      (1/2^24 + 1/2^47) * (|real b| + 1/2^23 * |real a + real b|) := by
    norm_num [-abs_mul, -abs_nonneg] at Z ez z1 ⊢; linarith
  have w1 : |real b - real (fsub (fadd a b) a)| ≤ (1/2^24+1/2^47) * |real a + real b| +
      (1/2^24 + 1/2^47) * (|real b| + 1/2^23 * |real a + real b|) := by
    have := abs_add_le (-(real (fadd a b) - (real a + real b)))
      (-(real (fsub (fadd a b) a) - (real (fadd a b) - real a)))
    rw [abs_neg, abs_neg, show -(real (fadd a b) - (real a + real b)) +
      -(real (fsub (fadd a b) a) - (real (fadd a b) - real a)) =
        real b - real (fsub (fadd a b) a) by ring] at this
    linarith
  obtain ⟨fe, ee⟩ := add_real hb (finite_neg fz) (by
    change |_ + real (fneg _)| ≤ _
    rw [real_neg, ← sub_eq_add_neg]; norm_num [-abs_mul, -abs_nonneg] at w1 h t ⊢; linarith)
  change finite (fsub b (fsub (fadd a b) a)) at fe
  change |real (fsub b (fsub (fadd a b) a)) - (_ + real (fneg _))| ≤
    1/2^24 * |real (fsub b (fsub (fadd a b) a))| at ee
  rw [real_neg, ← sub_eq_add_neg] at ee
  have E := abs_near ee
  refine ⟨fs, fe, ?_, ?_, ?_⟩
  · change |real (fadd a b) + real (fsub b (fsub (fadd a b) a)) - (real a + real b)| ≤ _
    have := abs_add_le (real (fsub b (fsub (fadd a b) a)) - (real b - real (fsub (fadd a b) a)))
      (-(real (fsub (fadd a b) a) - (real (fadd a b) - real a)))
    rw [abs_neg, show real (fsub b (fsub (fadd a b) a)) - (real b - real (fsub (fadd a b) a)) +
      -(real (fsub (fadd a b) a) - (real (fadd a b) - real a)) =
        real (fadd a b) + real (fsub b (fsub (fadd a b) a)) - (real a + real b) by ring] at this
    norm_num [-abs_mul, -abs_nonneg] at this E ee e2 w1 t ⊢; linarith
  · change |real (fadd a b)| ≤ _
    norm_num [-abs_mul, -abs_nonneg] at S es t ⊢; linarith
  · change |real (fsub b (fsub (fadd a b) a))| ≤ _
    norm_num [-abs_mul, -abs_nonneg] at E ee w1 t ⊢; linarith

theorem mul_le_abs {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x*y| ≤ A*B := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- The last step of a product: `p` is large and `l` is small. -/
theorem join_parts {p l : W} {X Y : ℝ} (fp : finite p) (fl : finite l) (hp : |real p| ≤ (1+1/2^20)*X)
    (hl : |real l| ≤ Y) (Y1 : Y ≤ 1/2^22*X) (X1 : X ≤ 2^62) (X0 : 0 ≤ X) :
    Fit (X*(1+1/2^19)) (asif_df_fast2sum p l) ∧
      (dv (asif_df_fast2sum p l) = real p + real l ∨ (|real p| ≤ |real l| ∧
        |dv (asif_df_fast2sum p l) - (real p + real l)| ≤ (1/2^24+1/2^43) * |real l|)) := by
  have t := abs_add_le (real p) (real l)
  have l0 := abs_nonneg (real l)
  rcases le_total |real l| |real p| with ord | ord
  · obtain ⟨o, e⟩ := fast_real fp fl (by crunch) ord
    refine ⟨Fit.of_ok (B := (1+1/2^20+1/2^22)*X) o ?_ ?_ (by positivity), .inl e⟩
    · rw [e]; crunch
    · crunch
  · obtain ⟨f1, f2, e, h, k⟩ := fast_any fp fl (by crunch)
    refine ⟨⟨f1, f2, ?_, ?_⟩, .inr ⟨ord, ?_⟩⟩ <;> crunch

/-- `asif_df_mul_f` within `2.02*2^-48` of the largest product. -/
theorem mulf_fit {r : DF} {q : W} {A Q : ℝ} (h : Fit A r) (fq : finite q) (hq : |real q| ≤ Q)
    (lo : 1/2^60 ≤ A*Q) (hi : A*Q ≤ 2^60) : Fit (A*Q*(1+1/2^19)) (asif_df_mul_f r q) ∧
      |dv (asif_df_mul_f r q) - dv r*real q| ≤ (2+1/2^6)/2^48*(A*Q) := by
  have M := mul_le_abs h.big hq
  have N := mul_le_abs h.small hq
  rw [mul_assoc] at N
  have m0 := abs_nonneg (real r.hi*real q)
  obtain ⟨f1, f2, s, p1, p2⟩ := prod_real h.hi fq (M.trans (by crunch))
  have t := abs_add_le (real r.lo*real q) (real (asif_df_2prod r.hi q).lo)
  obtain ⟨f3, e3⟩ := fma_real h.lo fq f2 (by crunch)
  have n3 := abs_near e3
  have n1 := abs_near p1
  have back := abs_near (x := real r.hi*real q) (y := real (asif_df_2prod r.hi q).hi)
    (le_of_eq_of_le (abs_sub_comm _ _) p1)
  have d1 : dv (asif_df_2prod r.hi q) = real (asif_df_2prod r.hi q).hi + real (asif_df_2prod r.hi q).lo := rfl
  unfold asif_df_mul_f
  dsimp only
  generalize asif_df_2prod r.hi q = P at *
  generalize fmaf r.lo q P.lo = l at *
  rw [show dv r*real q = real r.hi*real q + real r.lo*real q by unfold dv; ring]
  generalize real r.hi*real q = m at *
  generalize real r.lo*real q = n at *
  generalize A*Q = X at *
  have ll : |real l| ≤ (2+1/2^8)/2^24*X := by clear back; crunch
  obtain ⟨F, c⟩ := join_parts (X := X) (Y := (2+1/2^8)/2^24*X) f1 f3 (by crunch) ll (by crunch)
    (by crunch) (by crunch)
  refine ⟨F, ?_⟩
  have t1 := abs_add_le (dv P - m) (real l - (n + real P.lo))
  have t2 := abs_add_le (dv (asif_df_fast2sum P.hi l) - (real P.hi + real l))
    (dv P - m + (real l - (n + real P.lo)))
  rw [show dv (asif_df_fast2sum P.hi l) - (real P.hi + real l) + (dv P - m + (real l - (n + real P.lo))) =
    dv (asif_df_fast2sum P.hi l) - (m + n) by rw [d1]; ring] at t2
  clear d1
  rcases c with c | ⟨c, d⟩
  · rw [c, _root_.sub_self, abs_zero] at t2
    rw [c]
    clear back
    crunch
  · crunch

/-- `asif_df_mul` within `6.1*2^-48` of the largest product. -/
theorem mul_fit {r s : DF} {A B : ℝ} (h : Fit A r) (g : Fit B s) (lo : 1/2^60 ≤ A*B) (hi : A*B ≤ 2^60) :
    Fit (A*B*(1+1/2^19)) (asif_df_mul r s) ∧
      |dv (asif_df_mul r s) - dv r*dv s| ≤ (6+1/2^4)/2^48*(A*B) := by
  have M := mul_le_abs h.big g.big
  have N1 := mul_le_abs h.small g.big
  have N2 := mul_le_abs h.big g.small
  have N3 := mul_le_abs h.small g.small
  rw [show (1+1/2^9)/2^24*A*B = (1+1/2^9)/2^24*(A*B) by ring] at N1
  rw [show A*((1+1/2^9)/2^24*B) = (1+1/2^9)/2^24*(A*B) by ring] at N2
  rw [show (1+1/2^9)/2^24*A*((1+1/2^9)/2^24*B) = ((1+1/2^9)/2^24)^2*(A*B) by ring] at N3
  have m0 := abs_nonneg (real r.hi*real s.hi)
  obtain ⟨f1, f2, s0, p1, p2⟩ := prod_real h.hi g.hi (M.trans (by crunch))
  have t := abs_add_le (real r.lo*real s.hi) (real (asif_df_2prod r.hi s.hi).lo)
  obtain ⟨f3, e3⟩ := fma_real h.lo g.hi f2 (by crunch)
  have n3 := abs_near e3
  have n1 := abs_near p1
  have back := abs_near (x := real r.hi*real s.hi) (y := real (asif_df_2prod r.hi s.hi).hi)
    (le_of_eq_of_le (abs_sub_comm _ _) p1)
  have d1 : dv (asif_df_2prod r.hi s.hi) =
    real (asif_df_2prod r.hi s.hi).hi + real (asif_df_2prod r.hi s.hi).lo := rfl
  unfold asif_df_mul
  dsimp only
  generalize asif_df_2prod r.hi s.hi = P at *
  generalize fmaf r.lo s.hi P.lo = k at *
  have t' := abs_add_le (real r.hi*real s.lo) (real k)
  have kk : |real k| ≤ (2+1/2^8)/2^24*(A*B) := by
    generalize A*B = X at *; clear back; crunch
  obtain ⟨f4, e4⟩ := fma_real h.hi g.lo f3 (by generalize A*B = X at *; crunch)
  have n4 := abs_near e4
  generalize fmaf r.hi s.lo k = l at *
  rw [show dv r*dv s = real r.hi*real s.hi + real r.lo*real s.hi + real r.hi*real s.lo +
    real r.lo*real s.lo by unfold dv; ring]
  generalize real r.hi*real s.hi = m at *
  generalize real r.lo*real s.hi = n at *
  generalize real r.hi*real s.lo = o at *
  generalize real r.lo*real s.lo = z at *
  generalize A*B = X at *
  have ll : |real l| ≤ (3+1/2^7)/2^24*X := by clear back; crunch
  obtain ⟨F, c⟩ := join_parts (X := X) (Y := (3+1/2^7)/2^24*X) f1 f4 (by crunch) ll (by crunch)
    (by crunch) (by crunch)
  refine ⟨F, ?_⟩
  have t1 := abs_add_le (dv P - m) (real k - (n + real P.lo))
  have t2 := abs_add_le (dv P - m + (real k - (n + real P.lo))) (real l - (o + real k))
  have t3 := abs_add_le (dv P - m + (real k - (n + real P.lo)) + (real l - (o + real k))) (-z)
  have t4 := abs_add_le (dv (asif_df_fast2sum P.hi l) - (real P.hi + real l))
    (dv P - m + (real k - (n + real P.lo)) + (real l - (o + real k)) + -z)
  rw [abs_neg] at t3
  rw [show dv (asif_df_fast2sum P.hi l) - (real P.hi + real l) +
    (dv P - m + (real k - (n + real P.lo)) + (real l - (o + real k)) + -z) =
    dv (asif_df_fast2sum P.hi l) - (m + n + o + z) by rw [d1]; ring] at t4
  clear d1
  rcases c with c | ⟨c, d⟩
  · rw [c, _root_.sub_self, abs_zero] at t4
    rw [c]
    clear back
    crunch
  · crunch

/-- `asif_df_add` within `3.02*2^-48` of the sum of the sizes. -/
theorem add_fit {r s : DF} {A B : ℝ} (h : Fit A r) (g : Fit B s) (lo : 1/2^60 ≤ A+B) (hi : A+B ≤ 2^60) :
    Fit ((A+B)*(1+1/2^19)) (asif_df_add r s) ∧
      |dv (asif_df_add r s) - (dv r + dv s)| ≤ (3+1/2^6)/2^48*(A+B) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨g1, g2, g3, g4⟩ := g
  have r0 := abs_nonneg (real r.hi)
  have r1 := abs_nonneg (real s.hi)
  have T1 := abs_add_le (real r.hi) (real s.hi)
  have T2 := abs_add_le (real r.lo) (real s.lo)
  obtain ⟨o1, e1⟩ := two_real h1 g1 (by crunch)
  obtain ⟨o2, e2⟩ := two_real h2 g2 (by crunch)
  unfold asif_df_add
  dsimp only
  have d0 : dv r + dv s = (real r.hi + real s.hi) + (real r.lo + real s.lo) := by unfold dv; ring
  rw [d0, ← e1, ← e2]
  have H1 : |dv (asif_df_2sum r.hi s.hi)| ≤ A + B := by rw [e1]; linarith
  have H2 : |dv (asif_df_2sum r.lo s.lo)| ≤ (1+1/2^9)/2^24*(A+B) := by rw [e2]; linarith
  clear d0 e1 e2 T1 T2 r0 r1 h3 h4 g3 g4
  generalize asif_df_2sum r.hi s.hi = S at *
  generalize asif_df_2sum r.lo s.lo = T at *
  generalize A+B = X at *
  have p1 := parts_of o1
  have p2 := parts_of o2
  have q1 := o1.small
  have q2 := o2.small
  have dS : dv S = real S.hi + real S.lo := rfl
  have dT : dv T = real T.hi + real T.lo := rfl
  have t3 := abs_add_le (real S.lo) (real T.hi)
  have Sh : |real S.hi| ≤ (1+1/2^23)*X := by clear p2 q2; crunch
  have Th : |real T.hi| ≤ (1+1/2^9+1/2^20)/2^24*X := by clear p1 q1; crunch
  obtain ⟨f1, d1⟩ := add_real o1.lo o2.hi (by clear p1 p2; crunch)
  have n1 := abs_near d1
  generalize fadd S.lo T.hi = U at *
  have Sl0 := abs_nonneg (real S.lo)
  have Tl0 := abs_nonneg (real T.lo)
  have Uh : |real U| ≤ (2+1/2^8)/2^24*X := by clear p1 p2 q2; crunch
  have D1 : |real U - (real S.lo + real T.hi)| ≤ (2+1/2^8)/2^48*X := by crunch
  have Tl : |real T.lo| ≤ (1+1/2^8)/2^48*X := by crunch
  -- The first normalization.
  have stage1 : finite (asif_df_fast2sum S.hi U).hi ∧ finite (asif_df_fast2sum S.hi U).lo ∧
      |real (asif_df_fast2sum S.hi U).hi| ≤ (1+1/2^20)*X ∧
      |real (asif_df_fast2sum S.hi U).lo| ≤ (1+1/2^18)/2^24*X ∧
      |real (asif_df_fast2sum S.hi U).lo| ≤ 1/2^23 * |real (asif_df_fast2sum S.hi U).hi| + 1/2^44*X ∧
      |dv (asif_df_fast2sum S.hi U) + real T.lo - (dv S + dv T)| ≤ (2+1/2^7)/2^48*X := by
    have t4 := abs_add_le (real S.hi) (real U)
    rcases le_total |real U| |real S.hi| with ord | ord
    · obtain ⟨o, e⟩ := fast_real o1.hi f1 (by crunch) ord
      have p := parts_of o
      have q := o.small
      rw [e] at p
      have h0 := abs_nonneg (real (asif_df_fast2sum S.hi U).hi)
      refine ⟨o.hi, o.lo, by crunch, by crunch, by crunch, ?_⟩
      rw [e, dS, dT, show real S.hi + real U + real T.lo - (real S.hi + real S.lo + (real T.hi + real T.lo)) =
        real U - (real S.lo + real T.hi) by ring]
      crunch
    · obtain ⟨g1, g2, e, a, b⟩ := fast_any o1.hi f1 (by crunch)
      have h0 := abs_nonneg (real (asif_df_fast2sum S.hi U).hi)
      refine ⟨g1, g2, by crunch, by crunch, by crunch, ?_⟩
      have t5 := abs_add_le (dv (asif_df_fast2sum S.hi U) - (real S.hi + real U))
        (real U - (real S.lo + real T.hi))
      rw [show dv (asif_df_fast2sum S.hi U) - (real S.hi + real U) + (real U - (real S.lo + real T.hi)) =
        dv (asif_df_fast2sum S.hi U) + real T.lo - (dv S + dv T) by rw [dS, dT]; ring] at t5
      -- Here the high words cancel.
      have s1 : |real S.lo| ≤ 1/2^40*X := by crunch
      have u1 : |real U| ≤ (1+1/2^9+1/2^14)/2^24*X := by crunch
      have d2 : |real U - (real S.lo + real T.hi)| ≤ (1+1/2^9+1/2^13)/2^48*X := by clear D1; crunch
      clear D1 s1 Uh p1 p2 q1 q2 n1 d1 t3
      crunch
  generalize asif_df_fast2sum S.hi U = V at *
  obtain ⟨v1, v2, v3, v4, v6, v5⟩ := stage1
  clear D1 Uh p1 p2 q1 q2 n1 d1 t3 Sh Th H1 H2 dS dT
  have dV : dv V = real V.hi + real V.lo := rfl
  have t6 := abs_add_le (real V.lo) (real T.lo)
  obtain ⟨f2, d2⟩ := add_real v2 o2.lo (by crunch)
  have n2 := abs_near d2
  generalize fadd V.lo T.lo = N at *
  have Nh : |real N| ≤ (1+1/2^16)/2^24*X := by crunch
  have X0 : 0 ≤ X := by crunch
  obtain ⟨F, c⟩ := join_parts (X := X) (Y := (1+1/2^16)/2^24*X) v1 f2 (by crunch) Nh (by crunch)
    (by crunch) X0
  refine ⟨F, ?_⟩
  have t7 := abs_add_le (real N - (real V.lo + real T.lo)) (dv V + real T.lo - (dv S + dv T))
  have t8 := abs_add_le (dv (asif_df_fast2sum V.hi N) - (real V.hi + real N))
    (real N - (real V.lo + real T.lo) + (dv V + real T.lo - (dv S + dv T)))
  rw [show dv (asif_df_fast2sum V.hi N) - (real V.hi + real N) +
    (real N - (real V.lo + real T.lo) + (dv V + real T.lo - (dv S + dv T))) =
    dv (asif_df_fast2sum V.hi N) - (dv S + dv T) by rw [dV]; ring] at t8
  clear dV
  rcases c with c | ⟨c, d⟩
  · rw [c, _root_.sub_self, abs_zero] at t8
    rw [c]
    crunch
  · have : |real N| ≤ 1/2^42*X := by clear t7 t8 v5 d; crunch
    crunch

theorem cast_facts {n : ℕ} {a q : ℚ} (x0 : 1/2^60 ≤ a*q) (x1 : a*q ≤ 2^60) (c1 : (n:ℚ)/2^149 + a*q*(1+1/2^19) ≤ 2^60) :
    (0:ℝ) ≤ (((n:ℚ)/2^149 : ℚ) : ℝ) ∧ (1:ℝ)/2^60 ≤ a*q ∧ (a:ℝ)*q ≤ 2^60 ∧
    (((n:ℚ)/2^149 : ℚ) : ℝ) + a*q*(1+1/2^19) ≤ 2^60 := by
  have a0 := (Rat.cast_le (K := ℝ)).mpr x0
  have a1 := (Rat.cast_le (K := ℝ)).mpr x1
  have a2 := (Rat.cast_le (K := ℝ)).mpr c1
  push_cast at a0 a1 a2 ⊢
  exact ⟨by positivity, by linarith, by linarith, by linarith⟩

theorem cast_size (n : ℕ) : (n:ℝ)/2^149 = (((n:ℚ)/2^149 : ℚ) : ℝ) := by
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]

/-- Horner's scheme. `f` multiplies by the argument. -/
theorem horner_near {f : DF → DF} {x : ℝ} {Q m : ℚ} (hx : |x| ≤ Q*(1+1/2^20))
    (hf : ∀ {r : DF} {A : ℝ}, Fit A r → 1/2^60 ≤ A*Q → A*Q ≤ 2^60 →
      Fit (A*Q*(1+1/2^19)) (f r) ∧ |dv (f r) - dv r*x| ≤ m/2^48*(A*Q))
    {l : List DF} (ne : l ≠ []) (ok : (reach Q m l).1 = true) :
    Fit ((reach Q m l).2.1 : ℝ) (horner f l) ∧ |dv (horner f l) - poly l x| ≤ ((reach Q m l).2.2 : ℝ) := by
  induction l with
  | nil => exact absurd rfl ne
  | cons c l ih =>
    have word (h : wordsOk c = true) : Fit ((((val c.hi).natAbs : ℚ)/2^149 : ℚ) : ℝ) c := by
      simp only [wordsOk, Bool.and_eq_true, decide_eq_true_eq] at h
      have e : ((((val c.hi).natAbs : ℚ)/2^149 : ℚ) : ℝ) = |real c.hi| := by
        unfold real
        rw [abs_div, abs_int, abs_of_pos (by positivity : (0:ℝ) < 2^149)]; push_cast; rfl
      have n := natAbs_real h.2
      have n : |real c.lo| ≤ 1/2^24 * |real c.hi| := n
      rw [e]
      refine ⟨h.1.1, h.1.2, le_rfl, n.trans ?_⟩
      exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    cases l with
    | nil =>
      simp only [reach, horner, poly] at ok ⊢
      exact ⟨word ok, by simp⟩
    | cons d l =>
      have ih := ih (by simp)
      simp only [reach, Bool.and_eq_true, decide_eq_true_eq] at ok ih ⊢
      generalize hR : reach Q m (d::l) = R at *
      obtain ⟨⟨⟨⟨ok, w⟩, x0⟩, x1⟩, c1⟩ := ok
      obtain ⟨F, e⟩ := ih ok
      have w := word w
      obtain ⟨s0, x0, x1, c1⟩ := cast_facts x0 x1 c1
      have hs := cast_size (val c.hi).natAbs
      obtain ⟨G, g⟩ := hf F x0 x1
      obtain ⟨H, h⟩ := add_fit w G (by
        have : (0:ℝ) ≤ R.2.1*Q*(1/2^19) := by have : (0:ℝ) ≤ R.2.1*Q := le_trans (by positivity) x0
                                              positivity
        linarith) c1
      have hh : horner f (c::d::l) = asif_df_add c (f (horner f (d::l))) := rfl
      have hp : poly (c::d::l) x = dv c + x*poly (d::l) x := rfl
      rw [hh, hp]
      generalize horner f (d::l) = p at *
      generalize poly (d::l) x = P at *
      generalize ((((val c.hi).natAbs : ℚ)/2^149 : ℚ) : ℝ) = s at *
      constructor
      · push_cast; rw [hs]; exact H
      · push_cast; rw [hs]
        have t1 := abs_add_le (dv (asif_df_add c (f p)) - (dv c + dv (f p))) (dv (f p) - dv p*x)
        have t2 := abs_add_le (dv (asif_df_add c (f p)) - (dv c + dv (f p)) + (dv (f p) - dv p*x))
          ((dv p - P)*x)
        rw [show dv (asif_df_add c (f p)) - (dv c + dv (f p)) + (dv (f p) - dv p*x) + (dv p - P)*x =
          dv (asif_df_add c (f p)) - (dv c + x*P) by ring] at t2
        have k := mul_le_abs e hx
        linarith

end

/-! ### Pieces -/

section
open AsIf AsIf.Erf AsIf.MathCore AsIf.EFT.Lane Poly

theorem half_eq (L : ℤ) : half L = 2^(-126-L).toNat/2^24 := by
  unfold half AsIf.Exp.gapOf
  rw [show ((524 + (-126-L).toNat : ℕ) : ℤ) - 548 = ((-126-L).toNat : ℤ) - (24 : ℕ) by push_cast; ring,
    zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]

/-- **A piece of a sweep.** The polynomial `L` of `m-o` is within `e1` of `f m`, and `V` within `e2`. No midpoint
lies between them, so the word nearest to `2^E*V` is the word nearest to `2^E*f m`. The ends of the piece, or `j`
itself, bound `f m`. -/
theorem piece_between {L : List ℤ} {U need : ℕ} {o E : ℤ} {u : Piece} (ok : u.ok L U o E need = true) {f : ℕ → ℝ}
    {e1 e2 : ℝ} (near : ∀ m, u.band.lo ≤ m → m < u.band.lo+u.band.n → |ev L ((m:ℤ)-o : ℤ)/2^U - f m| ≤ e1)
    (room : e1 + e2 ≤ need/2^(60+u.g)) {m : ℕ} (lo : u.band.lo ≤ m) (hi : m < u.band.lo+u.band.n)
    (skip : m ∉ u.band.skip) (least : f u.band.lo ≤ f m ∨ f u.band.last ≤ f m)
    (most : f m ≤ f u.band.lo ∨ f m ≤ f u.band.last ∨ f m*2^u.j ≤ 2)
    {V : ℝ} (hV : |V - f m| ≤ e2) {y : BitVec 32} (N : Nearest (2^E*V) y) : Nearest (2^E*f m) y := by
  simp only [Piece.ok, Arc.evalI_eq, between, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨h, j28⟩, n0⟩, big⟩, small⟩, a1, a2⟩, b1, b2⟩, clear⟩ := ok
  have far := fun z hz => Band.clear_sound clear lo hi skip (z := z) hz
  have e10 : 0 ≤ e1 := (abs_nonneg _).trans (near m lo hi)
  have e20 : 0 ≤ e2 := (abs_nonneg _).trans hV
  have PU : (0:ℝ) < 2^U := by positivity
  have PJ : (0:ℝ) < 2^u.j := by positivity
  have s28 : (need:ℝ)/2^(60+u.g)*2^u.j ≤ 1/2^28 := by
    have : (need:ℝ)*2^(u.j+28) ≤ 2^(60+u.g) := by exact_mod_cast small
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← pow_add, one_mul]
    exact this
  -- The ends of the piece.
  have low {a : ℤ} (h : (2^28-1)*((2^(U-u.j-28) : ℕ) : ℤ) ≤ a) : 1-1/2^28 ≤ (a:ℝ)/2^U*2^u.j := by
    have h : ((2:ℝ)^28-1)*2^(U-u.j-28) ≤ a := by exact_mod_cast h
    rw [div_mul_eq_mul_div, le_div_iff₀ PU]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h PJ.le)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le j28
    rw [show u.j+28+d-u.j-28 = d by omega, pow_add, pow_add]
    ring
  have high {a : ℤ} (h : a ≤ (2^28+1)*((2^(U-u.j-27) : ℕ) : ℤ)) : (a:ℝ)/2^U*2^u.j ≤ 2*(1+1/2^28) := by
    have h : (a:ℝ) ≤ ((2:ℝ)^28+1)*2^(U-u.j-27) := by exact_mod_cast h
    rw [div_mul_eq_mul_div, div_le_iff₀ PU]
    refine (mul_le_mul_of_nonneg_right h PJ.le).trans (le_of_eq ?_)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le j28
    rw [show u.j+28+d-u.j-27 = d+1 by omega, pow_add, pow_add, pow_add]
    ring
  have scaled {k : ℕ} (h : |ev L ((k:ℤ)-o : ℤ)/2^U - f k| ≤ e1) :
      |(eval L ((k:ℤ)-o) : ℝ)/2^U*2^u.j - f k*2^u.j| ≤ 1/2^28 := by
    rw [ev_int] at h
    rw [← sub_mul, abs_mul, abs_of_pos PJ]
    refine (mul_le_mul_of_nonneg_right (h.trans ?_) PJ.le).trans s28
    linarith
  have na := abs_le.mp (scaled (near u.band.lo le_rfl (by omega)))
  have nb := abs_le.mp (scaled (near u.band.last (by unfold Band.last; omega) (by unfold Band.last; omega)))
  have nm := near m lo hi
  rw [ev_int] at nm
  have a1 := low a1
  have a2 := high a2
  have b1 := low b1
  have b2 := high b2
  have both : 1-1/2^27 ≤ f m*2^u.j ∧ f m*2^u.j ≤ 2*(1+1/2^27) := by
    obtain ⟨na1, na2⟩ := na
    obtain ⟨nb1, nb2⟩ := nb
    clear near scaled low high s28 room
    constructor
    · rcases least with p | p <;> have p := mul_le_mul_of_nonneg_right p PJ.le <;> linarith
    · rcases most with p | p | p
      · have p := mul_le_mul_of_nonneg_right p PJ.le; linarith
      · have p := mul_le_mul_of_nonneg_right p PJ.le; linarith
      · linarith
  have hV2 : |V*2^u.j - f m*2^u.j| ≤ 1/2^28 := by
    rw [← sub_mul, abs_mul, abs_of_pos PJ]
    refine (mul_le_mul_of_nonneg_right (hV.trans ?_) PJ.le).trans s28
    linarith
  have hV2 := abs_le.mp hV2
  have split (v : ℝ) : (2:ℝ)^E*v = 2^(E-u.j)*(v*2^u.j) := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast]; field_simp
  rw [split] at N ⊢
  refine nearest_of_sides N (by norm_num at *; linarith) (by norm_num at *; linarith) (by norm_num at *; linarith)
    (by norm_num at *; linarith) fun z hz => ?_
  have f := far z hz
  have c := clear
  simp only [Band.clear, Bool.and_eq_true, Nat.ble_eq] at c
  have eU : u.band.e ≤ U := c.1.1.1
  have hU : u.band.h ≤ u.band.e := by have := c.1.1.2; omega
  have f : (u.band.D:ℝ)*2^(U-u.band.e) ≤ |(eval L ((m:ℤ)-o) : ℝ) - z*2^(U-u.band.h)| := by
    have := (Int.ofNat_le.mpr f)
    rw [Int.natCast_natAbs] at this
    exact_mod_cast this
  have g1 : (2:ℝ)^U = 2^(U-u.band.e)*2^u.band.e := by rw [← pow_add]; congr 1; omega
  have g2 : (2:ℝ)^U = 2^(U-u.band.h)*2^u.band.h := by rw [← pow_add]; congr 1; omega
  have f : (u.band.D:ℝ)/2^u.band.e ≤ |(eval L ((m:ℤ)-o) : ℝ)/2^U - z/2^u.band.h| := by
    have e : (eval L ((m:ℤ)-o) : ℝ)/2^U - z/2^u.band.h = ((eval L ((m:ℤ)-o) : ℝ) - z*2^(U-u.band.h))/2^U := by
      rw [sub_div]; congr 1; rw [g2]; field_simp
    rw [e, abs_div, abs_of_pos PU]
    calc (u.band.D:ℝ)/2^u.band.e = u.band.D*2^(U-u.band.e)/2^U := by rw [g1]; field_simp
      _ ≤ _ := by gcongr
  have room : e1 + e2 < (u.band.D:ℝ)/2^u.band.e := by
    refine lt_of_le_of_lt room ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast big
  -- The midpoint in the units of the piece.
  have e : (z:ℝ)*half (E-u.j) = z/2^u.band.h*2^u.j := by
    rw [half_eq, show (2:ℝ)^24 = 2^u.band.h*2^(-126-(E-u.j)).toNat/2^u.j by
      rw [← pow_add, h, pow_add]; field_simp]
    field_simp
  rw [e]
  have nm := abs_le.mp nm
  have hV := abs_le.mp hV
  rcases le_total 0 ((eval L ((m:ℤ)-o) : ℝ)/2^U - z/2^u.band.h) with pos | neg
  · rw [abs_of_nonneg pos] at f
    left
    constructor <;> apply mul_lt_mul_of_pos_right _ PJ <;> linarith [nm.1, nm.2, hV.1, hV.2]
  · rw [abs_of_nonpos neg] at f
    right; left
    constructor <;> apply mul_lt_mul_of_pos_right _ PJ <;> linarith [nm.1, nm.2, hV.1, hV.2]

/-- The same for a monotone function. -/
theorem piece_nearest {L : List ℤ} {U need : ℕ} {o E : ℤ} {u : Piece} (ok : u.ok L U o E need = true) {f : ℕ → ℝ}
    {e1 e2 : ℝ} (near : ∀ m, u.band.lo ≤ m → m < u.band.lo+u.band.n → |ev L ((m:ℤ)-o : ℤ)/2^U - f m| ≤ e1)
    (room : e1 + e2 ≤ need/2^(60+u.g)) {m : ℕ} (lo : u.band.lo ≤ m) (hi : m < u.band.lo+u.band.n)
    (skip : m ∉ u.band.skip) (mono : (f u.band.lo ≤ f m ∧ f m ≤ f u.band.last) ∨ (f u.band.last ≤ f m ∧ f m ≤ f u.band.lo))
    {V : ℝ} (hV : |V - f m| ≤ e2) {y : BitVec 32} (N : Nearest (2^E*V) y) : Nearest (2^E*f m) y :=
  piece_between ok near room lo hi skip (mono.imp And.left And.left)
    (by rcases mono with h | h; exacts [.inr (.inl h.2), .inl h.2]) hV N

/-- A listed input: the exact value lies between the midpoints next to `y`. -/
theorem inside_nearest {T : ℕ} {S R : ℤ} {y : BitVec 32} (h : inside T S R y.toNat = true) {v : ℝ}
    (near : |v - S/2^T| ≤ R/2^T) : Nearest v y := by
  simp only [inside, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨y0, y1⟩, T0⟩, lo⟩, hi⟩ := h
  have P : (0:ℝ) < 2^T := by positivity
  have c (i : ℕ) : cut i = ((mid i*2^(T-150) : ℕ) : ℤ)/2^T := by
    unfold cut
    rw [show (2:ℝ)^T = 2^150*2^(T-150) by rw [← pow_add]; congr 1; omega]
    push_cast; field_simp
  have near := abs_le.mp near
  have lo : ((((mid (y.toNat-1)*2^(T-150) : ℕ) : ℤ) : ℝ) + R)/2^T < S/2^T := by
    apply div_lt_div_of_pos_right _ P; exact_mod_cast lo
  have hi : ((S:ℝ) + R)/2^T < ((mid y.toNat*2^(T-150) : ℕ) : ℤ)/2^T := by
    apply div_lt_div_of_pos_right _ P; exact_mod_cast hi
  rw [add_div] at lo hi
  refine AsIfReal.nearest_between y1.le y0 ?_ ?_ <;> rw [c] <;> linarith [near.1, near.2]

end

end Erf
end AsIfReal
