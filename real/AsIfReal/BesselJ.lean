import AsIfReal.BesselITools
import AsIfReal.Pi

/-!
The Bessel functions of the first kind on real numbers: the power series, the differential equation, and
the amplitude and phase form from 8 to infinity. The energy lemma of `BesselI.lean` bounds the error of an
approximate solution `p*cos (x-φ) - q*sin (x-φ)`, so no asymptotic expansion is needed.
-/

namespace AsIfReal
open Real Set

/-- The Bessel function of the first kind of order `n`, by its power series (DLMF 10.2.2). -/
noncomputable def besselJ (n : ℕ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (-1)^k*(x/2)^(2*k+n)/(k.factorial*(k+n).factorial)

namespace BesselJ
open BesselI (F fact_pos F_step hasDerivAt_F)

set_option maxRecDepth 10000

/-! ### The power series -/

theorem term_eq (n k : ℕ) (x : ℝ) : (-1:ℝ)^k*(x/2)^(2*k+n)/(k.factorial*(k+n).factorial) =
    (x/2)^n*((-(x^2/4))^k/(k.factorial*(k+n).factorial)) := by
  rw [show -(x^2/4) = (-1)*(x/2)^2 by ring, mul_pow, ← pow_mul, pow_add]; ring

theorem besselJ_summable (n : ℕ) (x : ℝ) :
    Summable fun k : ℕ => (-1:ℝ)^k*(x/2)^(2*k+n)/(k.factorial*(k+n).factorial) :=
  ((BesselI.summable n (-(x^2/4))).mul_left ((x/2)^n)).congr fun k => (term_eq n k x).symm

theorem besselJ_eq (n : ℕ) (x : ℝ) : besselJ n x = (x/2)^n*F n (-(x^2/4)) := by
  unfold besselJ F
  rw [← tsum_mul_left]
  exact tsum_congr fun k => term_eq n k x

theorem besselJ_neg (n : ℕ) (x : ℝ) : besselJ n (-x) = (-1)^n*besselJ n x := by
  rw [besselJ_eq, besselJ_eq, show -x/2 = (-1)*(x/2) by ring, mul_pow, neg_sq]; ring

/-- `J_0` is 1 at 0, and the other orders vanish there. -/
theorem besselJ_at_zero (n : ℕ) : besselJ n 0 = if n = 0 then 1 else 0 := by
  have : F 0 0 = 1 := by
    have := BesselI.F_near 0 1 (z := 0) (by simp)
    simpa [sub_eq_zero] using this
  rcases n with _ | n <;> simp [besselJ_eq, this]

/-! ### The differential equation -/

theorem hasDerivAt_quarter (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ => F n (-(x^2/4))) (F (n+1) (-(x^2/4))*(-(x/2))) x := by
  have h := (hasDerivAt_F n (-(x^2/4))).comp x ((hasDerivAt_pow 2 x).div_const 4).neg
  exact h.congr_deriv (by push_cast; ring)

theorem hasDerivAt_besselJ (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (besselJ n) (-besselJ (n+1) x + n/x*besselJ n x) x := by
  have h : HasDerivAt (besselJ n) (n*(x/2)^(n-1)*(1/2)*F n (-(x^2/4)) + (x/2)^n*(F (n+1) (-(x^2/4))*(-(x/2)))) x := by
    rw [show besselJ n = fun y : ℝ => (y/2)^n*F n (-(y^2/4)) from funext fun y => besselJ_eq n y]
    exact (((hasDerivAt_id x).div_const 2).pow n).mul (hasDerivAt_quarter n x)
  refine h.congr_deriv ?_
  rw [besselJ_eq, besselJ_eq]
  rcases n with _ | n
  · simp; ring
  · rw [Nat.add_sub_cancel, pow_succ (x/2) (n+1), pow_succ (x/2) n]; field_simp; ring

theorem hasDerivAt_succ (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (besselJ (n+1)) (besselJ n x - (n+1)/x*besselJ (n+1) x) x := by
  refine (hasDerivAt_besselJ (n+1) hx).congr_deriv ?_
  rw [besselJ_eq, besselJ_eq, besselJ_eq, F_step n]
  push_cast
  rw [pow_succ (x/2) (n+1), pow_succ (x/2) n]
  field_simp
  ring

/-- `y` solves Bessel's equation of order `n` for positive numbers, and `y'` is its derivative. -/
def Solves (n : ℝ) (y y' : ℝ → ℝ) : Prop := ∀ x, 0 < x →
  HasDerivAt y (y' x) x ∧ HasDerivAt y' (-((1-n^2/x^2)*y x) - y' x/x) x

/-- `J_n` solves Bessel's equation. -/
theorem besselJ_solves (n : ℕ) : Solves n (besselJ n) (fun x => -besselJ (n+1) x + n/x*besselJ n x) := fun x hx => by
  refine ⟨hasDerivAt_besselJ n hx.ne', ?_⟩
  have d : HasDerivAt (fun y => -besselJ (n+1) y + n/y*besselJ n y) (-(besselJ n x - (n+1)/x*besselJ (n+1) x) +
      ((0*x - n*1)/x^2*besselJ n x + n/x*(-besselJ (n+1) x + n/x*besselJ n x))) x :=
    (hasDerivAt_succ n hx.ne').neg.add
      (((hasDerivAt_const x (n:ℝ)).div (hasDerivAt_id x) hx.ne').mul (hasDerivAt_besselJ n hx.ne'))
  refine d.congr_deriv ?_
  field_simp
  ring

/-- The equation in the usual form. -/
theorem Solves.equation {n : ℝ} {y y' : ℝ → ℝ} (h : Solves n y y') {x : ℝ} (hx : 0 < x) :
    x^2*deriv (deriv y) x + x*deriv y x + (x^2-n^2)*y x = 0 := by
  have e : deriv y =ᶠ[nhds x] y' := by
    filter_upwards [Ioi_mem_nhds hx] with z hz using (h z hz).1.deriv
  rw [e.deriv_eq, (h x hx).1.deriv, (h x hx).2.deriv]
  field_simp
  ring

theorem besselJ_equation (n : ℕ) {x : ℝ} (hx : 0 < x) :
    x^2*deriv (deriv (besselJ n)) x + x*deriv (besselJ n) x + (x^2-n^2)*besselJ n x = 0 :=
  (besselJ_solves n).equation hx

theorem hasDerivAt_J0 (x : ℝ) : HasDerivAt (besselJ 0) (-besselJ 1 x) x := by
  have e : besselJ 0 = fun x : ℝ => F 0 (-(x^2/4)) := funext fun y => by rw [besselJ_eq]; simp
  have h := hasDerivAt_quarter 0 x
  rw [← e] at h
  exact h.congr_deriv (by rw [besselJ_eq]; ring)

theorem hasDerivAt_J1 {x : ℝ} (hx : x ≠ 0) : HasDerivAt (besselJ 1) (besselJ 0 x - besselJ 1 x/x) x :=
  (hasDerivAt_succ 0 hx).congr_deriv (by push_cast; ring)

/-! ### Amplitude and phase -/

/-- `√(πx/2)*y` and its derivative. -/
noncomputable def lift (y : ℝ → ℝ) (x : ℝ) : ℝ := √(π/2)*(√x*y x)
noncomputable def lift' (y y' : ℝ → ℝ) (x : ℝ) : ℝ := √(π/2)*(√x*(y' x + y x/(2*x)))

theorem lift_deriv {n : ℝ} {y y' : ℝ → ℝ} (h : Solves n y y') {x : ℝ} (hx : 0 < x) :
    HasDerivAt (lift y) (lift' y y' x) x ∧
      HasDerivAt (lift' y y') (-((1+(1/4-n^2)/x^2)*lift y x)) x := by
  have r := sqrt_pos.mpr hx
  have r2 := sq_sqrt hx.le
  have w : HasDerivAt (fun x => √x) (√x/(2*x)) x := (hasDerivAt_sqrt hx.ne').congr_deriv (by
    rw [div_eq_div_iff (by positivity) (by positivity)]; nlinarith)
  have c : HasDerivAt (fun x : ℝ => y x/(2*x)) (y' x/(2*x) - y x/(2*x^2)) x := by
    have := (h x hx).1.div ((hasDerivAt_id x).const_mul 2) (by simp [hx.ne'])
    refine this.congr_deriv ?_
    simp only [id]; field_simp
  constructor
  · refine ((w.mul (h x hx).1).const_mul (√(π/2))).congr_deriv ?_
    unfold lift'; field_simp; ring
  · have s : HasDerivAt (fun x => y' x + y x/(2*x)) (-((1-n^2/x^2)*y x) - y' x/x + (y' x/(2*x) - y x/(2*x^2))) x := (h x hx).2.add c
    refine ((w.mul s).const_mul (√(π/2))).congr_deriv ?_
    unfold lift; field_simp; ring

/-- The approximate solution, and its derivative. -/
noncomputable def wave (p q : ℝ → ℝ) (φ x : ℝ) : ℝ := p x*cos (x-φ) - q x*sin (x-φ)

theorem wave_deriv {p q p1 q1 : ℝ → ℝ} {φ x : ℝ} (hp : HasDerivAt p (p1 x) x) (hq : HasDerivAt q (q1 x) x) :
    HasDerivAt (wave p q φ) (wave (fun x => p1 x - q x) (fun x => p x + q1 x) φ x) x := by
  have l : HasDerivAt (fun x => x-φ) 1 x := (hasDerivAt_id x).sub_const φ
  have hc := (hasDerivAt_cos (x-φ)).comp x l
  have hs := (hasDerivAt_sin (x-φ)).comp x l
  refine ((hp.mul hc).sub (hq.mul hs)).congr_deriv ?_
  unfold wave; simp only [Function.comp]; ring

/-- **The error of an amplitude and phase form.** The residuals of `p` and `q` are at most `ρ/x²`. -/
theorem wave_near {n : ℝ} {y y' : ℝ → ℝ} (hy : Solves n y y') (hn : |1/4-n^2| ≤ 3/4)
    {p q p1 q1 p2 q2 : ℝ → ℝ} {φ a b ρ : ℝ} (ha : 0 < a) (ρ0 : 0 ≤ ρ)
    (hp : ∀ x ∈ Icc a b, HasDerivAt p (p1 x) x) (hq : ∀ x ∈ Icc a b, HasDerivAt q (q1 x) x)
    (hp1 : ∀ x ∈ Icc a b, HasDerivAt p1 (p2 x) x) (hq1 : ∀ x ∈ Icc a b, HasDerivAt q1 (q2 x) x)
    (R : ∀ x ∈ Icc a b, |p2 x - 2*q1 x + (1/4-n^2)/x^2*p x| + |q2 x + 2*p1 x + (1/4-n^2)/x^2*q x| ≤ ρ/x^2)
    {x : ℝ} (hx : x ∈ Icc a b) :
    √((lift y x - wave p q φ x)^2 + (lift' y y' x - wave (fun x => p1 x - q x) (fun x => p x + q1 x) φ x)^2) ≤
      exp (3/8*(1/a-1/x))*(√((lift y a - wave p q φ a)^2 +
        (lift' y y' a - wave (fun x => p1 x - q x) (fun x => p x + q1 x) φ a)^2) + ρ*(1/a-1/x)) := by
  have pos : ∀ x ∈ Icc a b, 0 < x := fun x hx => lt_of_lt_of_le ha hx.1
  have dD : ∀ x ∈ Icc a b, HasDerivAt (fun x => lift y x - wave p q φ x)
      (lift' y y' x - wave (fun x => p1 x - q x) (fun x => p x + q1 x) φ x) x := fun x hx =>
    (lift_deriv hy (pos x hx)).1.sub (wave_deriv (hp x hx) (hq x hx))
  have dE : ∀ x ∈ Icc a b, HasDerivAt (fun x => lift' y y' x - wave (fun x => p1 x - q x) (fun x => p x + q1 x) φ x)
      (-((1+(1/4-n^2)/x^2)*(lift y x - wave p q φ x)) - wave (fun x => p2 x - 2*q1 x + (1/4-n^2)/x^2*p x)
        (fun x => q2 x + 2*p1 x + (1/4-n^2)/x^2*q x) φ x) x := fun x hx => by
    have d := (lift_deriv hy (pos x hx)).2.sub (wave_deriv (p := fun x => p1 x - q x) (q := fun x => p x + q1 x)
      (p1 := fun x => p2 x - q1 x) (q1 := fun x => p1 x + q2 x) (φ := φ) ((hp1 x hx).sub (hq x hx)) ((hp x hx).add (hq1 x hx)))
    refine d.congr_deriv ?_
    unfold wave; ring
  have e := BesselI.energy (G := fun x => -(1/x)) (g := fun x => 1/x^2) (β := 3/8) (ρ := ρ)
    (fun x hx => ((dD x hx).pow 2).add ((dE x hx).pow 2)) (fun x hx => ?_) (fun x _ => by positivity)
    (fun x _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num) ρ0 (fun x hx => ?_) hx
  · rwa [show -(1/x) - -(1/a) = 1/a-1/x by ring] at e
  · have x0 := (pos x hx).ne'
    exact ((hasDerivAt_inv x0).neg.congr_deriv (by simp)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by simp)
  · have x0 := pos x hx
    simp only [Pi.add_apply, Pi.pow_apply]
    have hr : |wave (fun x => p2 x - 2*q1 x + (1/4-n^2)/x^2*p x) (fun x => q2 x + 2*p1 x + (1/4-n^2)/x^2*q x) φ x| ≤ ρ/x^2 := by
      refine le_trans ?_ (R x hx)
      unfold wave
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
      · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
    generalize wave (fun x => p2 x - 2*q1 x + (1/4-n^2)/x^2*p x) (fun x => q2 x + 2*p1 x + (1/4-n^2)/x^2*q x) φ x = r at *
    generalize lift y x - wave p q φ x = d
    generalize lift' y y' x - wave (fun x => p1 x - q x) (fun x => p x + q1 x) φ x = e
    generalize 1/4-n^2 = κ at *
    have s := BesselI.abs_le_pair d e
    have S := sq_sqrt (show 0 ≤ d^2+e^2 by positivity)
    have S0 := sqrt_nonneg (d^2+e^2)
    have c1 : -(e*(r*x^2)) ≤ ρ*√(d^2+e^2) := by
      have r' : |r*x^2| ≤ ρ := by
        rw [abs_mul, abs_of_pos (show 0 < x^2 by positivity)]
        have := mul_le_mul_of_nonneg_right hr (show 0 ≤ x^2 by positivity)
        rwa [div_mul_cancel₀ _ (by positivity)] at this
      have := mul_le_mul s.2 r' (abs_nonneg _) S0
      rw [← abs_mul] at this
      linarith [neg_abs_le (e*(r*x^2))]
    have c2 : -(κ*(d*e)) ≤ 3/8*(d^2+e^2) := by
      have h1 : |d*e| ≤ (d^2+e^2)/2 := abs_le.mpr ⟨by nlinarith [sq_nonneg (d+e)], by nlinarith [sq_nonneg (d-e)]⟩
      have := mul_le_mul hn h1 (abs_nonneg _) (by norm_num)
      rw [← abs_mul] at this
      linarith [neg_abs_le (κ*(d*e))]
    have eq : (2:ℕ)*d^(2-1)*e + (2:ℕ)*e^(2-1)*(-((1+κ/x^2)*d) - r) = 2*(1/x^2)*(-(κ*(d*e)) + -(e*(r*x^2))) := by
      push_cast; field_simp; ring
    rw [eq]
    have g0 : 0 ≤ 2*(1/x^2) := by positivity
    have k : -(κ*(d*e)) + -(e*(r*x^2)) ≤ 3/8*(d^2+e^2) + ρ*√(d^2+e^2) := by linarith
    exact mul_le_mul_of_nonneg_left k g0

end BesselJ
end AsIfReal
