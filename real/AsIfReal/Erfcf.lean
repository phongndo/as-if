import AsIfReal.Erff
import AsIfReal.Asin
import AsIfReal.Atanpi
import AsIf.MathCore.ErfcfAll
import AsIf.MathCore.ErfcfWalk
import AsIf.MathCore.ErfcfFit
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
**The C function `as_if_erfcf_cr` rounds `erfc` correctly for every binary32 input.** `erfc` is `1 - erf`, and
`Erf.erfc_eq` relates it to the Gaussian integral.
-/

set_option autoImplicit false

namespace AsIfReal
open Real MeasureTheory Set Filter Topology
namespace Erf

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 20000

/-! ### The Mills ratio -/

/-- Two functions with nearly the same linear differential equation. -/
theorem ode_near {f q q' : ℝ → ℝ} {a b ρ x y E K : ℝ} (hK : exp E ≤ K) (hf : ∀ t, HasDerivAt f (a*t*f t + b) t)
    (hq : ∀ t, HasDerivAt q (q' t) t) (res : ∀ t ∈ uIcc x y, |q' t - (a*t*q t + b)| ≤ ρ)
    (close : ∀ t ∈ uIcc x y, a*(x^2-t^2)/2 ≤ E) :
    |q x - f x| ≤ exp (a*(x^2-y^2)/2) * |q y - f y| + K*ρ * |x-y| := by
  have d (t : ℝ) : HasDerivAt (fun t => (q t - f t)*exp (a*(x^2-t^2)/2))
      ((q' t - (a*t*q t + b))*exp (a*(x^2-t^2)/2)) t := by
    have e : HasDerivAt (fun t : ℝ => exp (a*(x^2-t^2)/2)) (exp (a*(x^2-t^2)/2)*(a*(-(2*t))/2)) t := by
      have h := (((hasDerivAt_pow 2 t).const_sub (x^2)).const_mul a).div_const 2
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
      exact h.exp
    have h := ((hq t).sub (hf t)).mul e
    refine h.congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have ρ0 : 0 ≤ ρ := (abs_nonneg _).trans (res x left_mem_uIcc)
  have m := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le (C := K*ρ)
    (fun t _ => (d t).hasDerivWithinAt) (fun t ht => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (exp_pos _), mul_comm]
      exact mul_le_mul ((exp_le_exp.mpr (close t ht)).trans hK) (res t ht) (abs_nonneg _)
        ((exp_pos _).le.trans hK)) right_mem_uIcc left_mem_uIcc
  simp only [Real.norm_eq_abs, _root_.sub_self, mul_zero, zero_div, exp_zero, mul_one] at m
  have t := abs_sub_abs_le_abs_sub (q x - f x) ((q y - f y)*exp (a*(x^2-y^2)/2))
  rw [abs_mul, abs_of_pos (exp_pos _)] at t
  linarith

theorem erfcx_le_inv {x : ℝ} (hx : 0 < x) : erfcx x ≤ 1/(√π*x) := by
  have s : 0 < √π := sqrt_pos.mpr pi_pos
  have d {t : ℝ} (ht : 0 < t) : HasDerivAt (fun t => exp (-t^2)/(√π*t) - erfc t) (-(exp (-t^2)/(√π*t^2))) t := by
    have h := ((hasDerivAt_gauss t).div ((hasDerivAt_id t).const_mul √π) (by simp only [id]; positivity)).sub (hasDerivAt_erfc t)
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
    ring
  have anti : AntitoneOn (fun t => exp (-t^2)/(√π*t) - erfc t) (Ici x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici x)
      (fun t ht => (d (hx.trans_le ht)).continuousAt.continuousWithinAt)
      (fun t ht => ?_) fun t ht => ?_ <;> rw [interior_Ici] at ht <;> have t0 : 0 < t := hx.trans ht
    · exact (d t0).differentiableAt.differentiableWithinAt
    · rw [(d t0).deriv]
      have := exp_pos (-t^2)
      exact neg_nonpos.mpr (by positivity)
  have lim : Tendsto (fun t => exp (-t^2)/(√π*t) - erfc t) atTop (𝓝 0) := by
    have g : Tendsto (fun t : ℝ => exp (-t^2)) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop two_ne_zero)
    have i : Tendsto (fun t : ℝ => (√π*t)⁻¹) atTop (𝓝 0) := (tendsto_id.const_mul_atTop s).inv_tendsto_atTop
    simpa [div_eq_mul_inv] using (g.mul i).sub erfc_tendsto
  have low : 0 ≤ exp (-x^2)/(√π*x) - erfc x := le_of_tendsto lim (by
    filter_upwards [eventually_ge_atTop x] with t ht
    exact anti self_mem_Ici ht ht)
  have m := mul_le_mul_of_nonneg_left (sub_nonneg.mp low) (exp_pos (x^2)).le
  have one : exp (x^2)*exp (-x^2) = 1 := by rw [← exp_add]; simp
  calc erfcx x = exp (x^2)*erfc x := rfl
    _ ≤ _ := m
    _ = 1/(√π*x) := by rw [mul_div_assoc', one]

theorem erfcx_ge {x : ℝ} (_ : 0 < x) : 2/√π*(x/(2*x^2+1)) ≤ erfcx x := by
  have s : 0 < √π := sqrt_pos.mpr pi_pos
  have d (t : ℝ) : HasDerivAt (fun t => erfc t - 2/√π*(exp (-t^2)*(t/(2*t^2+1)))) (-(2/√π*exp (-t^2)*(2/(2*t^2+1)^2))) t := by
    have D : 2*t^2+1 ≠ 0 := by positivity
    have p : HasDerivAt (fun t : ℝ => 2*t^2+1) (4*t) t := by
      refine (((hasDerivAt_pow 2 t).const_mul 2).add_const 1).congr_deriv ?_
      rw [show 2-1 = 1 from rfl, pow_one]; push_cast; ring
    have q := (hasDerivAt_id t).div p D
    refine ((hasDerivAt_erfc t).sub (((hasDerivAt_gauss t).mul q).const_mul (2/√π))).congr_deriv ?_
    simp only [id, Pi.div_apply]
    field_simp
    ring
  have anti : Antitone fun t => erfc t - 2/√π*(exp (-t^2)*(t/(2*t^2+1))) :=
    antitone_of_deriv_nonpos (fun t => (d t).differentiableAt) fun t => by
      rw [(d t).deriv]; have := exp_pos (-t^2); exact neg_nonpos.mpr (by positivity)
  have lim : Tendsto (fun t => erfc t - 2/√π*(exp (-t^2)*(t/(2*t^2+1)))) atTop (𝓝 0) := by
    have g : Tendsto (fun t : ℝ => exp (-t^2)) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_pow_atTop two_ne_zero)
    have i : Tendsto (fun t : ℝ => exp (-t^2)*(t/(2*t^2+1))) atTop (𝓝 0) := squeeze_zero_norm (fun t => by
      have D : 0 < 2*t^2+1 := by positivity
      have b : |t/(2*t^2+1)| ≤ 1 := by
        rw [abs_le, le_div_iff₀ D, div_le_iff₀ D]; constructor <;> nlinarith [sq_nonneg (t+1/4), sq_nonneg (t-1/4)]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_of_le_one_right (exp_pos _).le b) g
    simpa using erfc_tendsto.sub (i.const_mul (2/√π))
  have low : 0 ≤ erfc x - 2/√π*(exp (-x^2)*(x/(2*x^2+1))) := le_of_tendsto lim (by
    filter_upwards [eventually_ge_atTop x] with t ht
    exact anti ht)
  have m := mul_le_mul_of_nonneg_left (sub_nonneg.mp low) (exp_pos (x^2)).le
  have one : exp (x^2)*exp (-x^2) = 1 := by rw [← exp_add]; simp
  calc 2/√π*(x/(2*x^2+1)) = exp (x^2)*(2/√π*(exp (-x^2)*(x/(2*x^2+1)))) := by linear_combination (-(2/√π*(x/(2*x^2+1))))*one
    _ ≤ _ := m

/-- `∫_x^∞ exp (-c*t^2/2) dt * exp (c*x^2/2)`, written with `erfcx`. -/
noncomputable def mills (c : ℕ) (x : ℝ) : ℝ := √π/(2*√(c/2))*erfcx (√(c/2)*x)

variable {c : ℕ}

theorem hasDerivAt_mills (hc : 0 < c) (x : ℝ) : HasDerivAt (mills c) (c*x*mills c x + -1) x := by
  have c0 : (0:ℝ) < c := by exact_mod_cast hc
  have s0 : 0 < √((c:ℝ)/2) := sqrt_pos.mpr (by positivity)
  have ss : √((c:ℝ)/2)^2 = c/2 := sq_sqrt (by positivity)
  have p : 0 < √π := sqrt_pos.mpr pi_pos
  unfold mills
  generalize √((c:ℝ)/2) = s at *
  have h := ((hasDerivAt_erfcx (s*x)).comp x ((hasDerivAt_id x).const_mul s)).const_mul (√π/(2*s))
  refine h.congr_deriv ?_
  rw [show (c:ℝ) = 2*s^2 by linarith]
  field_simp
  ring

theorem mills_pos (hc : 0 < c) (x : ℝ) : 0 < mills c x := by
  have c0 : (0:ℝ) < c := by exact_mod_cast hc
  have s0 : 0 < √((c:ℝ)/2) := sqrt_pos.mpr (by positivity)
  have p : 0 < √π := sqrt_pos.mpr pi_pos
  exact mul_pos (by positivity) (erfcx_pos _)

theorem mills_le (hc : 0 < c) {x : ℝ} (hx : 0 < x) : mills c x ≤ 1/(c*x) := by
  have c0 : (0:ℝ) < c := by exact_mod_cast hc
  have s0 : 0 < √((c:ℝ)/2) := sqrt_pos.mpr (by positivity)
  have ss : √((c:ℝ)/2)^2 = c/2 := sq_sqrt (by positivity)
  have p : 0 < √π := sqrt_pos.mpr pi_pos
  unfold mills
  generalize √((c:ℝ)/2) = s at *
  refine (mul_le_mul_of_nonneg_left (erfcx_le_inv (mul_pos s0 hx)) (by positivity)).trans (le_of_eq ?_)
  rw [show (c:ℝ) = 2*s^2 by linarith]
  field_simp

theorem mills_anti (hc : 0 < c) : AntitoneOn (mills c) (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (fun t _ => (hasDerivAt_mills hc t).continuousAt.continuousWithinAt)
    (fun t _ => (hasDerivAt_mills hc t).differentiableAt.differentiableWithinAt) fun t ht => ?_
  rw [interior_Ici] at ht
  have t0 : 0 < t := ht
  have c0 : (0:ℝ) < c := by exact_mod_cast hc
  have m := mul_le_mul_of_nonneg_left (mills_le hc t0) (mul_pos c0 t0).le
  rw [mul_one_div, div_self (mul_pos c0 t0).ne'] at m
  rw [(hasDerivAt_mills hc t).deriv]
  linarith

theorem mills_two (hc : 0 < c) {x : ℝ} (hx : 0 ≤ x) : mills c x ≤ 2 := by
  refine (mills_anti hc self_mem_Ici hx hx).trans ?_
  have c1 : (1:ℝ) ≤ c := by exact_mod_cast hc
  have s : (0.7:ℝ) ≤ √((c:ℝ)/2) := le_sqrt_of_sq_le (by norm_num; linarith)
  have p : √π ≤ 1.8 := sqrt_le_iff.mpr ⟨by norm_num, by norm_num; linarith [pi_lt_d2]⟩
  have e : erfcx 0 = 1 := by simp [erfcx, erfc, erf_zero]
  rw [mills, mul_zero, e, mul_one, div_le_iff₀ (by positivity)]
  linarith

theorem erfc_mills (x : ℝ) : erfc x = 2/√π*(exp (-(2*x^2)/2)*mills 2 x) := by
  have p : 0 < √π := sqrt_pos.mpr pi_pos
  rw [erfc_eq_erfcx, mills, show ((2:ℕ):ℝ)/2 = 1 by norm_num, sqrt_one, one_mul, show -(2*x^2)/2 = -x^2 by ring]
  field_simp

/-! ### Taylor polynomials around the points of the walk -/

section
open AsIf AsIf.Erf AsIf.Mills AsIf.MathCore AsIf.EFT.Lane Poly Softsign

/-- The derivative of a polynomial. -/
noncomputable def dev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | _::l, x => ev l x + x*dev l x

theorem hasDerivAt_ev (l : List ℤ) (x : ℝ) : HasDerivAt (ev l) (dev l x) x := by
  induction l with
  | nil =>
    have : ev [] = fun _ => (0:ℝ) := by funext y; rfl
    rw [this]; exact hasDerivAt_const x (0:ℝ)
  | cons a l ih =>
    have h := ((hasDerivAt_id x).mul ih).const_add (a:ℝ)
    refine h.congr_deriv ?_
    simp only [id, dev]; ring

theorem ev_head (l : List ℤ) (t : ℝ) : ev l t = l.headD 0 + t*ev l.tail t := by
  cases l <;> simp [ev]

theorem ev_resid (a X : ℤ) (s r n : ℕ) (p B : ℤ) (l : List ℤ) (t : ℝ) :
    ev (resid a X s r n p B l) t =
      2^(s+2*r)*(n*ev l.tail t + dev l t) - (a*X*2^r + a*t*2^s)*ev l t - a*p*2^s - B := by
  induction l generalizing n p B with
  | nil => simp [resid, ev, dev]
  | cons c l ih =>
    simp only [resid, ev, ih, dev, List.tail_cons]
    rw [ev_head l t]
    push_cast
    ring

/-- A polynomial with a small residual is near the solution. -/
theorem cell_near {a X : ℤ} {s r R : ℕ} {B : ℤ} {C : List ℤ} (tot : total (resid a X s r 0 0 B C) ≤ R) {f : ℝ → ℝ} {b E K : ℝ} (hK : exp E ≤ K)
    (hb : b = B/2^(110+s+r)) (hf : ∀ x, HasDerivAt f (a*x*f x + b) x) {t u : ℝ} (ht : |t| ≤ 1) (hu : |u| ≤ 1)
    (close : ∀ w ∈ uIcc t u, (a:ℝ)*((X/2^s+t/2^r)^2-(X/2^s+w/2^r)^2)/2 ≤ E) :
    |ev C t/2^110 - f (X/2^s+t/2^r)| ≤
      exp (a*((X/2^s+t/2^r)^2-(X/2^s+u/2^r)^2)/2) * |ev C u/2^110 - f (X/2^s+u/2^r)| + K*R/2^(110+s+2*r) * |t-u| := by
  have back (t : ℝ) : ((X:ℝ)/2^s+t/2^r - X/2^s)*2^r = t := by field_simp; ring
  have inv {x : ℝ} (h : x ∈ uIcc ((X:ℝ)/2^s+t/2^r) (X/2^s+u/2^r)) : (x - X/2^s)*2^r ∈ uIcc t u := by
    have P : (0:ℝ) < 2^r := by positivity
    rcases le_total t u with o | o
    · have o' : (X:ℝ)/2^s+t/2^r ≤ X/2^s+u/2^r := by gcongr
      rw [uIcc_of_le o', mem_Icc] at h
      rw [uIcc_of_le o, mem_Icc, ← back t, ← back u]
      constructor <;> apply mul_le_mul_of_nonneg_right _ P.le <;> linarith [h.1, h.2]
    · have o' : (X:ℝ)/2^s+u/2^r ≤ X/2^s+t/2^r := by gcongr
      rw [uIcc_of_ge o', mem_Icc] at h
      rw [uIcc_of_ge o, mem_Icc, ← back t, ← back u]
      constructor <;> apply mul_le_mul_of_nonneg_right _ P.le <;> linarith [h.1, h.2]
  have fwd (x : ℝ) : (X:ℝ)/2^s + (x - X/2^s)*2^r/2^r = x := by field_simp; ring
  have one {w : ℝ} (h : w ∈ uIcc t u) : |w| ≤ 1 := by
    have := abs_le.mp ht; have := abs_le.mp hu
    rw [mem_uIcc] at h
    exact abs_le.mpr (by rcases h with h | h <;> constructor <;> linarith [h.1, h.2])
  have dq (x : ℝ) : HasDerivAt (fun x => ev C ((x - X/2^s)*2^r)/2^110) (dev C ((x - X/2^s)*2^r)*2^r/2^110) x := by
    have i : HasDerivAt (fun x : ℝ => (x - X/2^s)*2^r) ((2:ℝ)^r) x := by
      have := ((hasDerivAt_id' x).sub_const ((X:ℝ)/2^s)).mul_const ((2:ℝ)^r)
      rwa [one_mul] at this
    have h : HasDerivAt (fun x => ev C ((x - X/2^s)*2^r)) (dev C ((x - X/2^s)*2^r)*2^r) x := (hasDerivAt_ev C ((x - X/2^s)*2^r)).comp x i
    exact h.div_const ((2:ℝ)^110)
  have h := ode_near hK (q := fun x => ev C ((x - X/2^s)*2^r)/2^110) (f := f) (a := a) (b := b) (ρ := R/2^(110+s+r))
    (x := X/2^s+t/2^r) (y := X/2^s+u/2^r) hf dq (fun x hx => by
      have e := ev_resid a X s r 0 0 B C ((x - X/2^s)*2^r)
      have b' := (ev_total (resid a X s r 0 0 B C) (one (inv hx))).trans (show ((total _ : ℕ) : ℝ) ≤ R by exact_mod_cast tot)
      rw [e] at b'
      rw [le_div_iff₀ (by positivity), ← abs_of_pos (show (0:ℝ) < 2^(110+s+r) by positivity), ← abs_mul]
      refine le_of_eq_of_le (congrArg abs ?_) b'
      have fx := fwd x
      generalize (x - X/2^s)*2^r = τ at *
      rw [← fx, hb]
      simp only [pow_add, pow_mul', Nat.cast_zero, Int.cast_zero]
      field_simp
      ring) (fun x hx => by
      have := close _ (inv hx)
      rwa [fwd] at this)
  simp only [back] at h
  refine h.trans (le_of_eq ?_)
  rw [show (X:ℝ)/2^s+t/2^r - (X/2^s+u/2^r) = (t-u)/2^r by ring, abs_div, abs_of_pos (show (0:ℝ) < 2^r by positivity)]
  congr 1
  simp only [pow_add, pow_mul']
  field_simp

/-- The antiderivative of `t^n*l` is `t^(n+1)` times this. -/
noncomputable def anti : ℕ → List ℤ → ℝ → ℝ
  | _, [], _ => 0
  | n, c::l, t => c/(n+1) + t*anti (n+1) l t

theorem hasDerivAt_anti (n : ℕ) (l : List ℤ) (t : ℝ) :
    HasDerivAt (fun t => t^(n+1)*anti n l t) (t^n*ev l t) t := by
  induction l generalizing n with
  | nil => simpa [anti, ev] using hasDerivAt_const t (0:ℝ)
  | cons c l ih =>
    have h := ((hasDerivAt_pow (n+1) t).mul_const ((c:ℝ)/(n+1))).add (ih (n+1))
    have e : (fun t => t^(n+1)*anti n (c::l) t) = fun t => t^(n+1)*((c:ℝ)/(n+1)) + t^(n+1+1)*anti (n+1) l t := by
      funext t; rw [anti]; ring
    rw [e]
    refine h.congr_deriv ?_
    have n0 : (n:ℝ)+1 ≠ 0 := by positivity
    push_cast
    simp only [ev]
    field_simp
    ring

theorem ev_integral (r n : ℕ) (l : List ℤ) {t : ℝ} (ht : |t| ≤ 1) : |ev (Mills.integral r n l) t - anti n l t/2^r| ≤ l.length := by
  induction l generalizing n with
  | nil => simp [Mills.integral, ev, anti]
  | cons c l ih =>
    have f := floor_near c (M := (n+1)*2^r) (by positivity)
    have i := unit_mul ht (ih (n+1))
    have t3 := abs_add_le (((c/(((n+1)*2^r : ℕ) : ℤ) : ℤ) : ℝ) - c/(((n+1)*2^r : ℕ) : ℝ))
      (t*(ev (Mills.integral r (n+1) l) t - anti (n+1) l t/2^r))
    simp only [Mills.integral, ev, anti, List.length_cons]
    have n0 : (n:ℝ)+1 ≠ 0 := by positivity
    have e : ((c/(((n+1)*2^r : ℕ) : ℤ) : ℤ) : ℝ) + t*ev (Mills.integral r (n+1) l) t - (c/(n+1) + t*anti (n+1) l t)/2^r =
        (((c/(((n+1)*2^r : ℕ) : ℤ) : ℤ) : ℝ) - c/(((n+1)*2^r : ℕ) : ℝ)) +
          t*(ev (Mills.integral r (n+1) l) t - anti (n+1) l t/2^r) := by
      push_cast; field_simp; ring
    rw [e]; push_cast at *; linarith

/-- The Gaussian, relative to the point `i/32`. -/
noncomputable def bell (c i : ℕ) (x : ℝ) : ℝ := exp (-(c*(x^2-(i/32)^2))/2)

theorem hasDerivAt_bell (c i : ℕ) (x : ℝ) : HasDerivAt (bell c i) (-c*x*bell c i x) x := by
  have h := (((((hasDerivAt_pow 2 x).sub_const (((i:ℝ)/32)^2)).const_mul (c:ℝ)).neg).div_const 2).exp
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
  refine h.congr_deriv ?_
  simp only [bell, Pi.neg_apply]; ring

theorem bell_self (c i : ℕ) : bell c i (i/32) = 1 := by simp [bell]

/-- The derivative of the tail. -/
theorem hasDerivAt_tail (hc : 0 < c) (i : ℕ) (x : ℝ) : HasDerivAt (fun x => bell c i x*mills c x) (-bell c i x) x := by
  refine ((hasDerivAt_bell c i x).mul (hasDerivAt_mills hc x)).congr_deriv ?_
  ring

theorem gauss_head (c i s r : ℕ) : ev (gaussCell c i s r) 0 = 2^110 := by
  rw [ev_head, gaussCell, show grow (-(c:ℤ)) i s r 26 0 0 (2^110) 0 = 2^110 :: _ from rfl]
  simp
  norm_num

theorem gauss_near {i : ℕ} (hi : c*(i+1) ≤ 1024) (g : Good c i) {t : ℝ} (ht : |t| ≤ 1) :
    |ev (gaussCell c i 5 5) t/2^110 - bell c i (i/32+t/32)| ≤ 12288/2^110 := by
  have hi : (c:ℝ)*(i+1) ≤ 1024 := by exact_mod_cast hi
  have c0 : (0:ℝ) ≤ c := by positivity
  have i0 : (0:ℝ) ≤ i := by positivity
  have h := cell_near (f := bell c i) (b := 0) (t := t) (u := 0) (E := 1) (K := 3) g.tot (by linarith [exp_one_lt_d9]) (by simp) (fun x => by
      simpa using hasDerivAt_bell c i x) ht (by simp) (fun w hw => by
    push_cast
    have h0 := abs_le.mp ht
    have sq : (w - t)*(2*i+w+t) ≤ 2*(i+1) := by
      rw [mem_uIcc] at hw
      rcases hw with ⟨a, b⟩ | ⟨a, b⟩ <;> nlinarith
    have m := mul_le_mul_of_nonneg_left sq c0
    have e : -(c:ℝ)*(((i:ℝ)/2^5+t/2^5)^2-(i/2^5+w/2^5)^2)/2 = c*((w - t)*(2*i+w+t))/2048 := by ring
    rw [e]; linarith)
  rw [gauss_head] at h
  norm_num at h
  rw [bell_self] at h
  norm_num at h ⊢
  have : |t| ≤ 1 := ht
  refine h.trans ?_
  linarith

theorem gauss_length (c i s r : ℕ) : (gaussCell c i s r).length = 27 := grow_length ..

theorem tail_deriv (hc : 0 < c) (i : ℕ) (l : List ℤ) (K u : ℝ) : HasDerivAt (fun u : ℝ => bell c i (i/32+u/32)*mills c (i/32+u/32) +
      u^(0+1)*anti 0 l u/(32*K)) ((ev l u/K - bell c i (i/32+u/32))/32) u := by
  have w : HasDerivAt (fun u : ℝ => (i:ℝ)/32+u/32) (1/32) u := ((hasDerivAt_id' u).div_const 32).const_add ((i:ℝ)/32)
  have a : HasDerivAt (fun u : ℝ => bell c i (i/32+u/32)*mills c (i/32+u/32)) (-bell c i (i/32+u/32)*(1/32)) u :=
    HasDerivAt.comp (h₂ := fun y => bell c i y*mills c y) (h := fun u : ℝ => (i:ℝ)/32+u/32) u (hasDerivAt_tail hc i ((i:ℝ)/32+u/32)) w
  have b : HasDerivAt (fun u : ℝ => u^(0+1)*anti 0 l u/(32*K)) (u^0*ev l u/(32*K)) u := (hasDerivAt_anti 0 l u).div_const (32*K)
  refine (a.add b).congr_deriv ?_
  rw [pow_zero]; ring

/-- The integral of the Gaussian over a part of a cell. -/
theorem tail_cell (hc : 0 < c) {i : ℕ} (hi : c*(i+1) ≤ 1024) (g : Good c i) {t : ℝ} (ht : |t| ≤ 1) :
    |mills c (i/32) - t*ev (Mills.integral 5 0 (gaussCell c i 5 5)) t/2^110 - bell c i (i/32+t/32)*mills c (i/32+t/32)| ≤
      411/2^110 := by
  have d (u : ℝ) : HasDerivAt (fun u : ℝ => bell c i (i/32+u/32)*mills c (i/32+u/32) +
      u^(0+1)*anti 0 (gaussCell c i 5 5) u/(32*2^110)) ((ev (gaussCell c i 5 5) u/2^110 - bell c i (i/32+u/32))/32) u := tail_deriv hc i (gaussCell c i 5 5) (2^110) u
  have m := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 384/2^110)
    (fun u _ => (d u).hasDerivWithinAt) (fun u hu => by
      have u1 : |u| ≤ 1 := by
        have := abs_le.mp ht
        rw [mem_uIcc] at hu
        exact abs_le.mpr (by rcases hu with h | h <;> constructor <;> linarith [h.1, h.2])
      have := gauss_near hi g u1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (show (0:ℝ) < 32 by norm_num), div_le_iff₀ (by norm_num)]
      refine this.trans (le_of_eq ?_); norm_num) left_mem_uIcc right_mem_uIcc
  have f := ev_integral 5 0 (gaussCell c i 5 5) ht
  have f := unit_mul ht f
  rw [gauss_length] at f
  simp only [Real.norm_eq_abs, zero_add, pow_one, zero_mul, zero_div, add_zero, bell_self, one_mul] at m
  have m := m.trans (mul_le_mul_of_nonneg_left (show |t - 0| ≤ 1 by rw [_root_.sub_zero]; exact ht) (by positivity))
  generalize bell c i (i/32+t/32)*mills c (i/32+t/32) = V at *
  generalize mills c (i/32) = M at *
  generalize ev (Mills.integral 5 0 (gaussCell c i 5 5)) t = I at *
  generalize anti 0 (gaussCell c i 5 5) t = A at *
  have e : M - t*I/2^110 - V = -(V + t*A/(32*2^110) - M) + -(t*(I - A/2^5))/2^110 := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_div, abs_neg, abs_of_pos (show (0:ℝ) < 2^110 by positivity)]
  have f := div_le_div_of_nonneg_right f (show (0:ℝ) ≤ 2^110 by positivity)
  refine (add_le_add m f).trans (le_of_eq ?_)
  norm_num

/-- One step of the walk, in exact numbers. -/
theorem step_real {G m0 m1 η : ℝ} {g I M0 M1 : ℝ} (h1 : |g/2^110 - G| ≤ 12288/2^110)
    (h2 : |m0 - I/2^110 - G*m1| ≤ 411/2^110) (h3 : |m1 - M1/2^110| ≤ η/2^110)
    (h4 : |I*2^110 + g*M1 - M0*2^110| ≤ 2^114) (M10 : 0 ≤ M1) (hM : M1 ≤ 2^111) (η1 : η ≤ 2^110) (G0 : 0 ≤ G) :
    |m0 - M0/2^110| ≤ (g*η/2^110 + 37291)/2^110 := by
  have η0 : 0 ≤ η := by
    have p := (abs_nonneg _).trans h3
    by_contra n
    have := div_neg_of_neg_of_pos (not_le.mp n) (show (0:ℝ) < 2^110 by positivity)
    linarith
  have a1 := mul_le_mul_of_nonneg_left h3 G0
  have a2 : G*(η/2^110) ≤ (g*η/2^110 + 12288)/2^110 := by
    have b := (abs_le.mp h1).1
    have : G ≤ g/2^110 + 12288/2^110 := by linarith
    refine (mul_le_mul_of_nonneg_right this (by positivity)).trans ?_
    have : 12288*(η/2^110) ≤ 12288 := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
    calc (g/2^110 + 12288/2^110)*(η/2^110) = (g*η/2^110 + 12288*(η/2^110))/2^110 := by ring
      _ ≤ _ := by gcongr
  have a3 : |(G - g/2^110)*(M1/2^110)| ≤ 24576/2^110 := by
    rw [abs_mul, abs_sub_comm, abs_of_nonneg (show 0 ≤ M1/2^110 by positivity)]
    calc |g/2^110 - G| * (M1/2^110) ≤ 12288/2^110*(2^111/2^110) := by gcongr
      _ = 24576/2^110 := by norm_num
  have a4 : |(I*2^110 + g*M1 - M0*2^110)/2^220| ≤ 16/2^110 := by
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2^220 by positivity)]
    calc _ ≤ (2:ℝ)^114/2^220 := by gcongr
      _ = 16/2^110 := by norm_num
  rw [show G * |m1 - M1/2^110| = |G*(m1 - M1/2^110)| by rw [abs_mul, abs_of_nonneg G0]] at a1
  have e : m0 - M0/2^110 = (m0 - I/2^110 - G*m1) + G*(m1 - M1/2^110) + (G - g/2^110)*(M1/2^110) +
      (I*2^110 + g*M1 - M0*2^110)/2^220 := by
    rw [show (2:ℝ)^220 = 2^110*2^110 by norm_num]; field_simp; ring
  rw [e]
  have t1 := abs_add_le ((m0 - I/2^110 - G*m1) + G*(m1 - M1/2^110) + (G - g/2^110)*(M1/2^110))
    ((I*2^110 + g*M1 - M0*2^110)/2^220)
  have t2 := abs_add_le ((m0 - I/2^110 - G*m1) + G*(m1 - M1/2^110)) ((G - g/2^110)*(M1/2^110))
  have t3 := abs_add_le (m0 - I/2^110 - G*m1) (G*(m1 - M1/2^110))
  have s : (g*η/2^110 + 37291)/2^110 = 411/2^110 + (g*η/2^110 + 12288)/2^110 + 24576/2^110 + 16/2^110 := by ring
  linarith

theorem walk_sound (hc : 0 < c) {lim b : ℕ} : ∀ k η : ℕ, c*(b+k) ≤ 1024 → walk c lim b k η = true →
    |mills c (((b+k : ℕ) : ℝ)/32) - (ratioAt c (b+k) : ℝ)/2^110| ≤ (η:ℝ)/2^110 →
    ∀ i, b ≤ i → i < b+k → Good c i ∧ (i ≤ lim → |mills c ((i:ℝ)/32) - (ratioAt c i : ℝ)/2^110| ≤ (2:ℝ)^24/2^110) := by
  intro k
  induction k with
  | zero => intro η _ _ _ i lo hi; omega
  | succ k ih =>
    intro η hn h near
    rw [walk] at h
    obtain ⟨g, small, rest⟩ := step_spec h
    rw [← Nat.add_assoc] at hn near ⊢
    generalize hbk : b+k = n at *
    rw [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at rest
    have G0 : 0 < bell c n (n/32+1/32) := exp_pos _
    have a1 := gauss_near hn g (t := 1) (by norm_num)
    have a2 := tail_cell hc hn g (t := 1) (by norm_num)
    have g0 := g.low
    have step := g.step
    have v1 := ev_int (gaussCell c n 5 5) 1
    have v2 := ev_int (Mills.integral 5 0 (gaussCell c n 5 5)) 1
    rw [Int.cast_one] at v1 v2
    rw [v1] at a1
    rw [v2, one_mul] at a2
    rw [show ((n+1 : ℕ) : ℝ)/32 = n/32+1/32 by push_cast; ring] at near
    have bound : |mills c ((n:ℝ)/32) - (ratioAt c n : ℝ)/2^110| ≤ (nextErr c n η : ℝ)/2^110 := by
      unfold nextErr
      generalize eval (gaussCell c n 5 5) 1 = γ at *
      generalize eval (Mills.integral 5 0 (gaussCell c n 5 5)) 1 = I at *
      have r := step_real (M0 := (ratioAt c n : ℝ)) a1 a2 near (by
          have := Int.ofNat_le.mpr step
          rw [Int.natCast_natAbs] at this
          exact_mod_cast this) (by positivity) (by exact_mod_cast g.next) (by exact_mod_cast small) G0.le
      refine r.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      have k := Nat.lt_div_mul_add (a := γ.toNat*η) (b := 2^110) (by positivity)
      have k : ((γ.toNat*η : ℕ) : ℝ) ≤ ((γ.toNat*η/2^110 : ℕ) : ℝ)*2^110 + 2^110 := by exact_mod_cast k.le
      have cast : ((γ.toNat : ℕ) : ℝ) = γ := by
        have : ((γ.toNat : ℕ) : ℤ) = γ := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      have k2 : (γ:ℝ)*η/2^110 ≤ ((γ.toNat*η/2^110 : ℕ) : ℝ) + 1 := by
        rw [div_le_iff₀ (by positivity), ← cast]; push_cast at k ⊢; linarith
      push_cast at k2 ⊢
      linarith
    intro i lo hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with lt | rfl
    · exact ih _ (by nlinarith) rest.2 bound i lo lt
    · refine ⟨g, fun le => bound.trans (div_le_div_of_nonneg_right ?_ (by positivity))⟩
      have : nextErr c i η ≤ 2^24 := by rcases rest.1 with o | o <;> omega
      exact_mod_cast this

/-- The first part of the walk. -/
theorem top_sound (hc : 0 < c) {b k : ℕ} (hk : 0 < b+k) (le : c*(b+k) ≤ 1024) (h : walkTop c b k = true) (i : ℕ) (lo : b ≤ i)
    (hi : i < b+k) : Good c i ∧ (i ≤ limOf c → |mills c (i/32) - ratioAt c i/2^110| ≤ 2^24/2^110) := by
  obtain ⟨start, w⟩ := walkTop_spec h
  refine walk_sound hc _ _ le w ?_ i lo hi
  generalize b+k = T at *
  have T0 : (0:ℝ) < T := by exact_mod_cast hk
  have C0 : (0:ℝ) < c := by exact_mod_cast hc
  have hi := mills_le hc (x := T/32) (by positivity)
  have lo := mills_pos hc (T/32)
  have start : (32:ℝ)*2^110 ≤ (ratioAt c T+1)*(c*T) := by exact_mod_cast start
  have le : 1/((c:ℝ)*(T/32)) ≤ (ratioAt c T+1)/2^110 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have r0 : (0:ℝ) ≤ ratioAt c T/2^110 := by positivity
  push_cast
  rw [abs_le]
  constructor
  · have : ((ratioAt c T : ℝ)+1)/2^110 = ratioAt c T/2^110 + 1/2^110 := by ring
    have : (0:ℝ) < 1/2^110 := by positivity
    linarith
  · linarith

/-- The other parts. -/
theorem part_sound (hc : 0 < c) {b k : ℕ} (le : c*(b+k) ≤ 1024) (h : walkPart c b k = true)
    (near : |mills c ((b+k : ℕ)/32) - ratioAt c (b+k)/2^110| ≤ 2^24/2^110) (i : ℕ) (lo : b ≤ i) (hi : i < b+k) :
    Good c i ∧ (i ≤ limOf c → |mills c (i/32) - ratioAt c i/2^110| ≤ 2^24/2^110) :=
  walk_sound hc _ _ le h (by
    have near := near.trans_eq (show (2:ℝ)^24/2^110 = 16777216/2^110 by norm_num)
    push_cast at near ⊢; exact near) i lo hi

/-- **The ratio at the points of the table.** -/
theorem ratio_near (hc : c = 1 ∨ c = 2) {i : ℕ} (hi : i < topOf c) :
    Good c i ∧ (i ≤ limOf c → |mills c (i/32) - ratioAt c i/2^110| ≤ 2^24/2^110) := by
  rcases hc with rfl | rfl
  · have a := top_sound (c := 1) (b := 470) (k := 122) (by decide) (by decide) (by decide) walk10
    have b := part_sound (c := 1) (b := 353) (k := 117) (by decide) (by decide) walk11 ((a 470 (by decide) (by decide)).2 (by decide))
    have d := part_sound (c := 1) (b := 235) (k := 118) (by decide) (by decide) walk12 ((b 353 (by decide) (by decide)).2 (by decide))
    have e := part_sound (c := 1) (b := 117) (k := 118) (by decide) (by decide) walk13 ((d 235 (by decide) (by decide)).2 (by decide))
    have f := part_sound (c := 1) (b := 0) (k := 117) (by decide) (by decide) walk14 ((e 117 (by decide) (by decide)).2 (by decide))
    have hi : i < 592 := hi
    rcases (show 470 ≤ i ∨ (353 ≤ i ∧ i < 470) ∨ (235 ≤ i ∧ i < 353) ∨ (117 ≤ i ∧ i < 235) ∨ i < 117 by omega) with
      h | h | h | h | h
    · exact a i h hi
    · exact b i h.1 h.2
    · exact d i h.1 h.2
    · exact e i h.1 h.2
    · exact f i (Nat.zero_le _) (by omega)
  · have a := top_sound (c := 2) (b := 332) (k := 84) (by decide) (by decide) (by decide) walk20
    have b := part_sound (c := 2) (b := 221) (k := 111) (by decide) (by decide) walk21 ((a 332 (by decide) (by decide)).2 (by decide))
    have d := part_sound (c := 2) (b := 110) (k := 111) (by decide) (by decide) walk22 ((b 221 (by decide) (by decide)).2 (by decide))
    have e := part_sound (c := 2) (b := 0) (k := 110) (by decide) (by decide) walk23 ((d 110 (by decide) (by decide)).2 (by decide))
    have hi : i < 416 := hi
    rcases (show 332 ≤ i ∨ (221 ≤ i ∧ i < 332) ∨ (110 ≤ i ∧ i < 221) ∨ i < 110 by omega) with h | h | h | h
    · exact a i h hi
    · exact b i h.1 h.2
    · exact d i h.1 h.2
    · exact e i (Nat.zero_le _) (by omega)

/-- **The tail of the Gaussian around `i/32`.** -/
theorem tail_near (hc : c = 1 ∨ c = 2) {i : ℕ} (hi : i ≤ limOf c) {t : ℝ} (ht : |t| ≤ 1) :
    |ev (tailPoly c i) t/2^110 - bell c i (i/32+t/32)*mills c (i/32+t/32)| ≤ 1/2^85 := by
  have top : limOf c < topOf c ∧ c*topOf c ≤ 1024 := by rcases hc with rfl | rfl <;> decide
  obtain ⟨g, near⟩ := ratio_near hc (show i < topOf c by omega)
  have near := near hi
  have cell := tail_cell (by omega) (i := i) (by nlinarith) g ht
  rw [tailPoly, ev, ev_neg]
  generalize bell c i (i/32+t/32)*mills c (i/32+t/32) = V at *
  generalize mills c (i/32) = M at *
  generalize ev (Mills.integral 5 0 (gaussCell c i 5 5)) t = I at *
  have tri := abs_add_le (-(M - ratioAt c i/2^110)) (M - t*I/2^110 - V)
  rw [abs_neg] at tri
  rw [show ((((ratioAt c i : ℕ) : ℤ) : ℝ) + t*-I)/2^110 - V = -(M - ratioAt c i/2^110) + (M - t*I/2^110 - V) by
    push_cast; ring]
  refine tri.trans ((add_le_add near cell).trans ?_)
  norm_num

/-- One step of the Gaussian on the points. -/
theorem gauss_step {R0 R1 g G k : ℝ} (h1 : |g/2^110 - G| ≤ 12288/2^110) (lo : 2^108 ≤ g) (k0 : 0 ≤ k) (hk : k ≤ 1024)
    (h0 : |R0 - 1| ≤ k/2^93) (h2 : |R0*(g/2^110/G) - R1| ≤ R1/2^100) : |R1 - 1| ≤ (k+1)/2^93 := by
  have lo : 1/4 ≤ g/2^110 := by rw [le_div_iff₀ (by positivity)]; refine le_trans (le_of_eq ?_) lo; norm_num
  have a := abs_le.mp h1
  have G5 : 1/5 ≤ G := by
    have : (12288:ℝ)/2^110 ≤ 1/20 := by norm_num
    linarith [a.2]
  have q : |g/2^110/G - 1| ≤ 1/2^94 := by
    rw [div_sub_one (by linarith), abs_div, abs_of_pos (show 0 < G by linarith), div_le_iff₀ (by linarith)]
    refine h1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left G5 (by positivity)))
    norm_num
  generalize g/2^110/G = Q at *
  have r0 := abs_le.mp h0
  have kk : k/2^93 ≤ 1/2^83 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have R2 : |R0| ≤ 9/8 := by rw [abs_le]; constructor <;> norm_num at * <;> linarith
  have m : |R0*(Q-1)| ≤ 9/8*(1/2^94) := by rw [abs_mul]; exact mul_le_mul R2 q (abs_nonneg _) (by norm_num)
  have m' := abs_le.mp m
  have h2' := abs_le.mp h2
  have big : R1 ≤ 2 := by
    have e : R0*Q = R0 + R0*(Q-1) := by ring
    rw [e] at h2'
    norm_num at *
    linarith
  rw [abs_le, add_div]
  have e : R0*Q = R0 + R0*(Q-1) := by ring
  rw [e] at h2'
  norm_num at *
  constructor <;> linarith

/-- **The Gaussian at the points of the table.** -/
theorem gaussAt_near (hc : c = 1 ∨ c = 2) : ∀ i ≤ topOf c,
    |(gaussAt c i).1/2^(110+(gaussAt c i).2)*exp (c*(i/32)^2/2) - 1| ≤ i/2^93 := by
  have top : c*topOf c ≤ 1024 := by rcases hc with rfl | rfl <;> decide
  intro i
  induction i with
  | zero =>
    intro _
    rw [gauss_start c hc]
    norm_num
  | succ i ih =>
    intro hi
    obtain ⟨g, -⟩ := ratio_near hc (show i < topOf c by omega)
    have h1 := gauss_near (by nlinarith) g (t := 1) (by norm_num)
    have v1 := ev_int (gaussCell c i 5 5) 1
    rw [Int.cast_one] at v1
    rw [v1] at h1
    have ih := ih (by omega)
    have c1 : (c:ℝ)*(i+1) ≤ 1024 := by exact_mod_cast (show c*(i+1) ≤ 1024 by nlinarith)
    have i1 : (i:ℝ) ≤ 1024 := by
      have : i ≤ 1024 := by nlinarith [show 0 < c by omega]
      exact_mod_cast this
    have lo : (2:ℝ)^108 ≤ eval (gaussCell c i 5 5) 1 := by exact_mod_cast g.low
    have key := g.gauss
    have a0 : (2:ℝ)^110 ≤ (gaussAt c (i+1)).1 := by exact_mod_cast g.a0
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le g.e
    push_cast
    refine gauss_step h1 lo (by positivity) i1 ih ?_
    rw [hd, Nat.add_sub_cancel_left] at key
    have G0 : 0 < bell c i (i/32+1/32) := exp_pos _
    have E : exp (c*(i/32)^2/2) = exp (c*(((i+1 : ℕ):ℝ)/32)^2/2)*bell c i (i/32+1/32) := by
      unfold bell; rw [← exp_add]; congr 1; push_cast; ring
    rw [show ((i:ℝ)+1)/32 = ((i+1 : ℕ):ℝ)/32 by push_cast; ring]
    rw [hd, E]
    have E0 := exp_pos (c*(((i+1 : ℕ):ℝ)/32)^2/2)
    generalize exp (c*(((i+1 : ℕ):ℝ)/32)^2/2) = E1 at *
    generalize bell c i (i/32+1/32) = G at *
    generalize eval (gaussCell c i 5 5) 1 = γ at *
    generalize (gaussAt c (i+1)).1 = a1 at *
    generalize (gaussAt c i).1 = b at *
    generalize (gaussAt c i).2 = e at *
    have key : |(b:ℝ)*γ*2^d - a1*2^110| ≤ 2^120 := by
      have := Int.ofNat_le.mpr key
      rw [Int.natCast_natAbs] at this
      exact_mod_cast this
    have s : (b:ℝ)/2^(110+e)*(E1*G)*(γ/2^110/G) - a1/2^(110+(e+d))*E1 =
        (b*γ*2^d - a1*2^110)*(E1/(2^(110+(e+d))*2^110)) := by
      simp only [pow_add]; field_simp
    rw [s, abs_mul, abs_of_pos (show 0 < E1/(2^(110+(e+d))*2^110) by positivity)]
    calc _ ≤ (2:ℝ)^120*(E1/(2^(110+(e+d))*2^110)) := by gcongr
      _ = 2^110*(E1/(2^(110+(e+d))*2^100)) := by
        rw [show (2:ℝ)^120 = 2^110*2^10 by norm_num, show (2:ℝ)^110*(E1/(2^(110+(e+d))*2^100)) =
          2^110*2^10*(E1/(2^(110+(e+d))*(2^100*2^10))) by field_simp]
        norm_num
      _ ≤ a1*(E1/(2^(110+(e+d))*2^100)) := by gcongr
      _ = _ := by ring

/-- **The tail as an integer polynomial times a power of two.** -/
theorem gauss_tail (hc : c = 1 ∨ c = 2) {i : ℕ} (hi : i ≤ limOf c) {t : ℝ} (ht : |t| ≤ 1) (x0 : (0:ℝ) ≤ i/32+t/32) :
    |((gaussAt c i).1:ℝ)/2^110*(ev (tailPoly c i) t/2^110) -
      2^(gaussAt c i).2*(exp (-(c*(i/32+t/32)^2)/2)*mills c (i/32+t/32))| ≤ 1/2^79 ∧
      |((gaussAt c i).1:ℝ)/2^110*(ev (tailPoly c i) t/2^110)| ≤ 2^6 := by
  have top : limOf c < topOf c ∧ limOf c ≤ 512 ∧ c*(limOf c+1) ≤ 1024 := by rcases hc with rfl | rfl <;> decide
  have c0 : 0 < c := by omega
  have R := gaussAt_near hc i (by omega)
  have T := tail_near hc hi ht
  have i5 : (i:ℝ) ≤ 512 := by exact_mod_cast hi.trans top.2.1
  have small : (i:ℝ)/2^93 ≤ 1/2^84 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have R := R.trans small
  have a2 : (gaussAt c i).1 ≤ 2^111 := by
    rcases Nat.eq_zero_or_pos i with rfl | i1
    · rw [gauss_start c hc]; exact Nat.pow_le_pow_right (by decide) (by decide)
    · have g := (ratio_near hc (show i-1 < topOf c by omega)).1.a1
      rwa [Nat.sub_add_cancel i1] at g
  have a2 : ((gaussAt c i).1:ℝ) ≤ 2^111 := by exact_mod_cast a2
  have t1 := abs_le.mp ht
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have c1 : (1:ℝ) ≤ c := by exact_mod_cast c0
  -- The tail is at most 6.
  have V0 : 0 < bell c i (i/32+t/32)*mills c (i/32+t/32) := mul_pos (exp_pos _) (mills_pos c0 _)
  have V6 : bell c i (i/32+t/32)*mills c (i/32+t/32) ≤ 3*2 := by
    refine mul_le_mul ?_ ?_ (mills_pos c0 _).le (by norm_num)
    · refine (exp_le_exp.mpr (?_ : _ ≤ (1:ℝ))).trans (by linarith [exp_one_lt_d9])
      have cc : (c:ℝ)*(i+1) ≤ 1024 := by exact_mod_cast (show c*(i+1) ≤ 1024 by nlinarith)
      have sq : -(t*(2*i+t)) ≤ 2*(i+1) := by nlinarith
      have := mul_le_mul_of_nonneg_left sq (show (0:ℝ) ≤ c by linarith)
      rw [show -((c:ℝ)*((i/32+t/32)^2-(i/32)^2))/2 = c*(-(t*(2*i+t)))/2048 by ring]
      linarith
    · exact mills_two c0 x0
  have E : exp (-(c*(i/32+t/32)^2)/2) = bell c i (i/32+t/32)/exp (c*(i/32)^2/2) := by
    rw [bell, ← exp_sub]; congr 1; ring
  have E0 := exp_pos ((c:ℝ)*(i/32)^2/2)
  rw [E, div_mul_eq_mul_div (bell c i (i/32+t/32))]
  generalize exp ((c:ℝ)*(i/32)^2/2) = X at *
  generalize bell c i (i/32+t/32)*mills c (i/32+t/32) = V at *
  generalize ev (tailPoly c i) t/2^110 = Y at *
  have A0 : (0:ℝ) ≤ (gaussAt c i).1 := by positivity
  generalize ((gaussAt c i).1:ℝ) = a at *
  generalize (gaussAt c i).2 = e at *
  have q0 : 0 < 2^e/X := by positivity
  have r : a/2^(110+e)*X*(2^e/X) = a/2^110 := by rw [pow_add]; field_simp
  generalize a/2^(110+e)*X = ρ at *
  have ρ1 := abs_le.mp R
  have A2 : a/2^110 ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; refine a2.trans (le_of_eq ?_); norm_num
  have A1 : 0 ≤ a/2^110 := by positivity
  have q3 : 2^e/X ≤ 3 := by
    have : 3/4 ≤ ρ := by norm_num at ρ1; linarith [ρ1.1]
    nlinarith
  refine ⟨?_, ?_⟩
  swap
  · have y : |Y| ≤ 7 := by
      have := abs_near T
      rw [abs_of_pos V0] at this
      norm_num at *; linarith
    refine (mul_le_abs (show |a/2^110| ≤ 2 by rw [abs_of_nonneg A1]; exact A2) y).trans (by norm_num)
  rw [show a/2^110*Y - 2^e*(V/X) = a/2^110*(Y-V) + (ρ-1)*(2^e/X*V) by linear_combination (-V)*r]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg A1, abs_of_pos (mul_pos q0 V0)]
  have b1 : a/2^110 * |Y-V| ≤ 2*(1/2^85) := mul_le_mul A2 T (abs_nonneg _) (by norm_num)
  have b2 : |ρ-1| * (2^e/X*V) ≤ 1/2^84*(3*(3*2)) :=
    mul_le_mul R (mul_le_mul q3 V6 V0.le (by norm_num)) (mul_pos q0 V0).le (by positivity)
  refine (add_le_add b1 b2).trans ?_
  norm_num

theorem ev_plus (l r : List ℤ) (x : ℝ) : ev (plus l r) x = ev l x + ev r x := by
  induction l generalizing r with
  | nil => simp [plus, ev]
  | cons a l ih =>
    cases r with
    | nil => simp [plus, ev]
    | cons b r => simp only [plus, ev, ih]; push_cast; ring

theorem ev_scaled (c : ℤ) (l : List ℤ) (x : ℝ) : ev (scaled c l) x = c*ev l x := by
  induction l with
  | nil => simp [scaled, ev]
  | cons a l ih => simp only [scaled, ev, ih]; push_cast; ring

theorem ev_times (l q : List ℤ) (x : ℝ) : ev (times l q) x = ev l x*ev q x := by
  induction l with
  | nil => simp [times, ev]
  | cons a l ih => simp only [times, ev_plus, ev_scaled, ev, ih]; push_cast; ring

theorem ev_hom (A B : List ℤ) (x : ℝ) (hB : ev B x ≠ 0) (l : List ℤ) : (ev (hom A B l).2 x = ev B x^l.length) ∧
    ev (hom A B l).1 x = ev B x^l.length*ev l (ev A x/ev B x) := by
  induction l with
  | nil => simp [hom, ev]
  | cons c l ih =>
    simp only [hom, ev_plus, ev_scaled, ev_times, ih.1, ih.2, ev, List.length_cons, pow_succ]
    constructor
    · ring
    · field_simp

theorem exp_two : exp 2 ≤ 8 := by
  have e := exp_one_lt_d9
  have : exp 2 = exp 1*exp 1 := by rw [← exp_add]; norm_num
  rw [this]; nlinarith [exp_pos 1]

theorem close_cell {c : ℕ} (c0 : (0:ℝ) ≤ c) {i r : ℕ} (cc : (c:ℝ)*(i+2) ≤ 1024) (hr : 4 ≤ r) {t : ℝ} (ht : |t| ≤ 1) (w : ℝ) (hw : w ∈ uIcc t 0) :
    (c:ℝ)*((i/2^5+t/2^r)^2-(i/2^5+w/2^r)^2)/2 ≤ 2 := by
  have h0 := abs_le.mp ht
  have s0 : (0:ℝ) < 1/2^r := by positivity
  have s16 : (1:ℝ)/2^r ≤ 1/16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, one_mul]
    calc (16:ℝ) = 2^4 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hr
  have d : |t-w| ≤ 1 ∧ |t+w| ≤ 2 := by
    rw [mem_uIcc] at hw
    constructor <;> apply abs_le.mpr <;> rcases hw with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;> linarith
  rw [show ((c:ℝ)*((i/2^5+t/2^r)^2-(i/2^5+w/2^r)^2)/2) = c*((t-w)*(1/2^r*(i/16+(t+w)*(1/2^r))))/2 by ring]
  generalize (1:ℝ)/2^r = σ at *
  have q := abs_le.mp (mul_le_abs d.2 (abs_of_pos s0).le)
  have i0 : (0:ℝ) ≤ i := by positivity
  have y : |σ*(i/16+(t+w)*σ)| ≤ 1/16*((i+2)/16) := by
    refine mul_le_abs (by rw [abs_of_pos s0]; exact s16) (abs_le.mpr ?_)
    constructor <;> linarith [q.1, q.2]
  have z := (abs_le.mp (mul_le_abs d.1 y)).2
  have := mul_le_mul_of_nonneg_left z c0
  linarith

/-- `M` itself around `i/32`. -/
theorem ratio_cell (hc : c = 1 ∨ c = 2) {i r : ℕ} (hi : i ≤ limOf c) (hr : 4 ≤ r)
    (tot : total (resid c i 5 r 0 0 (-2^(115+r)) (ratioCell c i r)) ≤ 2^(24+r)) {t : ℝ} (ht : |t| ≤ 1) :
    |ev (ratioCell c i r) t/2^110 - mills c (i/32+t/2^r)| ≤ 1/2^82 := by
  have top : limOf c < topOf c ∧ limOf c ≤ 512 ∧ c*(limOf c+1) ≤ 1024 ∧ c ≤ 2 ∧ 0 < c := by
    rcases hc with rfl | rfl <;> decide
  have near := (ratio_near hc (show i < topOf c by omega)).2 hi
  have c0 : (0:ℝ) ≤ c := by positivity
  have cc : (c:ℝ)*(i+2) ≤ 1024 := by
    have l : c*(limOf c+2) ≤ 1024 := by rcases hc with rfl | rfl <;> decide
    exact_mod_cast (Nat.mul_le_mul_left c (show i+2 ≤ limOf c+2 by omega)).trans l
  have close := close_cell c0 cc hr ht
  have two := exp_two
  have h := cell_near (a := c) (X := i) (s := 5) (r := r) (f := mills c) (b := -1) (t := t) (u := 0) (E := 2) (K := 8)
    tot two (by push_cast; field_simp) (fun x => by
      simpa using hasDerivAt_mills top.2.2.2.2 x) ht (by simp) (by simpa using close)
  clear tot
  have s16 : (1:ℝ)/2^r ≤ 1/16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, one_mul]
    calc (16:ℝ) = 2^4 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hr
  have head : ev (ratioCell c i r) 0 = ratioAt c i := by
    rw [ev_head, ratioCell, show grow (c:ℤ) i 5 r 30 0 0 (ratioAt c i) (-2^(115+r)) = (ratioAt c i : ℤ) :: _ from rfl]
    simp
  have e8 := (exp_le_exp.mpr (close 0 right_mem_uIcc)).trans two
  rw [head] at h
  simp only [Int.cast_natCast, zero_div, add_zero, _root_.sub_zero, Nat.cast_pow, Nat.cast_ofNat] at h near e8 ⊢
  rw [show (2:ℝ)^5 = 32 by norm_num, abs_sub_comm ((ratioAt c i : ℝ)/2^110)] at h
  rw [show (2:ℝ)^5 = 32 by norm_num] at e8
  refine h.trans ?_
  have a := mul_le_mul e8 near (abs_nonneg _) (by norm_num)
  have b : 8*(2:ℝ)^(24+r)/2^(110+5+2*r) * |t| ≤ 1/2^88 := by
    have e : 8*(2:ℝ)^(24+r)/2^(110+5+2*r) = 1/2^88*(1/2^r) := by
      rw [show 110+5+2*r = 88+27+r+r by ring, pow_add, pow_add, pow_add, pow_add]
      field_simp; norm_num
    rw [e]
    calc _ ≤ 1/2^88*(1/16)*(1:ℝ) := mul_le_mul (mul_le_mul_of_nonneg_left s16 (by positivity)) ht (abs_nonneg _) (by positivity)
      _ ≤ _ := by norm_num
  refine (add_le_add a b).trans ?_
  norm_num

/-- The ratio is not small on the range of the table. -/
theorem mills_low {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 83/8) : 1/23 ≤ mills 2 x := by
  have a := mills_anti (c := 2) (by norm_num) (show x ∈ Ici (0:ℝ) from h0.le) (show (83/8:ℝ) ∈ Ici (0:ℝ) by norm_num [mem_Ici]) h1
  have n := abs_le.mp ((ratio_near (.inr rfl) (show 332 < topOf 2 by decide)).2 (show 332 ≤ limOf 2 by decide))
  have t : 2^110 ≤ 22*ratioAt 2 332 := by decide +kernel
  have t : (2:ℝ)^110 ≤ 22*(ratioAt 2 332 : ℕ) := by exact_mod_cast t
  have t : 1/22 ≤ ((ratioAt 2 332 : ℕ) : ℝ)/2^110 := by rw [le_div_iff₀ (by positivity)]; linarith
  rw [show ((332:ℕ):ℝ)/32 = 83/8 by norm_num] at n
  have e : (2:ℝ)^24/2^110 ≤ 1/2^80 := by norm_num
  have : (1:ℝ)/2^80 ≤ 1/22 - 1/23 := by norm_num
  linarith [n.1, n.2]

theorem erfcx_mills (x : ℝ) : erfcx x = 2/√π*mills 2 x := by
  have s : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  rw [mills, show ((2:ℕ):ℝ)/2 = 1 by norm_num, sqrt_one, one_mul]; field_simp

theorem fit_length : (ints tailT).length = 14 := by rw [ints_length]; decide +kernel

/-- **The fit of the C code.** Its polynomial of `1/(x+2) - 3/16` is near `x*erfcx x`. -/
theorem fit_near {x : ℝ} (h0 : 3/2 ≤ x) (h1 : x < 83/8) :
    |Erf.poly tailT (1/(x+2) - 3/16) - x*erfcx x| ≤ (1/2^45+1/2^75)*(x*erfcx x) := by
  -- The cell.
  obtain ⟨n, n0, n1⟩ : ∃ n : ℕ, (n:ℝ) ≤ x*8 ∧ x*8 < n+1 := ⟨⌊x*8⌋₊, Nat.floor_le (by linarith), Nat.lt_floor_add_one _⟩
  have n2 : 12 ≤ n := by
    have : (12:ℝ) < n+1 := by linarith
    have : 12 < n+1 := by exact_mod_cast this
    omega
  have n3 : n < 83 := by
    have : (n:ℝ) < 83 := by linarith
    exact_mod_cast this
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le n2
  have ok := fit_ok (k := k) (by omega)
  obtain ⟨tot, below⟩ := fitOk_spec ok
  have lim : 50+4*k ≤ limOf 2 := by have : limOf 2 = 332 := rfl; omega
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (x - ((50+4*k : ℕ) : ℝ)/32)*16 := ⟨_, rfl⟩
  push_cast at n0 n1
  have t1 : |t| ≤ 1 := by rw [ht, abs_le]; push_cast; constructor <;> linarith
  have xt : x = ((50+4*k : ℕ) : ℝ)/32 + t/2^4 := by rw [ht]; ring
  have cell := ratio_cell (.inr rfl) lim le_rfl tot t1
  rw [← xt] at cell
  have b := below_sound below t1
  have i0 : (0:ℝ) ≤ ((50+4*k : ℕ) : ℝ) := by positivity
  generalize hi : 50+4*k = i at *
  have A : ev [320-3*(i:ℤ), -6] t = 32*(16-3*(x+2)) := by simp only [ev]; push_cast; rw [xt]; ring
  have B : ev [16*((i:ℤ)+64), 32] t = 512*(x+2) := by simp only [ev]; push_cast; rw [xt]; ring
  have X : ev [(i:ℤ), 2] t = 32*x := by simp only [ev]; push_cast; rw [xt]; ring
  have B0 : 0 < 512*(x+2) := by linarith
  obtain ⟨q, p⟩ := ev_hom [320-3*(i:ℤ), -6] [16*((i:ℤ)+64), 32] t (by rw [B]; exact B0.ne') (ints tailT)
  rw [fit_length, B] at q
  rw [fit_length, A, B, ev_ints, show 32*(16-3*(x+2))/(512*(x+2)) = 1/(x+2) - 3/16 by
    have : x+2 ≠ 0 := by linarith
    field_simp; ring] at p
  rw [ev_plus, ev_scaled, ev_scaled, fitR, ev_scaled, ev_times, ev_times, X, fitG, q, p] at b
  -- The numbers.
  have M0 := mills_pos (c := 2) (by norm_num) x
  have M1 := mills_low (by linarith) h1.le
  have k0 := abs_le.mp kappa_near
  have k1 := factor_ge
  have k2 := factor_le
  have D0 : 0 < (512*(x+2))^14 := by positivity
  rw [erfcx_mills]
  generalize Erf.poly tailT (1/(x+2) - 3/16) = G at *
  generalize ev (ratioCell 2 i 4) t = R at *
  generalize (512*(x+2))^14 = D at *
  generalize 2/√π = q0 at *
  generalize mills 2 x = M at *
  have cell := abs_le.mp cell
  -- The product of the approximations.
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = x*(kappa/2^98*(R/2^110)) := ⟨_, rfl⟩
  have b : |2^45*(G - F)| ≤ F := by
    have e1 : ((2^(64+45) : ℤ) : ℝ)*(D*(G*2^149)) + ((-2^45 : ℤ) : ℝ)*(kappa*(32*x*R*D)) = 2^45*(G-F)*(D*2^213) := by
      rw [hF]; push_cast; ring
    have e2 : ((kappa : ℤ) : ℝ)*(32*x*R*D) = F*(D*2^213) := by rw [hF]; push_cast; ring
    have e3 : ((kappa : ℕ) : ℝ)*(32*x*R*D) = F*(D*2^213) := by rw [hF]; ring
    push_cast at b e1 e2
    rw [e1, e3, abs_mul, abs_of_pos (show 0 < D*2^213 by positivity)] at b
    exact le_of_mul_le_mul_right b (by positivity)
  have b := abs_le.mp b
  have x0 : 0 < x := by linarith
  have near : |F - x*(q0*M)| ≤ x*(q0*M)/2^76 := by
    have d : kappa/2^98*(R/2^110) - q0*M = kappa/2^98*(R/2^110 - M) + (kappa/2^98 - q0)*M := by ring
    have a1 : |(kappa:ℝ)/2^98*(R/2^110 - M)| ≤ 1.2*(1/2^82) := by
      refine mul_le_abs (abs_le.mpr ?_) (abs_le.mpr cell)
      norm_num at k0 k1 k2 ⊢; constructor <;> linarith
    have a2 : |((kappa:ℝ)/2^98 - q0)*M| ≤ 1/2^97*M :=
      mul_le_abs (abs_le.mpr ⟨by linarith [k0.2], by linarith [k0.1]⟩) (abs_of_pos M0).le
    rw [hF, ← mul_sub, abs_mul, abs_of_pos x0, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ x0.le
    rw [d]
    refine (abs_add_le _ _).trans ((add_le_add a1 a2).trans ?_)
    have : 1.12*M ≤ q0*M := mul_le_mul_of_nonneg_right k1 M0.le
    norm_num at *; linarith
  have near := abs_le.mp near
  have V0 : 0 < x*(q0*M) := mul_pos x0 (mul_pos (by linarith) M0)
  generalize x*(q0*M) = V at *
  rw [abs_le]
  norm_num at *
  constructor <;> linarith
end
/-! ### Quotients, and sums and products that are normalized -/

section
open AsIf AsIf.Erf AsIf.MathCore AsIf.EFT AsIf.EFT.Lane AsIf.Grid AsIf.Alg Softsign
open AsIf.Mills (tailT)

variable {r p d : DF} {a b : W}

/-- `Softsign.quotient` for a divisor up to `2^58`. -/
theorem quotient_wide (ha : finite a) (hb : finite b) (lo : 1/2^4 ≤ real b) (hi : real b ≤ 2^58)
    (h : |real a| ≤ 2^60) : finite (fdiv a b) ∧
      |real b * real (fdiv a b) - real a| ≤ 1/2^24 * |real b * real (fdiv a b)| + 1/2^92 := by
  have pb : |real b| = real b := abs_of_pos (by linarith)
  obtain ⟨f, e⟩ := div_real ha hb (by intro z; rw [z] at lo; norm_num at lo) (by
    rw [pb]; norm_num at *; linarith)
  refine ⟨f, e.trans ?_⟩
  rw [mul_add, abs_mul, ← mul_assoc, mul_comm |real b| (1/2^24), mul_assoc, pb]
  norm_num at *; linarith

/-- `r - p` for a pair `p` that is close to `r`. -/
theorem sub_cancel_real {A : ℝ} (hr : Ok r) (own : Pair (val p.hi + val p.lo) p) (big : |real r.hi| = A)
    (A1 : A ≤ 2^30) (A0 : 1/2^10 ≤ A) (close : |real p.hi - real r.hi| ≤ 1/2^20 * A) :
    finite (asif_df_add r ⟨fneg p.hi, fneg p.lo⟩).hi ∧ finite (asif_df_add r ⟨fneg p.hi, fneg p.lo⟩).lo ∧
      |dv (asif_df_add r ⟨fneg p.hi, fneg p.lo⟩) - (dv r - dv p)| ≤ (4/2^48 + 1/2^60) * A ∧
      |real (asif_df_add r ⟨fneg p.hi, fneg p.lo⟩).lo| ≤ 1/2^42 * A := by
  have hp : finite p.hi := own.hi
  have hl : finite p.lo := own.lo
  obtain ⟨sign, r1, r2⟩ := near_words (x := r.hi) (h := p.hi) (close.trans (by rw [big]; linarith))
  obtain ⟨fd, ed, -⟩ := cancel (h := p.hi) (l := p.lo) hr.hi own sign r1 r2
  have nh : finite (fneg p.hi) := finite_neg hp
  have vh : val (fneg p.hi) = -val p.hi := neg_val p.hi
  have sum : finite (fadd r.hi (fneg p.hi)) ∧ val (fadd r.hi (fneg p.hi)) = val r.hi - val p.hi := ⟨fd, ed⟩
  have back : finite (fsub (fadd r.hi (fneg p.hi)) r.hi) := (fsub_exact sum.1 hr.hi (by
    rw [sum.2, show val r.hi - val p.hi - val r.hi = val (fneg p.hi) by omega]; exact fits nh)).1
  have s := pair_2sum hr.hi nh sum.1 back
  have s0 : val (asif_df_2sum r.hi (fneg p.hi)).lo = 0 := by
    have := s.sum
    change val (fadd r.hi (fneg p.hi)) + _ = _ at this
    omega
  have sh : real (asif_df_2sum r.hi (fneg p.hi)).hi = real r.hi - real p.hi := by
    unfold real
    rw [show val (asif_df_2sum r.hi (fneg p.hi)).hi = val r.hi - val p.hi from sum.2]
    push_cast; ring
  have ps := (ok_of_pair own).1.small
  have rs := hr.small
  have pn := abs_near close
  rw [big] at rs pn
  obtain ⟨o2, e2⟩ := two_real hr.lo (finite_neg hl) (by
    change _ + |real (fneg p.lo)| ≤ _
    rw [real_neg, abs_neg]; crunch)
  change dv (asif_df_2sum r.lo (fneg p.lo)) = real r.lo + real (fneg p.lo) at e2
  rw [real_neg] at e2
  unfold asif_df_add
  dsimp only
  change Ok (asif_df_2sum r.lo (fneg p.lo)) at o2
  have fs := s.hi
  have fsl := s.lo
  generalize asif_df_2sum r.hi (fneg p.hi) = S at *
  generalize asif_df_2sum r.lo (fneg p.lo) = T at *
  have Ts := o2.small
  have Tb : |real T.hi| ≤ (2/2^24 + 1/2^40) * A := by
    have t := abs_add_le (dv T) (-real T.lo)
    rw [abs_neg, show dv T + -real T.lo = real T.hi by unfold dv; ring, e2] at t
    have := abs_add_le (real r.lo) (-real p.lo)
    rw [abs_neg] at this
    crunch
  have u := fadd_exact fsl o2.hi (by rw [s0, Int.zero_add]; exact fits o2.hi)
  have ur : real (fadd S.lo T.hi) = real T.hi := by
    unfold real; rw [u.2, s0, Int.zero_add]
  have fu := u.1
  generalize fadd S.lo T.hi = L at *
  rw [abs_sub_comm, ← sh] at close
  obtain ⟨g1, g2, d2, h2, l2⟩ := fast_crude fs fu (by rw [ur]; crunch)
  rw [ur] at d2 h2 l2
  have t2 := abs_add_le (real S.hi) (real T.hi)
  generalize asif_df_fast2sum S.hi L = V at *
  have vl : |real V.lo| ≤ 1/2^40 * A := by crunch
  have vh : |real V.hi| ≤ 1/2^19 * A := by crunch
  have t3 := abs_add_le (real V.lo) (real T.lo)
  obtain ⟨f3, d3⟩ := add_real g2 o2.lo (by crunch)
  have n3 := abs_near d3
  generalize fadd V.lo T.lo = N at *
  have l3 : |real N| ≤ 1/2^39 * A := by crunch
  obtain ⟨k1, k2, d4, h4, l4⟩ := fast_crude g1 f3 (by crunch)
  have t4 := abs_add_le (real V.hi) (real N)
  generalize asif_df_fast2sum V.hi N = Z at *
  refine ⟨k1, k2, ?_, by crunch⟩
  have a1 := abs_add_le (dv Z - (real V.hi + real N)) (real N - (real V.lo + real T.lo))
  have a2 := abs_add_le (dv Z - (real V.hi + real N) + (real N - (real V.lo + real T.lo)))
    (dv V - (real S.hi + real T.hi))
  rw [show dv Z - (real V.hi + real N) + (real N - (real V.lo + real T.lo)) +
    (dv V - (real S.hi + real T.hi)) = dv Z - (dv r - dv p) by
      have : dv T = real T.hi + real T.lo := rfl
      have : dv V = real V.hi + real V.lo := rfl
      have : dv r = real r.hi + real r.lo := rfl
      have : dv p = real p.hi + real p.lo := rfl
      linarith] at a2
  crunch

/-- The result of `asif_df_add_f` is normalized. -/
theorem addf_pair {q : W} (hr : finite r.hi) (hr' : finite r.lo) (rs : |real r.lo| ≤ 1/2^23 * |real r.hi|)
    (hq : finite q) (h : |real r.hi| + |real q| ≤ 2^90)
    (grow : |real r.hi| ≤ 2^20 * |real r.hi + real q|) : ∃ x, Pair x (asif_df_add_f r q) := by
  obtain ⟨o1, e1⟩ := two_real hr hq (by crunch)
  unfold asif_df_add_f
  dsimp only
  generalize asif_df_2sum r.hi q = S at *
  have Ss := o1.small
  have t1 := abs_add_le (dv S) (-real S.lo)
  rw [abs_neg, show dv S + -real S.lo = real S.hi by unfold dv; ring, e1] at t1
  have t2 := abs_add_le (real S.hi) (real S.lo)
  rw [show real S.hi + real S.lo = dv S from rfl, e1] at t2
  have t3 := abs_add_le (real S.lo) (real r.lo)
  have t4 := abs_add_le (real r.hi) (real q)
  obtain ⟨f1, d1⟩ := add_real o1.lo hr' (by crunch)
  have n1 := abs_near d1
  generalize fadd S.lo r.lo = L at *
  have order : |real L| ≤ |real S.hi| := by crunch
  have t5 := abs_add_le (real S.hi) (real L)
  exact ⟨_, fast_pair o1.hi f1 (by crunch) order⟩

set_option maxHeartbeats 2000000 in
/-- **`asif_df_div` of two pairs.** The error is `7*2^-48` and higher powers of `2^-24`. -/
theorem df_div_pair (hr : Ok r) (hd : Ok d) (dl : 1/2^4 ≤ real d.hi) (dh : real d.hi ≤ 2^58)
    (xl : 1/2^4 ≤ |real r.hi|) (xh : |real r.hi| ≤ 4) :
    Ok (asif_df_div r d) ∧ (∃ x, Pair x (asif_df_div r d)) ∧
      |dv d * dv (asif_df_div r d) - dv r| ≤ (7/2^48 + 1/2^53) * |real r.hi| := by
  have ds := hd.small
  have rs := hr.small
  have Bp : 0 < real d.hi := by linarith
  have Ba : |real d.hi| = real d.hi := abs_of_pos Bp
  unfold asif_df_div
  dsimp only
  obtain ⟨A, hA⟩ : ∃ A, |real r.hi| = A := ⟨_, rfl⟩
  -- The first quotient.
  obtain ⟨f1, e1⟩ := quotient_wide hr.hi hd.hi dl dh (by crunch)
  have n1 := abs_near e1
  have m1 := abs_near (x := real r.hi) (y := real d.hi * real (fdiv r.hi d.hi))
    (le_of_eq_of_le (abs_sub_comm _ _) e1)
  rw [hA] at rs xl xh n1 m1 ⊢
  generalize fdiv r.hi d.hi = q1 at *
  obtain ⟨⟨_, pair⟩, h1, g1⟩ := mulf_real hd f1 (by crunch) (by crunch)
  have sum1 := pair.sum
  have c1 : |real (asif_df_mul_f d q1).hi - real r.hi| ≤ 1/2^20 * A := by
    have := abs_add_le (real (asif_df_mul_f d q1).hi - real d.hi * real q1) (real d.hi * real q1 - real r.hi)
    rw [sub_add_sub_cancel] at this
    crunch
  have own : Pair (val (asif_df_mul_f d q1).hi + val (asif_df_mul_f d q1).lo) (asif_df_mul_f d q1) := by
    rw [sum1]; exact pair
  generalize asif_df_mul_f d q1 = p1 at *
  obtain ⟨o1, o1', v1, R1l⟩ := sub_cancel_real hr own hA (by linarith) (by linarith) c1
  generalize asif_df_add r ⟨fneg p1.hi, fneg p1.lo⟩ = R1 at *
  -- The first remainder.
  have b1 := mul_small (z := real q1) ds
  have w1 : |dv r - dv p1| ≤ 7/2^25 * A := by
    have a1 := abs_add_le (-(dv p1 - dv d * real q1)) (-(real d.hi * real q1 - real r.hi))
    have a2 := abs_add_le (-(dv p1 - dv d * real q1) + -(real d.hi * real q1 - real r.hi))
      (-(real d.lo * real q1))
    have a3 := abs_add_le (-(dv p1 - dv d * real q1) + -(real d.hi * real q1 - real r.hi) +
      -(real d.lo * real q1)) (real r.lo)
    rw [show -(dv p1 - dv d * real q1) + -(real d.hi * real q1 - real r.hi) + -(real d.lo * real q1) +
      real r.lo = dv r - dv p1 by unfold dv; ring] at a3
    rw [abs_neg, abs_neg] at a1
    rw [abs_neg] at a2
    crunch
  have R1d : |dv R1| ≤ 8/2^25 * A := by
    have t := abs_add_le (dv R1 - (dv r - dv p1)) (dv r - dv p1)
    rw [sub_add_cancel] at t
    crunch
  have R1h : |real R1.hi| ≤ 9/2^25 * A := by
    have t := abs_add_le (dv R1) (-real R1.lo)
    rw [abs_neg, show dv R1 + -real R1.lo = real R1.hi by unfold dv; ring] at t
    crunch
  -- The second quotient.
  obtain ⟨f2, e2⟩ := quotient_wide o1 hd.hi dl dh (by crunch)
  have n2 := abs_near e2
  generalize fdiv R1.hi d.hi = q2 at *
  obtain ⟨k1, k2, h2, l2, g2⟩ := mulf_crude hd f2 (by crunch)
  generalize asif_df_mul_f d q2 = p2 at *
  obtain ⟨j1, j2, g3, l3⟩ := add_crude (r := R1) (s := ⟨fneg p2.hi, fneg p2.lo⟩) (M := 1/2^21 * A)
    o1 o1' (finite_neg k1) (finite_neg k2) (by crunch) (by crunch)
    (by dsimp only; rw [real_neg, abs_neg]; crunch)
    (by dsimp only; rw [real_neg, abs_neg]; crunch) (by crunch)
  rw [show dv (⟨fneg p2.hi, fneg p2.lo⟩ : DF) = -dv p2 by
    unfold dv; dsimp only; rw [real_neg, real_neg]; ring] at g3 l3
  generalize asif_df_add R1 ⟨fneg p2.hi, fneg p2.lo⟩ = R2 at *
  -- The second remainder.
  have b2 := mul_small (z := real q2) ds
  have w2 : |dv R1 + -dv p2| ≤ 1/2^41 * A := by
    have a1 := abs_add_le (-(dv p2 - dv d * real q2)) (-(real d.hi * real q2 - real R1.hi))
    have a2 := abs_add_le (-(dv p2 - dv d * real q2) + -(real d.hi * real q2 - real R1.hi))
      (-(real d.lo * real q2))
    have a3 := abs_add_le (-(dv p2 - dv d * real q2) + -(real d.hi * real q2 - real R1.hi) +
      -(real d.lo * real q2)) (real R1.lo)
    rw [show -(dv p2 - dv d * real q2) + -(real d.hi * real q2 - real R1.hi) +
      -(real d.lo * real q2) + real R1.lo = dv R1 + -dv p2 by unfold dv; ring] at a3
    rw [abs_neg, abs_neg] at a1
    rw [abs_neg] at a2
    crunch
  have R2h : |real R2.hi| ≤ 1/2^40 * A := by
    have t := abs_add_le (dv R2 - (dv R1 + -dv p2)) (dv R1 + -dv p2)
    have t2 := abs_add_le (dv R2) (-real R2.lo)
    rw [sub_add_cancel] at t
    rw [abs_neg, show dv R2 + -real R2.lo = real R2.hi by unfold dv; ring] at t2
    crunch
  -- The third quotient.
  obtain ⟨f3, e3⟩ := quotient_wide j1 hd.hi dl dh (by crunch)
  have n3 := abs_near e3
  generalize fdiv R2.hi d.hi = q3 at *
  have b3 := mul_small (z := real q3) ds
  have scale {y z c : ℝ} (h : |real d.hi * y| ≤ c * |real d.hi * z|) : |y| ≤ c * |z| := by
    rw [abs_mul, abs_mul, Ba, mul_left_comm] at h
    exact le_of_mul_le_mul_left h Bp
  have plain (y : ℝ) : |y| ≤ 16 * |real d.hi * y| := by
    rw [abs_mul, Ba]
    nlinarith [abs_nonneg y]
  have s2 : |real q2| ≤ 1/2^20 * |real q1| := scale (by crunch)
  have s3 : |real q3| ≤ 1/2^36 * |real q1| := scale (by crunch)
  have q1b := plain (real q1)
  have q10 := abs_nonneg (real q1)
  have t12 := abs_add_le (real q1) (real q2)
  obtain ⟨o4, v4⟩ := fast_real f1 f2 (by crunch) (by crunch)
  generalize asif_df_fast2sum q1 q2 = S at *
  have Ss := o4.small
  have Sh : |real S.hi - real q1| ≤ 1/2^18 * |real q1| := by
    have t := abs_add_le (real q2) (-real S.lo)
    rw [abs_neg, show real q2 + -real S.lo = real S.hi - real q1 by unfold dv at v4; linarith] at t
    have t2 := abs_near (le_refl |real S.hi - real q1|)
    clear plain scale
    crunch
  have Sn := abs_near Sh
  have Sm := abs_near (x := real q1) (y := real S.hi) (le_of_eq_of_le (abs_sub_comm _ _) Sh)
  have grow := abs_add_le (real S.hi + real q3) (-real q3)
  rw [abs_neg, add_neg_cancel_right] at grow
  have norm := addf_pair o4.hi o4.lo (by crunch) f3 (by crunch) (by crunch)
  obtain ⟨o5, t, t1, _, _, g5⟩ := addf_real o4.hi o4.lo (by crunch) f3 (by crunch) (by crunch)
  refine ⟨o5, norm, ?_⟩
  clear norm
  generalize asif_df_add_f S q3 = V at *
  -- Collect the errors.
  have last : |dv d * (dv V - (dv S + real q3))| ≤ (1/2^48 + 1/2^57) * A := by
    have D : |dv d| ≤ (1 + 1/2^24) * real d.hi := by
      have := abs_add_le (real d.hi) (real d.lo)
      unfold dv
      rw [Ba] at this ds
      linarith
    have e : |dv V - (dv S + real q3)| ≤ (1/2^48 + 1/2^58) * |real q1| := by crunch
    calc |dv d * (dv V - (dv S + real q3))|
        ≤ (1 + 1/2^24) * real d.hi * ((1/2^48 + 1/2^58) * |real q1|) := by
          rw [abs_mul]
          exact mul_le_mul D e (abs_nonneg _) (by positivity)
      _ = (1 + 1/2^24) * (1/2^48 + 1/2^58) * |real d.hi * real q1| := by rw [abs_mul, Ba]; ring
      _ ≤ _ := by crunch
  have split : dv d * dv V - dv r = (dv R1 - (dv r - dv p1)) + -(dv p1 - dv d * real q1) +
      -(dv p2 - dv d * real q2) + real d.lo * real q3 + (real d.hi * real q3 - real R2.hi) + -real R2.lo +
      (dv R2 - (dv R1 + -dv p2)) + dv d * (dv V - (dv S + real q3)) := by
    rw [v4]; unfold dv; ring
  rw [split]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add_left (abs_add_le _ _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _) _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left
    (abs_add_le _ _) _) _) _) _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left
    (abs_add_le _ _) _) _) _) _) _) _).trans ?_
  rw [abs_neg, abs_neg, abs_neg]
  clear split scale plain
  crunch

theorem Fit.size {r : DF} {A : ℝ} (h : Fit A r) : |dv r| ≤ (1+1/2^23)*A ∧ |real r.lo| ≤ 1/2^23*A := by
  have t := abs_add_le (real r.hi) (real r.lo)
  have h1 := h.big
  have h2 := h.small
  have h0 := abs_nonneg (real r.hi)
  change |real r.hi + real r.lo| ≤ _ ∧ _
  constructor <;> crunch

theorem Fit.mono {r : DF} {A B : ℝ} (h : Fit A r) (le : A ≤ B) : Fit B r :=
  ⟨h.hi, h.lo, h.big.trans le, h.small.trans (mul_le_mul_of_nonneg_left le (by positivity))⟩

theorem Ok.fit {r : DF} (o : Ok r) : Fit |real r.hi| r := by
  have s := o.small
  have := abs_nonneg (real r.hi)
  exact ⟨o.hi, o.lo, le_rfl, by crunch⟩

/-- The sum is normalized when at most ten bits cancel. -/
theorem add_pair {s : DF} {A B : ℝ} (h : Fit A r) (g : Fit B s) (hi : A+B ≤ 2^60) (big : A+B ≤ 2^10 * |dv r + dv s|) :
    ∃ x, Pair x (asif_df_add r s) := by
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
  rw [d0, ← e1, ← e2] at big
  have H2 : |dv (asif_df_2sum r.lo s.lo)| ≤ (1+1/2^9)/2^24*(A+B) := by rw [e2]; linarith
  have H1 : |dv (asif_df_2sum r.hi s.hi)| ≤ A + B := by rw [e1]; linarith
  clear d0 e1 e2 T1 T2 r0 r1 h3 h4 g3 g4
  generalize asif_df_2sum r.hi s.hi = S at *
  generalize asif_df_2sum r.lo s.lo = T at *
  generalize A+B = X at *
  have t0 := abs_add_le (dv S) (dv T)
  have X0 : 0 ≤ X := (abs_nonneg _).trans H1
  have B1 : 1/2^11*X ≤ |dv S| := by crunch
  have p1 := parts_of o1
  have p2 := parts_of o2
  have q2 := o2.small
  have t1 := abs_add_le (real S.hi) (real S.lo)
  change |dv S| ≤ _ at t1
  have Sh : 1/2^12*X ≤ |real S.hi| := by crunch
  have Su : |real S.hi| ≤ (1+1/2^23)*X := by crunch
  have t3 := abs_add_le (real S.lo) (real T.hi)
  obtain ⟨f1, d1⟩ := add_real o1.lo o2.hi (by crunch)
  have n1 := abs_near d1
  generalize fadd S.lo T.hi = U at *
  have Uh : |real U| ≤ 1/2^21*X := by crunch
  have t4 := abs_add_le (real S.hi) (real U)
  have t5 := abs_add_le (real S.hi + real U) (-real U)
  rw [abs_neg, add_neg_cancel_right] at t5
  obtain ⟨o, e⟩ := fast_real o1.hi f1 (by crunch) (by crunch)
  have p := parts_of o
  rw [e] at p
  have t6 := abs_add_le (real (asif_df_fast2sum S.hi U).hi) (real (asif_df_fast2sum S.hi U).lo)
  change |dv (asif_df_fast2sum S.hi U)| ≤ _ at t6
  rw [e] at t6
  generalize asif_df_fast2sum S.hi U = V at *
  have t7 := abs_add_le (real V.lo) (real T.lo)
  obtain ⟨f2, d2⟩ := add_real o.lo o2.lo (by crunch)
  have n2 := abs_near d2
  generalize fadd V.lo T.lo = N at *
  have Nh : |real N| ≤ 1/2^20*X := by crunch
  have t8 := abs_add_le (real V.hi) (real N)
  exact ⟨_, fast_pair o.hi f2 (by crunch) (by crunch)⟩

/-- The product is normalized when the bounds are within ten bits of the words. -/
theorem mul_pair {s : DF} {A B : ℝ} (h : Fit A r) (g : Fit B s) (lo : 1/2^60 ≤ A*B) (hi : A*B ≤ 2^60)
    (big : A*B ≤ 2^10 * |real r.hi*real s.hi|) : ∃ x, Pair x (asif_df_mul r s) := by
  have M := mul_le_abs h.big g.big
  have N1 := mul_le_abs h.small g.big
  have N2 := mul_le_abs h.big g.small
  rw [show (1+1/2^9)/2^24*A*B = (1+1/2^9)/2^24*(A*B) by ring] at N1
  rw [show A*((1+1/2^9)/2^24*B) = (1+1/2^9)/2^24*(A*B) by ring] at N2
  obtain ⟨f1, f2, s0, p1, p2⟩ := prod_real h.hi g.hi (M.trans (by crunch))
  have t := abs_add_le (real r.lo*real s.hi) (real (asif_df_2prod r.hi s.hi).lo)
  obtain ⟨f3, e3⟩ := fma_real h.lo g.hi f2 (by crunch)
  have n3 := abs_near e3
  have back := abs_near (x := real r.hi*real s.hi) (y := real (asif_df_2prod r.hi s.hi).hi)
    (le_of_eq_of_le (abs_sub_comm _ _) p1)
  have n1 := abs_near p1
  unfold asif_df_mul
  dsimp only
  generalize asif_df_2prod r.hi s.hi = P at *
  generalize fmaf r.lo s.hi P.lo = k at *
  have t' := abs_add_le (real r.hi*real s.lo) (real k)
  obtain ⟨f4, e4⟩ := fma_real h.hi g.lo f3 (by crunch)
  have n4 := abs_near e4
  generalize fmaf r.hi s.lo k = l at *
  generalize real r.hi*real s.hi = m at *
  generalize real r.lo*real s.hi = n at *
  generalize real r.hi*real s.lo = o at *
  generalize A*B = X at *
  have ll : |real l| ≤ 1/2^21*X := by crunch
  have t1 := abs_add_le (real P.hi) (real l)
  exact ⟨_, fast_pair f1 f4 (by crunch) (by crunch)⟩

/-- A real number for a pair with a positive value, in integers. -/
theorem pair_word {x : ℤ} {r : DF} (p : Alg.Pair x r) (pos : 0 < dv r) : Exp.Pair r.hi r.lo := by
  have e := (ok_of_pair p).2
  have x0 : 0 < x := by
    have : 0 < (x:ℝ)/2^149 := e ▸ pos
    have := (div_pos_iff_of_pos_right (show (0:ℝ) < 2^149 by positivity)).mp this
    exact_mod_cast this
  have h0 : 0 < val r.hi := by
    have s := p.small
    have := p.sum
    omega
  exact ⟨p.hi, p.lo, Atanpi.normal_of_pair p x0 h0⟩

/-- The scaling step rounds once, for a positive pair that is not tiny. -/
theorem scaled_nearest {r : DF} {k : W} (p : Exp.Pair r.hi r.lo) (lo : 1/2^29 ≤ dv r)
    (hi : dv r ≤ 4) (k1 : -2^30 ≤ k.toInt) (k2 : k.toInt ≤ 2^30) :
    Nearest (dv r*(2:ℝ)^k.toInt) (asif_mc_scale_df_pow2 r k) := by
  obtain ⟨h, l⟩ := r
  have d : dv (⟨h, l⟩ : DF) = ((val h + val l : ℤ) : ℝ)/2^149 := by unfold dv real; push_cast; ring
  rw [d] at lo hi ⊢
  have lo : (2:ℤ)^120 ≤ val h + val l := by
    have : ((2^120 : ℤ) : ℝ) ≤ ((val h + val l : ℤ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)] at lo; refine le_trans (le_of_eq ?_) lo; norm_num
    exact_mod_cast this
  have hi : val h + val l ≤ 2^151 := by
    have : ((val h + val l : ℤ) : ℝ) ≤ ((2^151 : ℤ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)] at hi; refine hi.trans (le_of_eq ?_); norm_num
    exact_mod_cast this
  have y := Mills.scale_wide (p := k.toInt.toNat) (q := (-k.toInt).toNat) p.hi p.lo p.sum lo hi (by omega) k1 k2
  have N : (((val h + val l).natAbs : ℕ) : ℝ) = ((val h + val l : ℤ) : ℝ) := by
    have : (((val h + val l).natAbs : ℕ) : ℤ) = val h + val l := by omega
    have := congrArg (Int.cast (R := ℝ)) this
    rwa [Int.cast_natCast] at this
  have e : (2:ℝ)^k.toInt = 2^k.toInt.toNat/2^(-k.toInt).toNat := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (by norm_num)]; congr 1; omega
  refine ⟨?_, fun i hi => ?_⟩
  · rw [y, ← F_inf]; exact (round_correct F (Nat.pow_pos (by decide)) _).1
  · rw [_root_.AsIf.MathCore.round_cut (g := 0) y hi, e]
    generalize k.toInt.toNat = p
    generalize (-k.toInt).toNat = q
    have S : (0:ℝ) < 2^200*2^q := by positivity
    have a : cut i = ((mid i*2^(q+50+8*0) : ℕ) : ℝ)/(2^200*2^q) := by
      unfold cut; push_cast
      rw [show q+50+8*0 = q+50 by omega, pow_add, show (2:ℝ)^200 = 2^150*2^50 by norm_num]
      field_simp
    have b : ((val h + val l : ℤ) : ℝ)/2^149*(2^p/2^q) = (((val h + val l).natAbs*2^(51+8*0)*2^p : ℕ) : ℝ)/(2^200*2^q) := by
      rw [Nat.cast_mul, Nat.cast_mul, N]
      push_cast
      rw [show (2:ℝ)^200 = 2^149*2251799813685248 by norm_num]
      field_simp
    rw [a, b, div_lt_div_iff_of_pos_right S, div_left_inj₀ S.ne', Nat.cast_lt, Nat.cast_inj]

/-! ### One rounding of a sum of three words, and the tail of the C code -/

theorem ok_norm {h l : W} (p : Exp.Pair h l) : Ok ⟨h, l⟩ := by
  refine ⟨p.hi, p.lo, ?_⟩
  have k : 2^24*(val l).natAbs ≤ (val h).natAbs := by
    rcases p.gap with z | ⟨s, -, a, b⟩
    · rw [z]; simp
    · generalize 2^s = P at a b; omega
  unfold real
  exact natAbs_real k

theorem nearest_round {T : ℕ} {w : W} (h : w.toNat = round F 1 T) : Nearest ((T:ℝ)/2^149) w := by
  have c := round_correct F (d := 1) (by decide) T
  rw [← h, F_inf] at c
  refine ⟨c.1, fun i hi => ?_⟩
  rw [c.2 i hi]
  unfold Above
  rw [Nat.one_mul, Nat.one_mul]
  have key : cut i = ((mid i : ℕ) : ℝ)/2^150 := rfl
  have r : (T:ℝ)/2^149 = ((2*T : ℕ) : ℝ)/2^150 := by push_cast; rw [show (2:ℝ)^150 = 2*2^149 by norm_num]; field_simp
  rw [key, r, div_lt_div_iff_of_pos_right (by positivity), div_left_inj₀ (by positivity), Nat.cast_lt, Nat.cast_inj]
  exact Iff.rfl

/-- The sum of three words is rounded once. -/
theorem rto_nearest {a b c : W} (fa : finite a) (fb : finite b) (fc : finite c) (small : 32*(|real b| + |real c|) ≤ |real a|)
    (lim : |real a| ≤ 2^60) (pos : 0 < real a + real b + real c) :
    Nearest (real a + real b + real c) (asif_mc_rto_add3 a b c) := by
  have P : (0:ℝ) < 2^149 := by positivity
  have n (w : W) : |real w| = ((val w).natAbs : ℝ)/2^149 := by
    unfold real; rw [abs_div, abs_of_pos P, abs_int]
  have s : 32*((val b).natAbs + (val c).natAbs) ≤ (val a).natAbs := by
    have t : (32:ℝ)*((val b).natAbs + (val c).natAbs) ≤ (val a).natAbs := by
      rw [n, n, n, ← add_div, mul_div_assoc', div_le_div_iff_of_pos_right P] at small; exact small
    exact_mod_cast t
  have l : (val a).natAbs ≤ 2^240 := by
    have t : ((val a).natAbs : ℝ) ≤ 2^240 := by
      rw [n, div_le_iff₀ P] at lim; exact lim.trans (by norm_num)
    exact_mod_cast t
  have sum : real a + real b + real c = ((val a + val b + val c : ℤ) : ℝ)/2^149 := by unfold real; push_cast; ring
  rw [sum] at pos ⊢
  have S0 : 0 < val a + val b + val c := by
    have := (div_pos_iff_of_pos_right P).mp pos
    exact_mod_cast this
  obtain ⟨-, code, -⟩ := LogTools.rto_sum fa fb fc s (by omega) l
  obtain ⟨T, hT⟩ : ∃ T : ℕ, (T:ℤ) = val a + val b + val c := ⟨(val a + val b + val c).toNat, by omega⟩
  rw [← hT] at code S0 ⊢
  rw [ite_eq_right (by omega), Nat.add_zero, Int.natAbs_natCast] at code
  rw [Int.cast_natCast]
  exact nearest_round code

/-- `asif_df_add_f`, also when the sum cancels. -/
theorem addf_any {q : W} {B D : ℝ} (o : Ok r) (hq : finite q) (b1 : |real r.hi| ≤ B) (b2 : B ≤ 8)
    (d1 : |real r.hi + real q| ≤ D) (d2 : D ≤ B) (q1 : |real q| ≤ 8) :
    Fit (D+B/2^20) (asif_df_add_f r q) ∧ |dv (asif_df_add_f r q) - (dv r + real q)| ≤ (2+1/2^10)/2^48*B := by
  have os := o.small
  obtain ⟨o1, e1⟩ := two_real o.hi hq (by crunch)
  have d0 : dv r + real q = (real r.hi + real q) + real r.lo := by unfold dv; ring
  rw [d0, ← e1]
  rw [← e1] at d1
  unfold asif_df_add_f
  dsimp only
  clear e1 d0
  generalize asif_df_2sum r.hi q = S at *
  have Ss := o1.small
  have Sp := (parts_of o1).1
  have t1 := abs_add_le (real S.lo) (real r.lo)
  obtain ⟨f1, e⟩ := add_real o1.lo o.lo (by crunch)
  have n1 := abs_near (x := real S.lo + real r.lo) (le_of_eq_of_le (abs_sub_comm _ _) e)
  have n2 := abs_near e
  generalize fadd S.lo r.lo = L at *
  have Lu : |real L| ≤ (1+1/2^20)*(|real S.lo| + |real r.lo|) := by crunch
  have t2 := abs_add_le (real S.hi) (real L)
  rcases le_total |real L| |real S.hi| with ord | ord
  · obtain ⟨o2, e2⟩ := fast_real o1.hi f1 (by crunch) ord
    have err : dv (asif_df_fast2sum S.hi L) - (dv S + real r.lo) = real L - (real S.lo + real r.lo) := by
      rw [e2]; unfold dv; ring
    refine ⟨Fit.of_ok (B := D+B/2^21) o2 ?_ (by crunch) (by crunch), ?_⟩
    · rw [e2]; crunch
    · rw [err]; crunch
  · obtain ⟨g1, g2, g3, g4, g5⟩ := fast_any o1.hi f1 (by crunch)
    have t3 := abs_add_le (dv (asif_df_fast2sum S.hi L) - (real S.hi + real L)) (real L - (real S.lo + real r.lo))
    rw [show dv (asif_df_fast2sum S.hi L) - (real S.hi + real L) + (real L - (real S.lo + real r.lo)) =
      dv (asif_df_fast2sum S.hi L) - (dv S + real r.lo) by unfold dv; ring] at t3
    have Ls : |real L| ≤ (1+1/2^18)/2^24*B := by crunch
    refine ⟨⟨g1, g2, by crunch, by crunch⟩, ?_⟩
    crunch

/-- Horner's scheme ends with a normalized pair. -/
theorem horner_norm {f : DF → DF} {x : ℝ} {Q m : ℚ} (hx : |x| ≤ Q*(1+1/2^20))
    (hf : ∀ {r : DF} {A : ℝ}, Fit A r → 1/2^60 ≤ A*Q → A*Q ≤ 2^60 →
      Fit (A*Q*(1+1/2^19)) (f r) ∧ |dv (f r) - dv r*x| ≤ m/2^48*(A*Q)) (m0 : 0 ≤ m)
    {c d : DF} {l : List DF} (ok : (reach Q m (c::d::l)).1 = true) (a1 : ((reach Q m (c::d::l)).2.1 : ℝ) ≤ 2)
    (e1 : ((reach Q m (c::d::l)).2.2 : ℝ) ≤ 1/2^10) (low : 1/2^8 ≤ |Erf.poly (c::d::l) x|) :
    ∃ z, Alg.Pair z (horner f (c::d::l)) := by
  have okl : (reach Q m (d::l)).1 = true := by
    simp only [reach, Bool.and_eq_true] at ok ⊢; exact ok.1.1.1.1
  obtain ⟨F, e⟩ := horner_near hx hf (l := d::l) (by simp) okl
  have hh : horner f (c::d::l) = asif_df_add c (f (horner f (d::l))) := rfl
  have hp : Erf.poly (c::d::l) x = dv c + x*Erf.poly (d::l) x := rfl
  have h1 : (reach Q m (c::d::l)).1 = ((reach Q m (d::l)).1 && wordsOk c && decide (1/2^60 ≤ (reach Q m (d::l)).2.1*Q) &&
    decide ((reach Q m (d::l)).2.1*Q ≤ 2^60) &&
      decide (((val c.hi).natAbs : ℚ)/2^149 + (reach Q m (d::l)).2.1*Q*(1+1/2^19) ≤ 2^60)) := rfl
  have h2 : (reach Q m (c::d::l)).2.1 = (((val c.hi).natAbs : ℚ)/2^149 + (reach Q m (d::l)).2.1*Q*(1+1/2^19))*(1+1/2^19) := rfl
  have h3 : (reach Q m (c::d::l)).2.2 = (reach Q m (d::l)).2.2*(Q*(1+1/2^20)) + (m*((reach Q m (d::l)).2.1*Q) +
    (3+1/2^6)*(((val c.hi).natAbs : ℚ)/2^149 + (reach Q m (d::l)).2.1*Q*(1+1/2^19)))/2^48 := rfl
  rw [h1] at ok
  rw [h2] at a1
  rw [h3] at e1
  rw [hp] at low
  rw [hh]
  clear h1 h2 h3 hh hp okl
  generalize reach Q m (d::l) = R at *
  generalize horner f (d::l) = p at *
  generalize Erf.poly (d::l) x = P at *
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨-, w⟩, x0⟩, x1⟩, c1⟩ := ok
  have w : Fit ((((val c.hi).natAbs : ℚ)/2^149 : ℚ) : ℝ) c := by
    simp only [wordsOk, Bool.and_eq_true, decide_eq_true_eq] at w
    have e : ((((val c.hi).natAbs : ℚ)/2^149 : ℚ) : ℝ) = |real c.hi| := by
      unfold real
      rw [abs_div, abs_int, abs_of_pos (by positivity : (0:ℝ) < 2^149)]; push_cast; rfl
    have n := natAbs_real w.2
    have n : |real c.lo| ≤ 1/2^24 * |real c.hi| := n
    rw [e]
    exact Ok.fit ⟨w.1.1, w.1.2, n⟩
  obtain ⟨s0, x0, x1, c1⟩ := cast_facts x0 x1 c1
  have hs := cast_size (val c.hi).natAbs
  have m0 : (0:ℝ) ≤ m := by exact_mod_cast m0
  obtain ⟨G, g⟩ := hf F x0 x1
  generalize ((((val c.hi).natAbs : ℚ)/2^149 : ℚ) : ℝ) = s at *
  push_cast at a1 e1
  rw [hs] at a1 e1
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = R.2.1*Q := ⟨_, rfl⟩
  rw [← hY] at x0 x1 c1 a1 e1 G g
  have Y0 : 0 ≤ Y := le_trans (by positivity) x0
  have T0 : 0 ≤ s + Y*(1+1/2^19) := add_nonneg s0 (mul_nonneg Y0 (by norm_num))
  have T1 : s + Y*(1+1/2^19) ≤ 2 := by have := mul_nonneg T0 (show (0:ℝ) ≤ 1/2^19 by norm_num); linarith
  have k1 : (m:ℝ)/2^48*Y ≤ (m*Y + (3+1/2^6)*(s + Y*(1+1/2^19)))/2^48 := by
    rw [div_mul_eq_mul_div]; gcongr; linarith
  have k2 := mul_le_abs e hx
  have t1 := abs_add_le (dv c + dv (f p)) (-(dv (f p) - dv p*x))
  have t2 := abs_add_le (dv c + dv (f p) + -(dv (f p) - dv p*x)) (-((dv p - P)*x))
  rw [show dv c + dv (f p) + -(dv (f p) - dv p*x) + -((dv p - P)*x) = dv c + x*P by ring, abs_neg] at t2
  rw [abs_neg] at t1
  refine add_pair w G c1 ?_
  have : 1/2^9 ≤ |dv c + dv (f p)| := by
    norm_num [-abs_mul, -abs_nonneg] at *; linarith
  linarith

theorem real_one : real 0x3f800000#32 = 1 := by
  unfold real; rw [show val 0x3f800000#32 = 2^149 by decide +kernel]; norm_num

/-- The lower end of `x*erfcx x`. -/
theorem ratio_low {x : ℝ} (x0 : 3/2 ≤ x) : 458/1000 ≤ x*erfcx x := by
  have g := erfcx_ge (x := x) (by linarith)
  have k := factor_ge
  have h : 9/22 ≤ x*(x/(2*x^2+1)) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]; nlinarith
  calc (458:ℝ)/1000 ≤ 1.12*(9/22) := by norm_num
    _ ≤ 2/√π*(x*(x/(2*x^2+1))) := mul_le_mul k h (by norm_num) (by linarith)
    _ = x*(2/√π*(x/(2*x^2+1))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left g (by linarith)

/-- The argument of the polynomial in the tail, and its value. `s` is `x+2` up to `2*2^-48`. -/
theorem tail_horner {s u : DF} {x : ℝ} (os : Ok s) (x0 : 3/2 ≤ x) (x1 : x < 83/8) (hs : |dv s - (x+2)| ≤ 2/2^48*(x+2))
    (hu : u = asif_df_add_f (asif_df_div ⟨0x3f800000#32, 0x00000000#32⟩ s) (fneg 0x3e400000#32)) :
    (∃ z, Alg.Pair z (horner (fun p => asif_df_mul p u) tailT)) ∧
      |dv (horner (fun p => asif_df_mul p u) tailT) - Erf.poly tailT (1/(x+2) - 3/16)| ≤ 5/2^48 := by
  obtain ⟨y, hy⟩ : ∃ y, y = x+2 := ⟨_, rfl⟩
  rw [← hy] at hs ⊢
  have y0 : 7/2 ≤ y := by linarith
  have y1 : y < 99/8 := by linarith
  have sv := abs_le.mp hs
  have ss := parts_of os
  have sm := os.small
  have dp : 0 < dv s := by norm_num at *; linarith
  have hp : 0 < real s.hi := by
    by_contra h
    have h := not_lt.mp h
    rw [abs_of_nonpos h] at sm
    have := le_abs_self (real s.lo)
    have : dv s = real s.hi + real s.lo := rfl
    norm_num [-abs_nonneg] at *; linarith
  rw [abs_of_pos hp, abs_of_pos dp] at ss
  rw [abs_of_pos hp] at sm
  have low : 1/2 ≤ real s.hi := by
    have := le_abs_self (real s.lo)
    have : dv s = real s.hi + real s.lo := rfl
    norm_num [-abs_nonneg] at *; linarith
  have r1 := real_one
  obtain ⟨ow, ew⟩ := df_div_real (x := 0x3f800000#32) (z := 0x00000000#32) (d := s) (by unfold finite; decide +kernel)
    (by unfold finite; decide +kernel) (by decide +kernel) os low (by norm_num at *; linarith)
    (by rw [r1, abs_one]; norm_num) (by rw [r1, abs_one]; norm_num)
  rw [r1, abs_one] at ew
  generalize asif_df_div (DF.mk 0x3f800000#32 0x00000000#32) s = w at *
  obtain ⟨X, hX⟩ : ∃ X, X = 1/y := ⟨_, rfl⟩
  have Xy : y*X = 1 := by rw [hX]; field_simp
  have X0 : 8/99 ≤ X := by rw [hX, le_div_iff₀ (by linarith)]; linarith
  have X1 : X ≤ 2/7 := by rw [hX, div_le_iff₀ (by linarith)]; linarith
  have near : |dv w - X| ≤ 145/100/2^48 := by
    have a : |dv s*(dv w - X)| ≤ 503/100/2^48 := by
      have b : |(dv s - y)*X| ≤ 2/2^48 := by
        calc |(dv s - y)*X| ≤ 2/2^48*y*X := by
              rw [abs_mul, abs_of_pos (show 0 < X by linarith)]; exact mul_le_mul_of_nonneg_right hs (by linarith)
          _ = 2/2^48 := by rw [mul_assoc, Xy, mul_one]
      have t := abs_add_le (dv s*dv w - 1) (-((dv s - y)*X))
      rw [show dv s*dv w - 1 + -((dv s - y)*X) = dv s*(dv w - X) by linear_combination (1:ℝ)*Xy, abs_neg] at t
      norm_num [-abs_mul] at *; linarith
    rw [abs_mul, abs_of_pos dp] at a
    have d : 349/100 ≤ dv s := by norm_num at *; linarith
    have := mul_le_mul_of_nonneg_right d (abs_nonneg (dv w - X))
    norm_num at *; linarith
  have wv := abs_le.mp near
  have wp := parts_of ow
  have wpos : 0 < dv w := by norm_num at *; linarith
  rw [abs_of_pos wpos] at wp
  have wd : dv w = real w.hi + real w.lo := rfl
  have wl := abs_le.mp wp.2
  have q1 : real (fneg 0x3e400000#32) = -(3/16) := by
    rw [real_neg]; unfold real; rw [show val 0x3e400000#32 = 3*2^145 by decide +kernel]; norm_num
  obtain ⟨Fu, eu⟩ := addf_any (B := 286/1000) (D := 1068/10000) (q := fneg 0x3e400000#32) ow
    (by unfold finite; decide +kernel) (by norm_num at *; linarith) (by norm_num)
    (by rw [q1, abs_le]; constructor <;> norm_num at * <;> linarith) (by norm_num) (by rw [q1]; norm_num)
  rw [← hu, q1] at eu
  rw [← hu] at Fu
  have Fu : Fit (107/1000) u := ⟨Fu.hi, Fu.lo, Fu.big.trans (by norm_num), Fu.small.trans (by norm_num)⟩
  have du : |dv u - (X - 3/16)| ≤ 203/100/2^48 := by
    have t := abs_add_le (dv u - (dv w + -(3/16))) (dv w - X)
    rw [show dv u - (dv w + -(3/16)) + (dv w - X) = dv u - (X - 3/16) by ring] at t
    norm_num [-abs_mul] at *; linarith
  have Xa : |X - 3/16| ≤ ((107/1000 : ℚ) : ℝ)*(1+1/2^20) := by
    rw [abs_le]; push_cast; constructor <;> norm_num <;> linarith
  rw [← hX]
  have hf : ∀ {r : DF} {A : ℝ}, Fit A r → 1/2^60 ≤ A*((107/1000 : ℚ) : ℝ) → A*((107/1000 : ℚ) : ℝ) ≤ 2^60 →
      Fit (A*((107/1000 : ℚ) : ℝ)*(1+1/2^19)) (asif_df_mul r u) ∧
        |dv (asif_df_mul r u) - dv r*(X - 3/16)| ≤ ((26 : ℚ) : ℝ)/2^48*(A*((107/1000 : ℚ) : ℝ)) := by
    intro r A F l h
    push_cast at l h ⊢
    obtain ⟨G, e⟩ := mul_fit F Fu l h
    refine ⟨G, ?_⟩
    have A0 : 0 ≤ A := by linarith [show (0:ℝ) < 1/2^60 by positivity]
    have t := abs_add_le (dv (asif_df_mul r u) - dv r*dv u) (dv r*(dv u - (X - 3/16)))
    rw [show dv (asif_df_mul r u) - dv r*dv u + dv r*(dv u - (X - 3/16)) = dv (asif_df_mul r u) - dv r*(X - 3/16) by ring] at t
    have k := mul_le_abs F.size.1 du
    norm_num [-abs_mul] at *; linarith
  obtain ⟨ne, k1, k2, k3⟩ := AsIf.Mills.tail_reach
  have H := horner_near (f := fun p => asif_df_mul p u) Xa hf ne k1
  have k2 : ((reach (107/1000) 26 tailT).2.1 : ℝ) ≤ 1 := by exact_mod_cast k2
  have k3 : ((reach (107/1000) 26 tailT).2.2 : ℝ) ≤ 5/2^48 := ((Rat.cast_le (K := ℝ)).mpr k3).trans_eq (by norm_num)
  refine ⟨?_, H.2.trans k3⟩
  have low : 1/2^8 ≤ |Erf.poly tailT (X - 3/16)| := by
    have f := fit_near x0 x1
    have Y := ratio_low x0
    rw [← hy, ← hX] at f
    have f := abs_le.mp f
    refine le_trans ?_ (le_abs_self _)
    norm_num at *; linarith
  have split : ∃ c d l, tailT = c::d::l := ⟨_, _, _, rfl⟩
  obtain ⟨c, d, l, e⟩ := split
  rw [e] at k1 k2 k3 low ⊢
  exact horner_norm Xa hf (by norm_num) k1 (k2.trans (by norm_num)) (k3.trans (by norm_num)) low

/-- The quotient of the polynomial and `x` is `erfcx x`, within `26.5*2^-48`. -/
theorem tail_value {p d : DF} {x : ℝ} (hp : ∃ z, Alg.Pair z p) (hv : |dv p - Erf.poly tailT (1/(x+2) - 3/16)| ≤ 5/2^48)
    (od : Ok d) (dx : dv d = x) (x0 : 3/2 ≤ x) (x1 : x < 83/8) :
    Ok (asif_df_div p d) ∧ |dv (asif_df_div p d) - erfcx x| ≤ 53/2^49*erfcx x := by
  have xp : 0 < x := by linarith
  have f := fit_near x0 x1
  have Y0 := ratio_low x0
  have Y1 : x*erfcx x ≤ 6/10 := by
    have s : (1.7:ℝ) ≤ √π := le_sqrt_of_sq_le (by norm_num; linarith [pi_gt_three])
    have h := mul_le_mul_of_nonneg_left (erfcx_le_inv xp) xp.le
    refine h.trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨z, pz⟩ := hp
  have op := (ok_of_pair pz).1
  have pp := parts_of op
  have ps := op.small
  have dp := parts_of od
  have ds := od.small
  rw [dx, abs_of_pos xp] at dp
  have de : dv d = real d.hi + real d.lo := rfl
  have pe : dv p = real p.hi + real p.lo := rfl
  have dl := abs_le.mp dp.2
  have t := abs_add_le (dv p - Erf.poly tailT (1/(x+2) - 3/16)) (Erf.poly tailT (1/(x+2) - 3/16) - x*erfcx x)
  rw [show dv p - Erf.poly tailT (1/(x+2) - 3/16) + (Erf.poly tailT (1/(x+2) - 3/16) - x*erfcx x) = dv p - x*erfcx x by ring] at t
  generalize Erf.poly tailT (1/(x+2) - 3/16) = G at *
  obtain ⟨Y, hY⟩ : ∃ Y, Y = x*erfcx x := ⟨_, rfl⟩
  rw [← hY] at f Y0 Y1 t
  have pY : |dv p - Y| ≤ 1893/100/2^48*Y := by
    have b : (5:ℝ)/2^48 ≤ 1092/100/2^48*Y := by norm_num at *; linarith
    refine (t.trans (add_le_add hv f)).trans ?_
    have c : (1/2^45+1/2^75)*Y ≤ 801/100/2^48*Y := mul_le_mul_of_nonneg_right (by norm_num) (by linarith)
    refine (add_le_add b c).trans (le_of_eq ?_)
    ring
  have pv := abs_le.mp pY
  have p0 : 0 < dv p := by norm_num at *; linarith
  rw [abs_of_pos p0] at pp
  have pl := abs_le.mp pp.2
  have h0 : 0 < real p.hi := by norm_num at *; linarith
  obtain ⟨o, -, e⟩ := df_div_pair op od (by norm_num at *; linarith) (by norm_num at *; linarith)
    (by rw [abs_of_pos h0]; norm_num at *; linarith) (by rw [abs_of_pos h0]; norm_num at *; linarith)
  refine ⟨o, ?_⟩
  rw [dx, abs_of_pos h0] at e
  rw [abs_of_pos h0] at pp
  generalize asif_df_div p d = v at *
  have t2 := abs_add_le (x*dv v - dv p) (dv p - Y)
  rw [show x*dv v - dv p + (dv p - Y) = x*(dv v - erfcx x) by rw [hY]; ring, abs_mul, abs_of_pos xp] at t2
  refine le_of_mul_le_mul_left ?_ xp
  rw [show x*(53/2^49*erfcx x) = 53/2^49*Y by rw [hY]; ring]
  norm_num [-abs_mul] at *; linarith

/-- `exp_core` for the components of the result. -/
theorem exp_parts {a : DF} {e : ℕ} (h : Exp.Valid a e) {r : DF × W} (hr : r = asif_exp_df_scaled a) :
    Exp.Pair r.1.hi r.1.lo ∧ r.2.toInt.natAbs ≤ 512 ∧
      |dv r.1 - exp (dv a)*(2:ℝ)^(-r.2.toInt)| ≤ (17 + 5*2^e)/2^48*(exp (dv a)*(2:ℝ)^(-r.2.toInt)) ∧
      0.98 ≤ exp (dv a)*(2:ℝ)^(-r.2.toInt) ∧ exp (dv a)*(2:ℝ)^(-r.2.toInt) ≤ 2.02 := by
  have c := exp_core h
  rw [← hr] at c
  obtain ⟨v, k⟩ := r
  exact c

theorem small_rate {s x : ℝ} (h : s ≤ 2^12) (x0 : 0 ≤ x) : s/2^48*x ≤ 1/2^20*x := by
  refine mul_le_mul_of_nonneg_right ?_ x0
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at h ⊢; linarith

/-- The product with the exponential, and the scaling. -/
theorem tail_product {v a : DF} {e : ℕ} {y η : ℝ} (va : Exp.Valid a e) (ov : Ok v) (hv : |dv v - y| ≤ η/2^48*y)
    (_ : 0 ≤ η) (η1 : η ≤ 2^10) (y0 : 1/2^10 ≤ y) (y1 : y ≤ 197/100) :
    (∀ k : W, -2^30 ≤ k.toInt → k.toInt ≤ 2^30 → Nearest (dv (asif_df_mul v (asif_exp_df_scaled a).1)*(2:ℝ)^k.toInt)
      (asif_mc_scale_df_pow2 (asif_df_mul v (asif_exp_df_scaled a).1) k)) ∧
    |dv (asif_df_mul v (asif_exp_df_scaled a).1)*(2:ℝ)^(asif_exp_df_scaled a).2.toInt - y*exp (dv a)| ≤
      (η+24+5*2^e)/2^48*(y*exp (dv a)) ∧ (asif_exp_df_scaled a).2.toInt.natAbs ≤ 512 ∧
    Exp.Pair (asif_df_mul v (asif_exp_df_scaled a).1).hi (asif_df_mul v (asif_exp_df_scaled a).1).lo ∧
    1/2^20 ≤ dv (asif_df_mul v (asif_exp_df_scaled a).1) ∧ dv (asif_df_mul v (asif_exp_df_scaled a).1) ≤ 4 := by
  have core := exp_parts va rfl
  have t7 : (2:ℝ)^e ≤ 2^7 := pow_le_pow_right₀ (by norm_num) va.top
  have t0 : (1:ℝ) ≤ 2^e := one_le_pow₀ (by norm_num)
  generalize asif_exp_df_scaled a = r at *
  obtain ⟨w, k⟩ := r
  dsimp only at core ⊢
  obtain ⟨pw, k1, ew, g0, g1⟩ := core
  change |dv w - _| ≤ _ at ew
  have ow : Ok w := ok_norm pw
  obtain ⟨G, hG⟩ : ∃ G, G = exp (dv a)*(2:ℝ)^(-k.toInt) := ⟨_, rfl⟩
  have xG : exp (dv a) = G*2^k.toInt := by
    rw [hG, mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]
  rw [← hG] at ew g0 g1
  rw [xG]
  have K0 : (0:ℝ) < 2^k.toInt := by positivity
  generalize (2:ℝ)^e = t at *
  have ew' : |dv w - G| ≤ 1/2^20*G := ew.trans (small_rate (by norm_num at t7 ⊢; linarith) (by linarith))
  have wv := abs_le.mp ew'
  have vv := abs_le.mp (hv.trans (small_rate (η1.trans (by norm_num)) (le_trans (by norm_num) y0)))
  have G0 : 0 < G := by linarith
  have y00 : 0 < y := lt_of_lt_of_le (by norm_num) y0
  have v0 : 0 < dv v := by norm_num at *; linarith
  have w0 : 0 < dv w := by norm_num at *; linarith
  have pv := parts_of ov
  have pw' := parts_of ow
  rw [abs_of_pos v0] at pv
  rw [abs_of_pos w0] at pw'
  have hv1 : |real v.hi| ≤ (1+1/2^19)*y := by norm_num at *; linarith
  have hw1 : |real w.hi| ≤ (1+1/2^19)*G := by norm_num at *; linarith
  have hv2 : 1/2*y ≤ |real v.hi| := by
    have := ov.small
    have := abs_add_le (real v.hi) (real v.lo)
    change |dv v| ≤ _ at this
    rw [abs_of_pos v0] at this
    norm_num at *; linarith
  have hw2 : 1/2*G ≤ |real w.hi| := by
    have := ow.small
    have := abs_add_le (real w.hi) (real w.lo)
    change |dv w| ≤ _ at this
    rw [abs_of_pos w0] at this
    norm_num at *; linarith
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = y*G := ⟨_, rfl⟩
  have Z0 : 0 < Z := by rw [hZ]; positivity
  have Z1 : 98/100/2^10 ≤ Z := by
    rw [hZ]; calc (98:ℝ)/100/2^10 = 1/2^10*0.98 := by norm_num
      _ ≤ y*G := mul_le_mul y0 g0 (by norm_num) y00.le
  have Z2 : Z ≤ 398/100 := by
    rw [hZ]; calc y*G ≤ 197/100*2.02 := mul_le_mul y1 g1 G0.le (by norm_num)
      _ ≤ _ := by norm_num
  have P1 : |real v.hi| * |real w.hi| ≤ (1+1/2^17)*Z := by
    calc |real v.hi| * |real w.hi| ≤ ((1+1/2^19)*y)*((1+1/2^19)*G) := mul_le_mul hv1 hw1 (abs_nonneg _) (by positivity)
      _ = (1+1/2^19)^2*Z := by rw [hZ]; ring
      _ ≤ _ := by gcongr; norm_num
  have P2 : 1/4*Z ≤ |real v.hi| * |real w.hi| := by
    calc 1/4*Z = (1/2*y)*(1/2*G) := by rw [hZ]; ring
      _ ≤ _ := mul_le_mul hv2 hw2 (by positivity) (abs_nonneg _)
  have l1 : (1:ℝ)/2^60 ≤ |real v.hi| * |real w.hi| := by norm_num [-abs_mul] at *; linarith
  have l2 : |real v.hi| * |real w.hi| ≤ (2:ℝ)^60 := by norm_num [-abs_mul] at *; linarith
  obtain ⟨-, em⟩ := mul_fit (Ok.fit ov) (Ok.fit ow) l1 l2
  obtain ⟨z, pr⟩ := mul_pair (Ok.fit ov) (Ok.fit ow) l1 l2 (by
    rw [abs_mul]; have : 0 ≤ |real v.hi| * |real w.hi| := by positivity
    linarith)
  -- The errors.
  have a1 : |(dv v - y)*dv w| ≤ (η+1/100)/2^48*Z := by
    have : |dv w| ≤ (1+1/2^20)*G := by rw [abs_of_pos w0]; linarith
    calc |(dv v - y)*dv w| ≤ η/2^48*y*((1+1/2^20)*G) := mul_le_abs hv this
      _ = (η+η/2^20)/2^48*Z := by rw [hZ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num at η1 ⊢; linarith) (by positivity)) Z0.le
  have a2 : |y*(dv w - G)| ≤ (17+5*t)/2^48*Z := by
    calc |y*(dv w - G)| ≤ y*((17+5*t)/2^48*G) := by
          rw [abs_mul, abs_of_pos y00]; exact mul_le_mul_of_nonneg_left ew y00.le
      _ = _ := by rw [hZ]; ring
  have a3 : |dv (asif_df_mul v w) - dv v*dv w| ≤ 607/100/2^48*Z := by
    refine em.trans ?_
    calc (6+1/2^4)/2^48*(|real v.hi| * |real w.hi|) ≤ (6+1/2^4)/2^48*((1+1/2^17)*Z) := by gcongr
      _ = (6+1/2^4)/2^48*(1+1/2^17)*Z := by ring
      _ ≤ _ := by gcongr; norm_num
  have err : |dv (asif_df_mul v w) - Z| ≤ (η+24+5*t)/2^48*Z := by
    have s1 := abs_add_le ((dv v - y)*dv w) (y*(dv w - G))
    have s2 := abs_add_le (dv (asif_df_mul v w) - dv v*dv w) ((dv v - y)*dv w + y*(dv w - G))
    rw [show dv (asif_df_mul v w) - dv v*dv w + ((dv v - y)*dv w + y*(dv w - G)) = dv (asif_df_mul v w) - Z by
      rw [hZ]; ring] at s2
    have split1 : (17+5*t)/2^48*Z = 17/2^48*Z + 5/2^48*(t*Z) := by ring
    have split2 : (η+24+5*t)/2^48*Z = 1/2^48*(η*Z) + 24/2^48*Z + 5/2^48*(t*Z) := by ring
    have split3 : (η+1/100)/2^48*Z = 1/2^48*(η*Z) + 1/100/2^48*Z := by ring
    rw [split1] at a2
    rw [split3] at a1
    rw [split2]
    generalize t*Z = tZ at *
    generalize η*Z = ηZ at *
    clear em hv ew ew' xG hG vv
    norm_num [-abs_mul] at *; linarith
  have crude : |dv (asif_df_mul v w) - Z| ≤ 1/2^20*Z := err.trans (small_rate (by norm_num at t7 η1 ⊢; linarith) Z0.le)
  have cv := abs_le.mp crude
  have pair := pair_word pr (by norm_num at *; linarith)
  have big : 1/2^20 ≤ dv (asif_df_mul v w) := by norm_num at *; linarith
  have top : dv (asif_df_mul v w) ≤ 4 := by norm_num at *; linarith
  refine ⟨fun k l h => ?_, ?_, k1, pair, big, top⟩
  · exact scaled_nearest pair (le_trans (by norm_num) big) top l h
  · rw [← mul_assoc, ← hZ, ← sub_mul, abs_mul, abs_of_pos K0, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right err K0.le

/-- The square of a word is exact. -/
theorem square_valid {a : W} {e : ℕ} (fa : finite a) (a0 : 1/2^10 ≤ real a) (he : e ≤ 7) (h : real a^2 ≤ 2^e*(1-1/2^24)) :
    Exp.Valid ⟨fneg (asif_df_2prod a a).hi, fneg (asif_df_2prod a a).lo⟩ e ∧
      dv ⟨fneg (asif_df_2prod a a).hi, fneg (asif_df_2prod a a).lo⟩ = -real a^2 := by
  have t7 : (2:ℝ)^e ≤ 2^7 := pow_le_pow_right₀ (by norm_num) he
  have E0 : (0:ℝ) < 2^e := by positivity
  have a00 : 0 < real a := lt_of_lt_of_le (by positivity) a0
  obtain ⟨f2, -⟩ := mul_real fa fa (by
    rw [← pow_two, abs_of_nonneg (by positivity)]; norm_num at *; linarith)
  obtain ⟨o, ev⟩ := Asin.prod_ok fa fa f2 (le_trans (by norm_num) a0) (le_trans (by norm_num) a0)
  generalize asif_df_2prod a a = q at *
  have on := ok_neg o
  have os := o.small
  have sq : 0 < real a^2 := by positivity
  have d : dv q = real q.hi + real q.lo := rfl
  rw [← pow_two] at ev
  refine ⟨⟨on.hi, on.lo, ?_, he, ?_⟩, ?_⟩
  · have n (w : W) : |real w| = ((val w).natAbs : ℝ)/2^149 := by
      unfold real; rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), abs_int]
    have s := on.small
    dsimp only at s ⊢
    rw [n, n, mul_div_assoc', div_le_div_iff_of_pos_right (by positivity), one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at s
    rw [mul_comm]
    exact_mod_cast s
  · have n : |real (fneg q.hi)| = ((val (fneg q.hi)).natAbs : ℝ)/2^149 := by
      unfold real; rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^149), abs_int]
    have : |real q.hi| ≤ 2^e := by
      have := abs_le.mp os
      have h0 : 0 < real q.hi := by
        by_contra c
        have c := not_lt.mp c
        rw [abs_of_nonpos c] at this
        norm_num at *; linarith
      rw [abs_of_pos h0] at this ⊢
      have k : real q.hi*(1-1/2^24) ≤ 2^e*(1-1/2^24) := by norm_num at *; linarith
      exact le_of_mul_le_mul_right k (by norm_num)
    rw [real_neg, abs_neg] at n
    rw [n, div_le_iff₀ (by positivity), ← pow_add, add_comm] at this
    exact_mod_cast this
  · change real (fneg q.hi) + real (fneg q.lo) = _
    rw [real_neg, real_neg]; linarith

end

/-! ### Patches -/

section
open AsIf AsIf.Erf AsIf.Mills AsIf.MathCore AsIf.EFT.Lane Poly

variable {c : ℕ}

theorem antitone_tail (hc : 0 < c) : Antitone fun x => exp (-(c*x^2)/2)*mills c x := by
  have d (x : ℝ) : HasDerivAt (fun x => exp (-(c*x^2)/2)*mills c x) (-exp (-(c*x^2)/2)) x := by
    have h := hasDerivAt_tail hc 0 x
    have e (x : ℝ) : bell c 0 x = exp (-(c*x^2)/2) := by unfold bell; congr 1; push_cast; ring
    simp only [e] at h
    exact h
  exact antitone_of_deriv_nonpos (fun x => (d x).differentiableAt) fun x => by
    rw [(d x).deriv]; exact neg_nonpos.mpr (exp_pos _).le

/-- The polynomial of a patch. `q` is the constant factor. -/
theorem line_near (hc : c = 1 ∨ c = 2) {K i g m : ℕ} {q : ℝ} (hq : |q - K/2^98| ≤ 1/2^97) (q0 : 0 ≤ q) (q2 : q ≤ 2)
    (hi : i ≤ limOf c) (hg : 5 ≤ g) (m1 : i*2^(g-5) ≤ m+2^(g-5)) (m2 : m ≤ (i+1)*2^(g-5)) :
    |ev (tailLine c K i g) (((m:ℤ)-((i*2^(g-5) : ℕ) : ℤ) : ℤ) : ℝ)/2^(tailScale g) -
      2^(gaussAt c i).2*(q*(exp (-(c*((m:ℝ)/2^g)^2)/2)*mills c ((m:ℝ)/2^g)))| ≤ 1/2^77 := by
  have G : (0:ℝ) < 2^(g-5) := by positivity
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (((m:ℤ)-((i*2^(g-5) : ℕ) : ℤ) : ℤ) : ℝ)/2^(g-5) := ⟨_, rfl⟩
  have t1 : |t| ≤ 1 := by
    have m1 : (i:ℝ)*2^(g-5) ≤ m+2^(g-5) := by exact_mod_cast m1
    have m2 : (m:ℝ) ≤ (i+1)*2^(g-5) := by exact_mod_cast m2
    rw [ht, abs_le, le_div_iff₀ G, div_le_iff₀ G]; push_cast
    constructor <;> linarith
  have x : (i:ℝ)/32 + t/32 = (m:ℝ)/2^g := by
    rw [ht, show (2:ℝ)^g = 2^(g-5)*32 by rw [show (32:ℝ) = 2^5 by norm_num, ← pow_add]; congr 1; omega]
    push_cast; field_simp; ring
  obtain ⟨h, Y4⟩ := gauss_tail hc hi t1 (by rw [x]; positivity)
  rw [x] at h
  have len : (scaled ((K*(gaussAt c i).1 : ℕ) : ℤ) (tailPoly c i)).length ≤ 27+1 := by
    rw [scaled_length, tailPoly_length]
  have e : ev (tailLine c K i g) (((m:ℤ)-((i*2^(g-5) : ℕ) : ℤ) : ℤ) : ℝ)/2^(tailScale g) =
      K/2^98*(((gaussAt c i).1:ℝ)/2^110*(ev (tailPoly c i) t/2^110)) := by
    rw [tailLine, ev_line _ _ _ _ len, ev_scaled, ← ht, tailScale, mul_comm 27, pow_add]
    push_cast
    rw [show (2:ℝ)^318 = 2^98*2^110*2^110 by norm_num]; field_simp
  rw [e]
  have V0 : 0 ≤ exp (-(c*((m:ℝ)/2^g)^2)/2)*mills c ((m:ℝ)/2^g) := mul_nonneg (exp_pos _).le (mills_pos (by omega) _).le
  generalize exp (-(c*((m:ℝ)/2^g)^2)/2)*mills c ((m:ℝ)/2^g) = V at *
  generalize ((gaussAt c i).1:ℝ)/2^110*(ev (tailPoly c i) t/2^110) = Y at *
  generalize (2:ℝ)^(gaussAt c i).2 = B at *
  rw [show K/2^98*Y - B*(q*V) = -((q - K/2^98)*Y) + q*(Y - B*V) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  have a := mul_le_abs hq Y4
  have b := mul_le_abs (show |q| ≤ 2 by rw [abs_of_nonneg q0]; exact q2) h
  refine (add_le_add a b).trans ?_
  norm_num

/-- `piece_between` for both tests of a piece. -/
theorem fine_between {L : List ℤ} {U need : ℕ} {o E : ℤ} {u : Piece} (ok : u.Fine L U o E need) {f : ℕ → ℝ}
    {e1 e2 : ℝ} (near : ∀ m, u.band.lo ≤ m → m < u.band.lo+u.band.n → |ev L ((m:ℤ)-o : ℤ)/2^U - f m| ≤ e1)
    (room : e1 + e2 ≤ need/2^(60+u.g)) {m : ℕ} (lo : u.band.lo ≤ m) (hi : m < u.band.lo+u.band.n)
    (skip : m ∉ u.band.skip) (least : f u.band.lo ≤ f m ∨ f u.band.last ≤ f m)
    (most : f m ≤ f u.band.lo ∨ f m ≤ f u.band.last ∨ f m*2^u.j ≤ 2)
    {V : ℝ} (hV : |V - f m| ≤ e2) {y : BitVec 32} (N : Nearest (2^E*V) y) : Nearest (2^E*f m) y := by
  obtain ⟨h, j28, n0, big, small, a, b, eU, hU, clear⟩ := ok
  simp only [between, Bool.and_eq_true, decide_eq_true_eq] at a b
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  have far := fun z hz => clear lo hi skip (z := z) hz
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
theorem fine_nearest {L : List ℤ} {U need : ℕ} {o E : ℤ} {u : Piece} (ok : u.Fine L U o E need) {f : ℕ → ℝ}
    {e1 e2 : ℝ} (near : ∀ m, u.band.lo ≤ m → m < u.band.lo+u.band.n → |ev L ((m:ℤ)-o : ℤ)/2^U - f m| ≤ e1)
    (room : e1 + e2 ≤ need/2^(60+u.g)) {m : ℕ} (lo : u.band.lo ≤ m) (hi : m < u.band.lo+u.band.n)
    (skip : m ∉ u.band.skip) (mono : (f u.band.lo ≤ f m ∧ f m ≤ f u.band.last) ∨ (f u.band.last ≤ f m ∧ f m ≤ f u.band.lo))
    {V : ℝ} (hV : |V - f m| ≤ e2) {y : BitVec 32} (N : Nearest (2^E*V) y) : Nearest (2^E*f m) y :=
  fine_between ok near room lo hi skip (mono.imp And.left And.left)
    (by rcases mono with h | h; exacts [.inr (.inl h.2), .inl h.2]) hV N

/-- **A piece of a patch**: relative errors of `eps*2^-48`. -/
theorem rel_nearest {L : List ℤ} {g eps w0 : ℕ} (hw : 12+g ≤ w0) {o E : ℤ} {u : Piece} (ug : u.g = g) (g5 : 5 ≤ g) (g24 : g ≤ 24) (he : eps ≤ 2^20)
    (ok : u.Fine L w0 o E (needOf eps w0 g (eval L ((u.band.lo:ℤ)-o)))) {F : ℕ → ℝ}
    (near : ∀ k, u.band.lo ≤ k → k < u.band.lo+u.band.n → |ev L ((k:ℤ)-o : ℤ)/2^w0 - F k| ≤ 1/2^77)
    (anti : ∀ i j, u.band.lo ≤ i → i ≤ j → j < u.band.lo+u.band.n → F j ≤ F i) {m : ℕ} (lo : u.band.lo ≤ m)
    (hi : m < u.band.lo+u.band.n) (skip : m ∉ u.band.skip) (_ : 0 ≤ F m) {V : ℝ} (hV : |V - F m| ≤ eps/2^48*F m) {y : BitVec 32}
    (N : Nearest (2^E*V) y) : Nearest (2^E*F m) y := by
  have n0 := near u.band.lo le_rfl (by omega)
  have first := anti u.band.lo m le_rfl lo hi
  refine fine_nearest ok near ?_ lo hi skip (.inr ⟨anti m _ lo (by unfold Band.last; omega) (by unfold Band.last; omega), first⟩)
    (e2 := eps/2^48*F u.band.lo) (hV.trans (by gcongr)) N
  -- The room for the errors.
  rw [ev_int] at n0
  generalize eval L ((u.band.lo:ℤ)-o) = A at *
  generalize F u.band.lo = f at *
  have n0 := abs_le.mp n0
  have A1 : (A:ℝ) ≤ A.toNat := by exact_mod_cast Int.self_le_toNat A
  have U : (2:ℝ)^(w0) = 2^(w0-12-g)*2^(12+g) := by
    rw [← pow_add]; congr 1; omega
  have fl := Nat.lt_div_mul_add (a := eps*A.toNat) (b := 2^(w0-12-g)) (by positivity)
  have fl : (eps:ℝ)*A.toNat ≤ ((eps*A.toNat/2^(w0-12-g) : ℕ) : ℝ)*2^(w0-12-g) + 2^(w0-12-g) := by
    exact_mod_cast fl.le
  unfold needOf
  rw [ug]
  push_cast at fl ⊢
  generalize ((eps*A.toNat/2^(w0-12-g) : ℕ) : ℝ) = N0 at *
  have T : (0:ℝ) < 2^(w0-12-g) := by positivity
  have T2 : (0:ℝ) < 2^(12+g) := by positivity
  have e1 : (eps:ℝ)*(A/2^w0) ≤ (N0+1)/2^(12+g) := by
    rw [U, mul_div_assoc', div_le_div_iff₀ (by positivity) T2]
    have : (eps:ℝ)*A ≤ (N0+1)*2^(w0-12-g) := by
      have : (eps:ℝ)*A ≤ eps*A.toNat := by gcongr
      linarith
    calc (eps:ℝ)*A*2^(12+g) ≤ (N0+1)*2^(w0-12-g)*2^(12+g) := by gcongr
      _ = _ := by ring
  have e2 : (eps:ℝ)*f ≤ (N0+1)/2^(12+g) + 2^20/2^77 := by
    have : f ≤ A/2^w0 + 1/2^77 := by linarith [n0.1]
    calc (eps:ℝ)*f ≤ eps*(A/2^w0 + 1/2^77) := by gcongr
      _ = eps*(A/2^w0) + eps*(1/2^77) := by ring
      _ ≤ (N0+1)/2^(12+g) + 2^20*(1/2^77) := by gcongr; exact_mod_cast he
      _ = _ := by ring
  have s : (2:ℝ)^(60+g) = 2^48*2^(12+g) := by rw [← pow_add]; congr 1; omega
  have w : 1/2^77 + 2^20/2^77/2^48 ≤ (138:ℝ)/(2^48*2^(12+g)) := by
    rw [le_div_iff₀ (by positivity)]
    have : (2:ℝ)^(12+g) ≤ 2^36 := pow_le_pow_right₀ (by norm_num) (by omega)
    calc _ ≤ (1/2^77 + 2^20/2^77/2^48 : ℝ)*(2^48*2^36) := by gcongr
      _ ≤ _ := by norm_num
  rw [s]
  calc 1/2^77 + eps/2^48*f = 1/2^77 + eps*f/2^48 := by ring
    _ ≤ 1/2^77 + ((N0+1)/2^(12+g) + 2^20/2^77)/2^48 := by gcongr
    _ = (1/2^77 + 2^20/2^77/2^48) + (N0+1)/(2^48*2^(12+g)) := by field_simp; ring
    _ ≤ 138/(2^48*2^(12+g)) + (N0+1)/(2^48*2^(12+g)) := by gcongr
    _ ≤ _ := by rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- The tail of a patch, with the constant `q`. -/
noncomputable def tailAt (c : ℕ) (q x : ℝ) : ℝ := q*(exp (-(c*x^2)/2)*mills c x)

theorem tailAt_pos (hc : 0 < c) {q : ℝ} (q0 : 0 ≤ q) (x : ℝ) : 0 ≤ tailAt c q x :=
  mul_nonneg q0 (mul_nonneg (exp_pos _).le (mills_pos hc x).le)

/-- The exact value at a listed input. -/
theorem line_value (hc : c = 1 ∨ c = 2) {K i g m : ℕ} {q : ℝ} (hq : |q - K/2^98| ≤ 1/2^97) (q0 : 0 ≤ q) (q2 : q ≤ 2)
    (hi : i ≤ limOf c) (hg : 5 ≤ g) (m1 : i*2^(g-5) ≤ m+2^(g-5)) (m2 : m ≤ (i+1)*2^(g-5)) :
    |tailAt c q ((m:ℝ)/2^g) - (eval (tailLine c K i g) ((m:ℤ)-((i*2^(g-5) : ℕ) : ℤ)) : ℝ)/2^(tailScale g+(gaussAt c i).2)| ≤
      (((2^(tailScale g-77) : ℕ) : ℤ) : ℝ)/2^(tailScale g+(gaussAt c i).2) := by
  have h := line_near hc hq q0 q2 hi hg m1 m2
  rw [ev_int] at h
  change |_ - _*tailAt c q _| ≤ _ at h
  generalize (eval (tailLine c K i g) ((m:ℤ)-((i*2^(g-5) : ℕ) : ℤ)) : ℝ) = S at *
  have T : (2:ℝ)^(tailScale g) = 2^(tailScale g-77)*2^77 := by rw [← pow_add]; congr 1; unfold tailScale; omega
  have E : (0:ℝ) < 2^(gaussAt c i).2 := by positivity
  have U : (0:ℝ) < 2^(tailScale g) := by positivity
  rw [pow_add, abs_sub_comm, ← div_div, ← div_div,
    show S/2^(tailScale g)/2^(gaussAt c i).2 - tailAt c q ((m:ℝ)/2^g) =
      (S/2^(tailScale g) - 2^(gaussAt c i).2*tailAt c q ((m:ℝ)/2^g))/2^(gaussAt c i).2 by field_simp,
    abs_div, abs_of_pos E]
  refine div_le_div_of_nonneg_right (h.trans (le_of_eq ?_)) E.le
  rw [T]; push_cast; field_simp

theorem hard_nearest (hc : c = 1 ∨ c = 2) {K i g m : ℕ} {q : ℝ} {y : W} (h : hardAt c K i g m y = true)
    (hq : |q - K/2^98| ≤ 1/2^97) (q0 : 0 ≤ q) (q2 : q ≤ 2) (hi : i ≤ limOf c) (hg : 5 ≤ g) :
    Nearest (tailAt c q ((m:ℝ)/2^g)) y := by
  obtain ⟨m1, m2, h⟩ := hardAt_spec h
  exact inside_nearest h (line_value hc hq q0 q2 hi hg m1 m2)

/-- The value and its approximation are too small for the least subnormal number. -/
theorem gone_small (hc : c = 1 ∨ c = 2) {K eps i g m : ℕ} {q : ℝ} (h : goneAt c K eps i g m = true)
    (hq : |q - K/2^98| ≤ 1/2^97) (q0 : 0 ≤ q) (q2 : q ≤ 2) (hi : i ≤ limOf c) (hg : 5 ≤ g) :
    (1+eps/2^48)*tailAt c q ((m:ℝ)/2^g) < 1/2^150 := by
  obtain ⟨m1, m2, h⟩ := goneAt_spec h
  have v := (abs_le.mp (line_value hc hq q0 q2 hi hg m1 m2)).2
  generalize eval (tailLine c K i g) ((m:ℤ)-((i*2^(g-5) : ℕ) : ℤ)) = S at h v
  generalize tailScale g+(gaussAt c i).2 = T at h v
  generalize 2^(tailScale g-77) = R at h v
  have h : ((S:ℝ)+((R:ℤ):ℝ))*(2^48+eps)*2^150 < 2^T*2^48 := by rw [← pow_add]; exact_mod_cast h
  generalize ((R:ℤ):ℝ) = R at h v
  have P : (0:ℝ) < 2^T := by positivity
  have v : tailAt c q ((m:ℝ)/2^g) ≤ (S+R)/2^T := by rw [add_div]; linarith
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left v (by positivity)) ?_
  rw [show (1+(eps:ℝ)/2^48)*((S+R)/2^T) = (S+R)*(2^48+eps)/(2^T*2^48) by field_simp, div_lt_div_iff₀ (by positivity) (by positivity),
    one_mul]
  exact h

/-- **The inputs of a patch.** -/
theorem patch_nearest (hc : c = 1 ∨ c = 2) {K base g : ℕ} {q : ℝ} (hq : |q - K/2^98| ≤ 1/2^97) (q0 : 0 ≤ q) (q2 : q ≤ 2)
    (g5 : 5 ≤ g) (g24 : g ≤ 24) (hb : base ≤ 2^10) {tk : Test} (ts : tk.Sound) {p : Patch} (ok : p.clear tk c K base g = true) (i1 : p.i ≤ limOf c)
    {hard : List W} {code : W → (W → Bool) → Bool} (runs : p.runs c K g hard code = true) {m : ℕ} (m1 : p.first ≤ m)
    (m2 : m < p.last) (soft : wordOf g m ∉ hard) {y : W} (sound : ∀ k : W → Bool, code (wordOf g m) k = true → k y = true)
    {V : ℝ} (hV : |V - tailAt c q ((m:ℝ)/2^g)| ≤ ((base+5*2^p.e : ℕ) : ℝ)/2^48*tailAt c q ((m:ℝ)/2^g)) (N : Nearest V y) :
    Nearest (tailAt c q ((m:ℝ)/2^g)) y := by
  have c0 : 0 < c := by omega
  obtain ⟨e7, -, p1, p2, cover, ok⟩ := Patch.clear_spec ts ok
  obtain ⟨u, hu, ul, uh⟩ := chain_spec cover m1 m2
  obtain ⟨ug, ok⟩ := ok u hu
  obtain ⟨u1, u2⟩ := (chain_inner cover).2 u hu
  by_cases skip : m ∈ u.band.skip
  · exact inside_nearest (sound _ (Patch.runs_spec runs hu skip uh soft))
      (line_value hc hq q0 q2 i1 g5 (by omega) (by omega))
  have E : (0:ℝ) < 2^(gaussAt c p.i).2 := by positivity
  have back (v : ℝ) : (2:ℝ)^(-((gaussAt c p.i).2 : ℤ))*(2^(gaussAt c p.i).2*v) = v := by
    rw [zpow_neg, zpow_natCast]; field_simp
  rw [← back V] at N
  rw [← back (tailAt c q _)]
  have e10 : base+5*2^p.e ≤ 2^20 := by
    have : 2^p.e ≤ 2^7 := Nat.pow_le_pow_right (by decide) e7
    omega
  refine rel_nearest (by unfold tailScale; omega) ug g5 g24 e10 ok (F := fun k => 2^(gaussAt c p.i).2*tailAt c q ((k:ℝ)/2^g))
    (fun k k1 k2 => line_near hc hq q0 q2 i1 g5 (by omega) (by omega)) (fun i j _ ij _ => ?_) ul uh skip
    (mul_nonneg E.le (tailAt_pos c0 q0 _)) ?_ N
  · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (antitone_tail c0 ?_) q0) E.le
    have : (i:ℝ) ≤ j := by exact_mod_cast ij
    gcongr
  · rw [← mul_sub, abs_mul, abs_of_pos E]
    calc _ ≤ (2:ℝ)^(gaussAt c p.i).2*(((base+5*2^p.e : ℕ) : ℝ)/2^48*tailAt c q ((m:ℝ)/2^g)) := mul_le_mul_of_nonneg_left hV E.le
      _ = _ := by ring

theorem nearest_nil {w : ℝ} (hw : w < 1/2^150) : Nearest w 0#32 := by
  have c0 : cut 0 = 1/2^150 := by unfold cut; rw [show mid 0 = 1 by decide +kernel]; norm_num
  refine ⟨by decide, fun i hi => ?_⟩
  have m : (mid 0 : ℝ) ≤ mid i := by exact_mod_cast mid_mono (Nat.zero_le i)
  have : cut 0 ≤ cut i := by unfold cut; gcongr
  rw [c0] at this
  constructor
  · intro h; exact absurd h (Nat.not_lt_zero i)
  · rintro (h | h)
    · linarith
    · linarith [h.1]

/-- Values below the least midpoint round to zero. -/
theorem nearest_zero {v w : ℝ} {y : BitVec 32} (N : Nearest v y) (hv : v < 1/2^150) (hw : w < 1/2^150) : Nearest w y := by
  have c0 : cut 0 = 1/2^150 := by unfold cut; rw [show mid 0 = 1 by decide +kernel]; norm_num
  have mono (i : ℕ) : cut 0 ≤ cut i := by
    unfold cut
    have : mid 0 ≤ mid i := mid_mono (Nat.zero_le i)
    have : (mid 0 : ℝ) ≤ mid i := by exact_mod_cast this
    gcongr
  refine ⟨N.1, fun i hi => (N.2 i hi).trans ?_⟩
  have := mono i
  rw [c0] at this
  constructor <;> rintro (h | h)
  · linarith
  · linarith [h.1]
  · linarith
  · linarith [h.1]

end

end Erf
end AsIfReal

namespace AsIfReal.Erfcf
open AsIf AsIf.Erfc AsIf.Mills AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Poly Real Softsign AsIfReal.Erf
open AsIfReal.Erff (code_real wordOf_eq exact_near head_line seg_line seg_place sum_nearest segGap' seg_room)
open AsIf.Erf (Band Piece chain chain_spec odd ints headT segT horner segSum segNo row_eq exactI exactT inside headNeed
  wordOf reach pairErr wordErr head_reach seg_reach segErr segGap headGap head_ok seg_ok seg_length seg_spec kappa segScale
  segFirst)
open AsIf.Arc (lineFrom)
open AsIf.Sweep (forceNat_eq)

set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-! ### Signs -/

/-- `erfc (∓a) = 1 ± erf a`. -/
def sg (neg : Bool) : ℝ := cond neg 1 (-1)

theorem sg_one (neg : Bool) : |sg neg| = 1 := by cases neg <;> simp [sg]

theorem erfc_sign (neg : Bool) (a : ℝ) : erfc (cond neg (-a) a) = 1 + sg neg*erf a := by
  cases neg
  · simp only [sg, Bool.cond_false, erfc]; ring
  · simp only [sg, Bool.cond_true, erfc, erf_neg]; ring

theorem sg_abs (neg : Bool) (u v : ℝ) : |(1+sg neg*u) - (1+sg neg*v)| = |u - v| := by
  rw [show (1+sg neg*u) - (1+sg neg*v) = sg neg*(u-v) by ring, abs_mul, sg_one, one_mul]

theorem one_length (neg : Bool) {l : List ℤ} (h : l ≠ []) : (oneWith neg l).length = l.length := by
  cases l with
  | nil => exact absurd rfl h
  | cons b r => rw [oneWith, scaled, plus, plus, List.length_cons, scaled_length, List.length_cons]

theorem ev_one (neg : Bool) (l : List ℤ) (x : ℝ) : ev (oneWith neg l) x = 2^149 + sg neg*ev l x := by
  rw [oneWith, ev_plus, ev_scaled]
  have : ev [2^149] x = 2^149 := by simp only [ev]; push_cast; ring
  rw [this]
  cases neg <;> simp [sg]

theorem exactOk_nearest {neg : Bool} {g m : ℕ} {y : BitVec 32} (h : exactOk neg g m y = true) (le : m ≤ 2^(g+2)) :
    Nearest (1 + sg neg*erf ((m:ℝ)/2^g)) y := by
  simp only [exactOk, exactI, forceNat_eq, Arc.evalI_eq, forceInt_eq] at h
  refine inside_nearest h ?_
  have e := Erff.exact_near le
  generalize (m:ℤ)*eval (lineFrom (2*(g+2)) 89 AsIf.Erf.erfList) ((m*m : ℕ) : ℤ) = S at *
  have P : (0:ℝ) < 2^(exactT g) := by positivity
  have s : ((((2^(exactT g) : ℕ) : ℤ) + cond neg S (-S) : ℤ) : ℝ)/2^(exactT g) = 1 + sg neg*((S:ℝ)/2^(exactT g)) := by
    cases neg
    · simp only [sg, Bool.cond_false]; push_cast; field_simp
    · simp only [sg, Bool.cond_true]; push_cast; field_simp
  rw [s, sg_abs]
  exact e

/-- Two values of `erf`, for the places of the binades. -/
theorem erf_half : 52/100 ≤ erf (1/2) := by
  have e := (abs_le.mp (Erff.exact_near (g := 1) (m := 1) (by norm_num))).1
  have k : 52*((2^(exactT 1) : ℕ) : ℤ) + 100*((1*2^(exactT 1-1-96) : ℕ) : ℤ) ≤
      100*(((1 : ℕ) : ℤ)*eval (lineFrom (2*(1+2)) 89 AsIf.Erf.erfList) ((1*1 : ℕ) : ℤ)) := by decide +kernel
  have k := (Int.cast_le (R := ℝ)).mpr k
  generalize ((1 : ℕ) : ℤ)*eval (lineFrom (2*(1+2)) 89 AsIf.Erf.erfList) ((1*1 : ℕ) : ℤ) = S at *
  generalize ((1*2^(exactT 1-1-96) : ℕ) : ℤ) = R at *
  have P : (0:ℝ) < 2^(exactT 1) := by positivity
  push_cast at k e
  generalize (2:ℝ)^(exactT 1) = T at *
  rw [pow_one] at e
  have : 52/100 ≤ (S:ℝ)/T - R/T := by rw [← sub_div, le_div_iff₀ P]; linarith
  linarith

theorem erf_three : erf (3/2) ≤ 0.97 := by
  have e := (abs_le.mp (Erff.exact_near (g := 1) (m := 3) (by norm_num))).2
  have k : 100*(((3 : ℕ) : ℤ)*eval (lineFrom (2*(1+2)) 89 AsIf.Erf.erfList) ((3*3 : ℕ) : ℤ)) +
      100*((3*2^(exactT 1-1-96) : ℕ) : ℤ) ≤ 97*((2^(exactT 1) : ℕ) : ℤ) := by decide +kernel
  have k := (Int.cast_le (R := ℝ)).mpr k
  generalize ((3 : ℕ) : ℤ)*eval (lineFrom (2*(1+2)) 89 AsIf.Erf.erfList) ((3*3 : ℕ) : ℤ) = S at *
  generalize ((3*2^(exactT 1-1-96) : ℕ) : ℤ) = R at *
  have P : (0:ℝ) < 2^(exactT 1) := by positivity
  push_cast at k e
  generalize (2:ℝ)^(exactT 1) = T at *
  rw [pow_one] at e
  have : (S:ℝ)/T + R/T ≤ 0.97 := by rw [← add_div, div_le_iff₀ P]; linarith
  linarith

/-! ### Below 1/2 -/

/-- `Erff.head_sum` for a factor `x = ±a`. -/
theorem head_prod {a x : BitVec 32} (fa : finite a) (fx : finite x) (ax : |real x| = real a) (x0 : 1/2^26 ≤ real a)
    (x1 : real a ≤ 1/2*(1-1/2^24)) : Fit (125/100*real a) (headProd x a) ∧
      |dv (headProd x a) - real x*Erf.poly headT (real a^2)| ≤ real a*(29446/2^60) := by
  obtain ⟨X, hX⟩ : ∃ X, X = real a := ⟨_, rfl⟩
  rw [← hX] at x0 x1 ax ⊢
  have xp : 0 < X := lt_of_lt_of_le (by positivity) x0
  have sq : X*X ≤ (1/2*(1-1/2^24))^2 := by rw [← pow_two]; gcongr
  have sq0 : 0 ≤ X*X := by positivity
  obtain ⟨f1, f2, s, p1, p2⟩ := prod_real fa fa (by rw [← hX, abs_of_nonneg sq0]; linarith [show ((1:ℝ)/2*(1-1/2^24))^2 ≤ 2^99 by norm_num])
  rw [← hX, abs_of_nonneg sq0] at p1 p2
  rw [← hX] at s
  have q : Fit (1/4) (asif_df_2prod a a) := by
    have n := abs_near p1
    rw [abs_of_nonneg sq0] at n
    refine ⟨f1, f2, by norm_num at *; linarith, by norm_num at *; linarith⟩
  unfold headProd
  generalize asif_df_2prod a a = w at *
  have H := horner_near (f := fun p => asif_df_mul p w) (x := X^2) (Q := 1/4) (m := pairErr) (l := headT)
    (by rw [abs_of_nonneg (by positivity), pow_two]; push_cast; linarith [show ((1:ℝ)/2*(1-1/2^24))^2 ≤ 1/4*(1+1/2^20) by norm_num])
    (fun {r A} F l u => by
      push_cast at l u ⊢
      obtain ⟨G, e⟩ := mul_fit F q l u
      refine ⟨G, ?_⟩
      have A0 : 0 ≤ A := by linarith [show (0:ℝ) < 1/2^60 by positivity]
      have t := abs_add_le (dv (asif_df_mul r w) - dv r*dv w) (dv r*(dv w - X*X))
      rw [show dv (asif_df_mul r w) - dv r*dv w + dv r*(dv w - X*X) = dv (asif_df_mul r w) - dv r*X^2 by ring] at t
      have k := mul_le_abs F.size.1 s
      unfold pairErr
      push_cast
      norm_num [-abs_mul] at *; linarith) (by unfold headT; decide) head_reach.1
  obtain ⟨F, e⟩ := H
  obtain ⟨-, r1, r2, r3⟩ := head_reach
  have r1 : ((reach (1/4) pairErr headT).2.1 : ℝ) ≤ 123/100 := ((Rat.cast_le (K := ℝ)).mpr r1).trans_eq (by norm_num)
  have r2 : (1:ℝ) ≤ ((reach (1/4) pairErr headT).2.1 : ℝ) := by exact_mod_cast r2
  have r3 : ((reach (1/4) pairErr headT).2.2 : ℝ) ≤ 19291/2^60 := ((Rat.cast_le (K := ℝ)).mpr r3).trans_eq (by norm_num)
  generalize ((reach (1/4) pairErr headT).2.1 : ℝ) = A at *
  generalize ((reach (1/4) pairErr headT).2.2 : ℝ) = E at *
  generalize horner (fun p => asif_df_mul p w) headT = h at *
  generalize Erf.poly headT (X^2) = P at *
  have Ax : A*X ≤ 123/100*X := by gcongr
  have xA : X ≤ A*X := le_mul_of_one_le_left xp.le r2
  obtain ⟨G, g⟩ := mulf_fit (q := x) F fx ax.le
    (by linarith [show (1:ℝ)/2^60 ≤ 1/2^26 by norm_num]) (by linarith [show (123:ℝ)/100*1 ≤ 2^60 by norm_num])
  refine ⟨G.mono (by norm_num at *; linarith), ?_⟩
  have t := abs_add_le (dv (asif_df_mul_f h x) - dv h*real x) ((dv h - P)*real x)
  rw [show dv (asif_df_mul_f h x) - dv h*real x + (dv h - P)*real x = dv (asif_df_mul_f h x) - real x*P by ring] at t
  have k : |(dv h - P)*real x| ≤ 19291/2^60*X := by
    rw [abs_mul, ax]; exact mul_le_mul_of_nonneg_right (e.trans r3) xp.le
  norm_num [-abs_mul] at *; linarith

/-- The result is one rounding of `1 - p`. -/
theorem head_out {a x : BitVec 32} (F : Fit (125/100*real a) (headProd x a)) (x1 : real a ≤ 1/2) :
    Nearest (1 - dv (headProd x a)) (headOut x a) := by
  unfold headOut
  generalize headProd x a = p at *
  have big := F.big
  have small := F.small
  have hv := abs_le.mp big
  have lv := abs_le.mp small
  have r1 := real_one
  have n1 : real (fneg p.hi) = -real p.hi := real_neg _
  have n2 : real (fneg p.lo) = -real p.lo := real_neg _
  obtain ⟨os, es⟩ := two_real (a := 0x3f800000#32) (by unfold finite; decide +kernel) (finite_neg F.hi)
    (by change _ + |real (fneg p.hi)| ≤ _; rw [r1, n1, abs_one, abs_neg]; norm_num [-abs_nonneg] at *; linarith)
  change dv (asif_df_2sum 0x3f800000#32 (fneg p.hi)) = _ + real (fneg p.hi) at es
  rw [r1, n1] at es
  change Ok (asif_df_2sum 0x3f800000#32 (fneg p.hi)) at os
  generalize asif_df_2sum 0x3f800000#32 (fneg p.hi) = s at *
  have sp := parts_of os
  have sm := os.small
  have de : dv s = real s.hi + real s.lo := rfl
  have pos : 0 < dv s := by rw [es]; linarith [hv.2]
  rw [abs_of_pos pos] at sp
  have sl := abs_le.mp sp.2
  have h0 : 37/100 ≤ real s.hi := by norm_num at *; linarith
  have e : 1 - dv p = real s.hi + real s.lo + real (fneg p.lo) := by
    rw [n2]; unfold dv at es ⊢; linarith
  rw [e]
  refine rto_nearest os.hi os.lo (finite_neg F.lo) ?_ ?_ ?_
  · rw [n2, abs_neg]
    have : real s.hi ≤ |real s.hi| := le_abs_self _
    norm_num [-abs_nonneg] at *; linarith
  · rw [abs_of_pos (by linarith)]; norm_num at *; linarith
  · rw [← e]; unfold dv; norm_num at *; linarith

theorem head_line' (neg : Bool) (g m : ℕ) : ev (lineFrom g 21 (oneWith neg (odd (ints headT)))) (((m:ℤ)-0 : ℤ) : ℝ)/2^(149+21*g) =
    1 + sg neg*((m:ℝ)/2^g*Erf.poly headT (((m:ℝ)/2^g)^2)) := by
  rw [ev_line _ _ _ _ (by rw [one_length neg (by decide), odd_length, ints_length]; decide), ev_one, ev_odd, ev_ints, pow_add, mul_comm 21 g]
  push_cast
  rw [_root_.sub_zero]
  field_simp

theorem binades {b : ℕ} (h1 : 101 ≤ b) (h2 : b ≤ 125) : b ∈ [101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113,
    114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125] := by
  interval_cases b <;> decide

theorem head_nearest {neg : Bool} {g m : ℕ} {a x : BitVec 32} (g1 : 25 ≤ g) (g2 : g ≤ 49) (m1 : 2^23 ≤ m) (m2 : m < 2^24)
    (ea : a.toNat = (149-g)*2^23 + m) (ex : signed neg g m = x) (fx : finite x) (rx : real x = cond neg (-real a) (real a))
    (tab : x ∉ AsIf.Erfc.hardWords) : Nearest (1 + sg neg*erf (real a)) (headOut x a) := by
  obtain ⟨r, fa⟩ := code_real (by omega) (by omega) m1 m2 ea
  have mem := binades (b := 150-g) (by omega) (by omega)
  have C := head_clears neg _ mem
  have R := head_runs neg _ mem
  have m1R : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
  have m2R : (m:ℝ) ≤ 2^24-1 := by
    have : (m:ℝ) + 1 ≤ 2^24 := by exact_mod_cast m2
    linarith
  have x0 : 1/2^26 ≤ real a := by
    rw [r]
    calc (1:ℝ)/2^26 ≤ (2:ℝ)^23/2^49 := by norm_num
      _ ≤ (m:ℝ)/2^g := by gcongr; norm_num
  have x1 : real a ≤ 1/2*(1-1/2^24) := by
    rw [r]
    calc (m:ℝ)/2^g ≤ (2^24-1)/2^25 := by gcongr; norm_num
      _ = _ := by norm_num
  have x2 : real a ≤ 1/2 := x1.trans (by norm_num)
  have xp : 0 < real a := lt_of_lt_of_le (by positivity) x0
  have ax : |real x| = real a := by rw [rx]; cases neg <;> simp [abs_of_pos xp]
  have sx : real x = -(sg neg*real a) := by rw [rx]; cases neg <;> simp [sg]
  obtain ⟨F, near⟩ := head_prod fa fx ax x0 x1
  have N := head_out F x2
  unfold HeadClear at C
  rw [show 150-(150-g) = g by omega] at C
  obtain ⟨cover, C⟩ := C
  obtain ⟨u, hu, ul, uh⟩ := chain_spec cover m1 m2
  obtain ⟨ug, top, ok⟩ := C u hu
  by_cases skip : m ∈ u.band.skip
  · unfold headRuns at R
    have p := List.all_eq_true.mp (List.all_eq_true.mp R u hu) m skip
    rw [show 150-(150-g) = g by omega, forceWord_eq, forceWord_eq, wordOf_eq ea, ex, headF_eq,
      show Nat.ble (u.band.lo+u.band.n) m = false by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega,
      Bool.false_or, Bool.or_eq_true, List.contains_iff_mem] at p
    rw [r]
    exact exactOk_nearest (p.resolve_left tab) (le_trans m2.le (Nat.pow_le_pow_right (by decide) (by omega)))
  -- The sweep.
  have P : (0:ℝ) < 2^g := by positivity
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ((u.band.lo+u.band.n : ℕ) : ℝ)/2^g := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  have at' (k : ℕ) (k1 : k < u.band.lo+u.band.n) :
      |ev (lineFrom g 21 (oneWith neg (odd (ints headT)))) (((k:ℤ)-0 : ℤ) : ℝ)/2^(149+21*g) - (1 + sg neg*erf ((k:ℝ)/2^g))| ≤
        B*(1189/2^60) := by
    rw [head_line', sg_abs, hB]
    have k3 : (k:ℝ) ≤ 2^24 := by exact_mod_cast (by omega : k ≤ 2^24)
    have k4 : (k:ℝ) ≤ ((u.band.lo+u.band.n : ℕ) : ℝ) := by exact_mod_cast k1.le
    have h := head_near head_ok (x := (k:ℝ)/2^g) (by positivity) (by
      calc (k:ℝ)/2^g ≤ 2^24/2^25 := by gcongr; norm_num
        _ = _ := by norm_num)
    refine h.trans (mul_le_mul (by gcongr) ?_ (by positivity) (by positivity))
    unfold headGap; norm_num
  have mle : (m:ℝ) ≤ ((u.band.lo+u.band.n : ℕ) : ℝ) := by exact_mod_cast uh.le
  have rB : real a ≤ B := by rw [r, hB]; gcongr
  have hn := at' m uh
  rw [head_line', sg_abs, ← r] at hn
  have hV : |1 - dv (headProd x a) - (1 + sg neg*erf ((m:ℝ)/2^g))| ≤ B*(30635/2^60) := by
    rw [← r]
    have t := abs_add_le (-(dv (headProd x a) - real x*Erf.poly headT (real a^2)))
      (sg neg*(real a*Erf.poly headT (real a^2) - erf (real a)))
    rw [show -(dv (headProd x a) - real x*Erf.poly headT (real a^2)) + sg neg*(real a*Erf.poly headT (real a^2) - erf (real a)) =
      1 - dv (headProd x a) - (1 + sg neg*erf (real a)) by rw [sx]; ring, abs_neg, abs_mul, sg_one, one_mul] at t
    have k : real a*(29446/2^60) ≤ B*(29446/2^60) := by gcongr
    have s : B*(30635/2^60) = B*(29446/2^60) + B*(1189/2^60) := by ring
    linarith
  have need : ((headNeed*(u.band.lo+u.band.n) : ℕ) : ℝ)/2^(60+u.g) = B*(1189/2^60) + B*(30635/2^60) + B*(1/2^60) := by
    rw [ug, pow_add, hB]; unfold headNeed; push_cast; field_simp; ring
  have mono {i j : ℕ} (h : i ≤ j) : erf ((i:ℝ)/2^g) ≤ erf ((j:ℝ)/2^g) := by
    apply erf_strictMono.monotone
    have : (i:ℝ) ≤ j := by exact_mod_cast h
    gcongr
  have m3 := mono ul
  have m4 := mono (i := m) (j := u.band.last) (by unfold Band.last; omega)
  rw [r]
  have N : Nearest ((2:ℝ)^(0:ℤ)*(1 - dv (headProd x a))) (headOut x a) := by simpa using N
  suffices h : Nearest ((2:ℝ)^(0:ℤ)*(1 + sg neg*erf ((m:ℝ)/2^g))) (headOut x a) by simpa using h
  refine fine_nearest ok (f := fun k => 1 + sg neg*erf ((k:ℝ)/2^g)) (e1 := B*(1189/2^60)) (e2 := B*(30635/2^60))
    (fun k _ k2 => at' k k2) (by rw [need]; have : 0 ≤ B*(1/2^60) := by positivity
                                 linarith) ul uh skip ?_ hV N
  cases neg
  · right; simp only [sg, Bool.cond_false]; constructor <;> linarith
  · left; simp only [sg, Bool.cond_true]; constructor <;> linarith

/-! ### The segments -/

theorem seg_line' (neg : Bool) {s g m : ℕ} (hs : s ≤ 6) (g2 : 2 ≤ g) :
    ev (lineFrom g 11 (oneWith neg (ints (segT s)))) (((m:ℤ)-(((2*s+3 : ℕ) : ℤ)*2^(g-2)) : ℤ) : ℝ)/2^(149+11*g) =
      1 + sg neg*Erf.poly (segT s) ((m:ℝ)/2^g - (2*s+3)/4) := by
  have ne : ints (segT s) ≠ [] := by
    intro z; have := congrArg List.length z; rw [ints_length, seg_length s hs] at this; simp at this
  rw [ev_line _ _ _ _ (by rw [one_length neg ne, ints_length, seg_length s hs]), ev_one, ev_ints, pow_add, mul_comm 11 g]
  have e : (((m:ℤ)-(((2*s+3 : ℕ) : ℤ)*2^(g-2)) : ℤ) : ℝ)/2^g = (m:ℝ)/2^g - (2*s+3)/4 := by
    rw [show (2:ℝ)^g = 2^(g-2)*4 by rw [show (4:ℝ) = 2^2 by norm_num, ← pow_add]; congr 1; omega]
    push_cast; field_simp
  rw [e]
  field_simp

/-- The sum of a segment is a normalized pair. -/
theorem seg_pair {a : BitVec 32} {s : ℕ} (hs : s ≤ 6) (fa : finite a) (lo : ((s:ℤ)+1)*2^148 ≤ val a)
    (hi : val a < ((s:ℤ)+2)*2^148) (low : 1/2^8 ≤ |Erf.poly (segT s) (real a - (2*s+3)/4)|) :
    ∃ z, Alg.Pair z (segSum (segNo a) a) := by
  obtain ⟨n, fu, vu⟩ := seg_spec hs fa lo hi
  rw [n]
  unfold segSum
  rw [row_eq hs]
  generalize fsub a (at1 ASIF_ERF_SEG_M (BitVec.ofNat 32 s)) = u at *
  have ru : real u = real a - (2*s+3)/4 := by
    unfold real; rw [vu]; push_cast; rw [show (2:ℝ)^149 = 2^147*4 by norm_num]; field_simp; ring
  have small : |real u| ≤ 1/4 := by
    have b : |val u| ≤ 2^147 := by rw [abs_le]; constructor <;> omega
    have b : |(val u : ℝ)| ≤ 2^147 := by exact_mod_cast b
    unfold real
    rw [abs_div, abs_of_pos (show (0:ℝ) < 2^149 by positivity), div_le_iff₀ (by positivity)]
    refine b.trans (le_of_eq (by norm_num))
  rw [← ru] at low
  obtain ⟨r1, r2⟩ := seg_reach s hs
  have r3 := seg_big s hs
  have r2 : ((reach (1/4) wordErr (segT s)).2.2 : ℝ) ≤ 1/2^10 := by
    have w := (seg_room s hs).2.2
    have a : ((segErr.getD s 0 : ℕ) : ℝ) ≤ 2^20 := by exact_mod_cast (by omega : segErr.getD s 0 ≤ 2^20)
    have r2 : ((reach (1/4) wordErr (segT s)).2.2 : ℝ) ≤ (segErr.getD s 0 : ℕ)/2^60 :=
      ((Rat.cast_le (K := ℝ)).mpr r2).trans_eq (by norm_num)
    refine r2.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_right a (by positivity)).trans (by norm_num)
  have r3 : ((reach (1/4) wordErr (segT s)).2.1 : ℝ) ≤ 2 := by exact_mod_cast r3
  have split : ∃ c d l, segT s = c::d::l := by interval_cases s <;> exact ⟨_, _, _, rfl⟩
  obtain ⟨c, d, l, e⟩ := split
  rw [e] at r1 r2 r3 low ⊢
  exact horner_norm (f := fun p => asif_df_mul_f p u) (x := real u) (Q := 1/4) (m := wordErr) (by push_cast; linarith)
    (fun {r A} F l u' => by
      push_cast at l u' ⊢
      have := mulf_fit F fu small l u'
      unfold wordErr; push_cast; exact this) (by unfold wordErr; norm_num) r1 r3 r2 low

/-- The last addition of a segment, in units of `2^-60`. -/
def lastErr (neg : Bool) : ℕ := cond neg 12300 6100

/-- `1 ± p` for a pair `p` between 1/2 and 1. -/
theorem seg_last {neg : Bool} {P : DF} (o : Ok P) (p0 : 1/2 ≤ dv P) (p1 : dv P ≤ cond neg 1.001 0.98) :
    Ok (cond neg (asif_df_add_f P 0x3f800000#32) (asif_df_add_f (DF.mk (fneg P.hi) (fneg P.lo)) 0x3f800000#32)) ∧
      |dv (cond neg (asif_df_add_f P 0x3f800000#32) (asif_df_add_f (DF.mk (fneg P.hi) (fneg P.lo)) 0x3f800000#32)) -
        (1 + sg neg*dv P)| ≤ (lastErr neg : ℕ)/2^60 := by
  have pp := parts_of o
  have sm := o.small
  have d : dv P = real P.hi + real P.lo := rfl
  rw [abs_of_pos (by linarith : 0 < dv P)] at pp
  have pl := abs_le.mp pp.2
  have r1 := real_one
  have f1 : finite 0x3f800000#32 := by unfold finite; decide +kernel
  cases neg
  · simp only [Bool.cond_false] at p1 ⊢
    have on := ok_neg o
    have h0 : 0 < real P.hi := by norm_num at *; linarith
    have h1 : real P.hi ≤ 0.981 := by norm_num at *; linarith
    rw [abs_of_pos h0] at sm
    have n1 : real (fneg P.hi) = -real P.hi := real_neg _
    have n2 : real (fneg P.lo) = -real P.lo := real_neg _
    have H : 0 < -real P.hi + 1 := by linarith
    obtain ⟨ok, t, -, -, t3, e⟩ := addf_real (r := DF.mk (fneg P.hi) (fneg P.lo)) (q := 0x3f800000#32) on.hi on.lo
      (by dsimp only; rw [n1, n2, abs_neg, abs_neg, abs_of_pos h0]; norm_num [-abs_nonneg] at *; linarith) f1
      (by dsimp only; rw [n1, r1, abs_neg, abs_of_pos h0, abs_one]; norm_num at *; linarith)
      (by dsimp only; rw [n1, r1, abs_neg, abs_of_pos h0, abs_of_pos H]; norm_num at *; linarith)
    refine ⟨ok, ?_⟩
    dsimp only at t3 e
    rw [n1, r1, abs_of_pos H] at t3
    have ne : dv (DF.mk (fneg P.hi) (fneg P.lo)) = -dv P := by
      change real (fneg _) + real (fneg _) = _; rw [n1, n2, d]; ring
    rw [n2, abs_neg, ne, r1] at e
    rw [show 1 + sg false*dv P = -dv P + 1 by simp only [sg, Bool.cond_false]; ring]
    refine e.trans ?_
    unfold lastErr
    simp only [Bool.cond_false]
    push_cast
    norm_num [-abs_nonneg] at *; linarith
  · simp only [Bool.cond_true] at p1 ⊢
    have h0 : 0 < real P.hi := by norm_num at *; linarith
    have h1 : real P.hi ≤ 1.002 := by norm_num at *; linarith
    rw [abs_of_pos h0] at sm
    have H : 0 < real P.hi + 1 := by linarith
    obtain ⟨ok, t, -, -, t3, e⟩ := addf_real (r := P) (q := 0x3f800000#32) o.hi o.lo
      (by rw [abs_of_pos h0]; norm_num [-abs_nonneg] at *; linarith) f1
      (by rw [r1, abs_of_pos h0, abs_one]; norm_num at *; linarith)
      (by rw [r1, abs_of_pos h0, abs_of_pos H]; norm_num at *; linarith)
    refine ⟨ok, ?_⟩
    rw [r1, abs_of_pos H] at t3
    rw [r1] at e
    rw [show 1 + sg true*dv P = dv P + 1 by simp only [sg, Bool.cond_true]; ring]
    refine e.trans ?_
    unfold lastErr
    simp only [Bool.cond_true]
    push_cast
    norm_num [-abs_nonneg] at *; linarith

/-- The room of the sweeps of the segments. -/
theorem seg_room' : ∀ neg : Bool, ∀ s ≤ 6, (neg = true ∨ s ≤ 1) →
    2*segGap'.getD s 0 + segErr.getD s 0 + lastErr neg ≤ (segNeed neg).getD s 0 := by decide +kernel

theorem seg_places : ∀ s ≤ 6, 22 ≤ segScale s ∧ segScale s ≤ 24 ∧ 2^23 ≤ segFirst s ∧ segEnd s ≤ 2^24 ∧
    segFirst s = (s+1)*2^(segScale s-1) := by decide +kernel

theorem seg_nearest {neg : Bool} {a x : BitVec 32} {s m : ℕ} (hs : s ≤ 6) (hn : neg = true ∨ s ≤ 1) (lo : segFirst s ≤ m)
    (hi : m < segEnd s) (ea : a.toNat = (149-segScale s)*2^23 + m) (ex : signed neg (segScale s) m = x) (tab : x ∉ AsIf.Erfc.hardWords) :
    Nearest (1 + sg neg*erf (real a)) (fadd (segPair neg a).hi (segPair neg a).lo) := by
  obtain ⟨g1, g2, m1, m2, first⟩ := seg_places s hs
  have C := seg_clears neg s hs hn
  have R := seg_runs neg s hs hn
  obtain ⟨w1, -, w3⟩ := seg_room s hs
  have w2 := seg_room' neg s hs hn
  have fit := seg_ok s hs
  have len := seg_length s hs
  unfold SegClear at C
  obtain ⟨cover, C⟩ := C
  unfold segRuns at R
  unfold segEnd at m2 hi cover C
  rw [first] at m1 cover lo C
  generalize segScale s = g at *
  obtain ⟨r, fa⟩ := code_real (a := a) (m := m) (by omega) (by omega) (by omega) (by omega) ea
  obtain ⟨u, hu, ul, uh⟩ := chain_spec cover lo hi
  obtain ⟨ug, inn1, inn2, ok⟩ := C u hu
  have P : (0:ℝ) < 2^g := by positivity
  have low1 : 1 ≤ g := le_trans (by decide) g1
  have up1 : g ≤ 149 := le_trans g2 (by decide)
  have two := Erff.pow_half low1
  have place (k : ℕ) (k1 : (s+1)*2^(g-1) ≤ k) (k2 : k ≤ (s+2)*2^(g-1)) :
      ((s:ℝ)+1)/2 ≤ (k:ℝ)/2^g ∧ (k:ℝ)/2^g ≤ ((s:ℝ)+2)/2 := by
    have k1 : ((s:ℝ)+1)*2^(g-1) ≤ k := by exact_mod_cast k1
    have k2 : (k:ℝ) ≤ ((s:ℝ)+2)*2^(g-1) := by exact_mod_cast k2
    rw [two, div_le_div_iff₀ (by norm_num) (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
    constructor <;> linarith
  have v : val a = m*2^(149-g) := by
    have q : (val a : ℝ) = m*2^(149-g) := by
      have : real a*2^149 = val a := by unfold real; field_simp
      rw [← this, r, Erff.pow_split up1]
      field_simp
    exact_mod_cast q
  have v1 : ((s:ℤ)+1)*2^148 ≤ val a := by
    rw [v]
    have := Int.mul_le_mul_of_nonneg_right (show (((s+1)*2^(g-1) : ℕ) : ℤ) ≤ m by exact_mod_cast lo)
      (show (0:ℤ) ≤ 2^(149-g) by positivity)
    refine le_trans (le_of_eq ?_) this
    push_cast
    rw [mul_assoc, Erff.pow_part low1 up1]; norm_num
  have v2 : val a < ((s:ℤ)+2)*2^148 := by
    rw [v]
    have := Int.mul_lt_mul_of_pos_right (show (m:ℤ) < (((s+2)*2^(g-1) : ℕ) : ℤ) by exact_mod_cast hi)
      (show (0:ℤ) < 2^(149-g) by positivity)
    refine lt_of_lt_of_le this (le_of_eq ?_)
    push_cast
    rw [mul_assoc, Erff.pow_part low1 up1]; norm_num
  by_cases skip : m ∈ u.band.skip
  · have p := List.all_eq_true.mp (List.all_eq_true.mp R u hu) m skip
    rw [forceWord_eq, forceWord_eq, wordOf_eq ea, ex, segF_eq hs (seg_spec hs fa v1 v2).1,
      show Nat.ble (u.band.lo+u.band.n) m = false by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega,
      Bool.false_or, Bool.or_eq_true, List.contains_iff_mem] at p
    rw [r]
    exact exactOk_nearest (p.resolve_left tab) (le_trans (show m ≤ 2^24 by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
  -- The sweep.
  obtain ⟨-, -, sum⟩ := Erff.seg_sum hs fa v1 v2
  have w1 : ((segGap.getD s 0 : ℕ) : ℝ) + 2^36 ≤ (segGap'.getD s 0 : ℕ)*2^68 := by exact_mod_cast w1
  have at' (k : ℕ) (k1 : u.band.lo ≤ k) (k2 : k < u.band.lo+u.band.n) :
      |ev (lineFrom g 11 (oneWith neg (ints (segT s)))) (((k:ℤ)-(((2*s+3 : ℕ) : ℤ)*2^(g-2)) : ℤ) : ℝ)/2^(149+11*g) -
        (1 + sg neg*erf ((k:ℝ)/2^g))| ≤ (segGap'.getD s 0 : ℕ)/2^60 := by
    obtain ⟨p1, p2⟩ := place k (by omega) (by omega)
    rw [seg_line' neg hs (by omega), sg_abs]
    have h := seg_near fit hs len (u := (k:ℝ)/2^g - (2*s+3)/4) (by rw [abs_le]; constructor <;> linarith)
    rw [show ((2*s+3)/4 + ((k:ℝ)/2^g - (2*s+3)/4) : ℝ) = (k:ℝ)/2^g by ring] at h
    refine h.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (((segGap.getD s 0 : ℕ) : ℝ) + 2^36)*2^60 ≤ ((segGap'.getD s 0 : ℕ)*2^68)*2^60 := by gcongr
      _ = _ := by ring
  have here := at' m ul uh
  rw [seg_line' neg hs (by omega), sg_abs, ← r] at here
  have w3 : ((segGap'.getD s 0 : ℕ) + (segErr.getD s 0 : ℕ) : ℝ) ≤ 2^20 := by exact_mod_cast w3
  have G0 : (0:ℝ) ≤ (segGap'.getD s 0 : ℕ) := Nat.cast_nonneg _
  have E0 : (0:ℝ) ≤ (segErr.getD s 0 : ℕ) := Nat.cast_nonneg _
  -- The size of the error function.
  have low : 52/100 ≤ erf (real a) := by
    have h := erf_half
    have x1 : 1/2 ≤ real a := by
      have := (place m lo (by omega)).1
      have : (0:ℝ) ≤ s := Nat.cast_nonneg s
      rw [r]; linarith
    exact h.trans (erf_strictMono.monotone x1)
  have high : erf (real a) ≤ cond neg 1 0.97 := by
    rcases hn with rfl | hn
    · exact (erf_lt_one _).le
    · cases neg
      · refine le_trans (erf_strictMono.monotone (?_ : _ ≤ (3/2:ℝ))) erf_three
        have := (place m lo (by omega)).2
        have : (s:ℝ) ≤ 1 := by exact_mod_cast hn
        rw [r]; linarith
      · exact (erf_lt_one _).le
  have k1 : ((segGap'.getD s 0 : ℕ) : ℝ)/2^60 ≤ 2^20/2^60 := by gcongr; linarith
  have k2 : ((segErr.getD s 0 : ℕ) : ℝ)/2^60 ≤ 2^20/2^60 := by gcongr; linarith
  have h' := abs_le.mp here
  have s' := abs_le.mp sum
  obtain ⟨z, pz⟩ := seg_pair hs fa v1 v2 (by
    refine le_trans ?_ (le_abs_self _); norm_num at *; linarith)
  have oS := (ok_of_pair pz).1
  obtain ⟨oV, eV⟩ := seg_last (neg := neg) oS (by norm_num at *; linarith) (by cases neg <;> norm_num at * <;> linarith)
  change Ok (segPair neg a) at oV
  change |dv (segPair neg a) - _| ≤ _ at eV
  have hV : |dv (segPair neg a) - (1 + sg neg*erf ((m:ℝ)/2^g))| ≤
      ((segGap'.getD s 0 : ℕ) + (segErr.getD s 0 : ℕ) + (lastErr neg : ℕ) : ℝ)/2^60 := by
    rw [← r, add_div, add_div]
    have t1 := abs_add_le (dv (segSum (segNo a) a) - Erf.poly (segT s) (real a - (2*s+3)/4))
      (Erf.poly (segT s) (real a - (2*s+3)/4) - erf (real a))
    rw [show dv (segSum (segNo a) a) - Erf.poly (segT s) (real a - (2*s+3)/4) +
      (Erf.poly (segT s) (real a - (2*s+3)/4) - erf (real a)) = dv (segSum (segNo a) a) - erf (real a) by ring] at t1
    have t2 := abs_add_le (dv (segPair neg a) - (1 + sg neg*dv (segSum (segNo a) a)))
      ((1 + sg neg*dv (segSum (segNo a) a)) - (1 + sg neg*erf (real a)))
    rw [sg_abs, show dv (segPair neg a) - (1 + sg neg*dv (segSum (segNo a) a)) +
      ((1 + sg neg*dv (segSum (segNo a) a)) - (1 + sg neg*erf (real a))) = dv (segPair neg a) - (1 + sg neg*erf (real a)) by ring] at t2
    linarith
  have mono {i j : ℕ} (h : i ≤ j) : erf ((i:ℝ)/2^g) ≤ erf ((j:ℝ)/2^g) := by
    apply erf_strictMono.monotone
    have : (i:ℝ) ≤ j := by exact_mod_cast h
    gcongr
  have L0 : ((lastErr neg : ℕ) : ℝ) ≤ 2^20 := by cases neg <;> norm_num [lastErr]
  have posV : 0 < dv (segPair neg a) := by
    have k3 : ((segGap'.getD s 0 : ℕ) + (segErr.getD s 0 : ℕ) + (lastErr neg : ℕ) : ℝ)/2^60 ≤ 2^21/2^60 := by gcongr; linarith
    have := (abs_le.mp hV).1
    rw [← r] at this
    cases neg
    · simp only [sg, Bool.cond_false] at *; norm_num at *; linarith
    · simp only [sg, Bool.cond_true] at *; norm_num at *; linarith
  have N := sum_nearest oV.hi oV.lo posV
  have m3 := mono ul
  have m4 := mono (i := m) (j := u.band.last) (by unfold Band.last; omega)
  rw [r]
  have w2 : (2*(segGap'.getD s 0 : ℕ) + (segErr.getD s 0 : ℕ) + (lastErr neg : ℕ) : ℝ) ≤ ((segNeed neg).getD s 0 : ℕ) := by
    exact_mod_cast w2
  have N : Nearest ((2:ℝ)^(0:ℤ)*dv (segPair neg a)) (fadd (segPair neg a).hi (segPair neg a).lo) := by simpa using N
  suffices h : Nearest ((2:ℝ)^(0:ℤ)*(1 + sg neg*erf ((m:ℝ)/2^g))) (fadd (segPair neg a).hi (segPair neg a).lo) by simpa using h
  refine fine_nearest ok (f := fun k => 1 + sg neg*erf ((k:ℝ)/2^g)) (e1 := (segGap'.getD s 0 : ℕ)/2^60)
    (e2 := ((segGap'.getD s 0 : ℕ) + (segErr.getD s 0 : ℕ) + (lastErr neg : ℕ) : ℝ)/2^60) at' ?_ ul uh skip ?_ hV N
  · rw [ug, ← add_div, pow_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_mul_right _ _ P.ne']
    gcongr
    linarith
  · cases neg
    · right; simp only [sg, Bool.cond_false]; constructor <;> linarith
    · left; simp only [sg, Bool.cond_true]; constructor <;> linarith

/-! ### The tail -/

theorem factor_two : 2/√π ≤ 2 := by have := factor_le; linarith

theorem tail_eq (x : ℝ) : tailAt 2 (2/√π) x = erfc x := by
  rw [erfc_mills, tailAt]; norm_num

/-- The unrounded result of the tail. -/
theorem tail_core {a : BitVec 32} {g m e : ℕ} (g1 : 20 ≤ g) (g2 : g ≤ 23) (m1 : 2^23 ≤ m) (m2 : m < 2^24)
    (ea : a.toNat = (149-g)*2^23 + m) (x0 : 3/2 ≤ real a) (x1 : real a < 83/8) (e7 : e ≤ 7) (size : (m+1)^2 ≤ 2^(e+2*g)) :
    ∃ V, Nearest V (tailOut a) ∧ |V - erfc (real a)| ≤ ((tailBase+5*2^e : ℕ) : ℝ)/2^48*erfc (real a) := by
  obtain ⟨r, fa⟩ := code_real (by omega) (by omega) m1 m2 ea
  have xp : 0 < real a := by linarith
  -- The argument of the exponential.
  have sq : real a^2 ≤ 2^e*(1-1/2^24) := by
    have k : m^2*2^24 ≤ (m+1)^2*(2^24-1) := by
      have : m*m ≤ 2^24*m := Nat.mul_le_mul_right m m2.le
      ring_nf at this ⊢; omega
    have k : m^2*2^24 ≤ 2^(e+2*g)*(2^24-1) := k.trans (Nat.mul_le_mul_right _ size)
    have k : (m:ℝ)^2*2^24 ≤ 2^e*(2^g)^2*(2^24-1) := by
      have : ((m^2*2^24 : ℕ) : ℝ) ≤ ((2^(e+2*g)*(2^24-1) : ℕ) : ℝ) := by exact_mod_cast k
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by norm_num)] at this
      push_cast at this
      rw [pow_add, mul_comm 2 g, pow_mul] at this
      norm_num at this ⊢; linarith
    rw [r, div_pow, div_le_iff₀ (by positivity)]
    norm_num at *; linarith
  have va : Exp.Valid (minusSq a) e := (square_valid fa (le_trans (by norm_num) x0) e7 sq).1
  have ve : dv (minusSq a) = -real a^2 := (square_valid fa (le_trans (by norm_num) x0) e7 sq).2
  -- The quotient.
  have r2 : real 0x40000000#32 = 2 := by unfold real; rw [show val 0x40000000#32 = 2^150 by decide +kernel]; norm_num
  obtain ⟨os, es⟩ := two_real fa (b := 0x40000000#32) (by unfold finite; decide +kernel) (by
    rw [r2, abs_of_pos xp]; norm_num at *; linarith)
  obtain ⟨hp, hv⟩ := tail_horner (u := tailArg a) os x0 x1 (by
    rw [es, r2, _root_.sub_self, abs_zero]; positivity) rfl
  have z0 : real 0x00000000#32 = 0 := by unfold real; rw [show val 0x00000000#32 = 0 by decide +kernel]; norm_num
  have od : Ok (DF.mk a 0x00000000#32) := ⟨fa, by show finite 0x00000000#32; unfold finite; decide +kernel, by
    dsimp only; rw [z0, abs_zero]; positivity⟩
  obtain ⟨ov, v⟩ := tail_value hp hv od (by change real a + real 0x00000000#32 = real a; rw [z0, add_zero]) x0 x1
  have y1 := erfcx_le (x := real a) (by linarith)
  have y0 : 1/2^10 ≤ erfcx (real a) := by
    have := ratio_low x0
    by_contra c
    have c := not_le.mp c
    have : real a*erfcx (real a) ≤ 83/8*(1/2^10) := mul_le_mul x1.le c.le (erfcx_pos _).le (by norm_num)
    norm_num at *; linarith
  obtain ⟨n, near, k1, -⟩ := tail_product (η := 53/2) va ov (v.trans (le_of_eq (by ring))) (by norm_num) (by norm_num) y0 (y1.trans (by norm_num))
  refine ⟨_, n _ (by omega) (by omega), ?_⟩
  rw [ve, mul_comm (erfcx _), ← erfc_eq_erfcx] at near
  refine near.trans (mul_le_mul_of_nonneg_right ?_ (erfc_nonneg _))
  unfold tailBase; push_cast; gcongr; norm_num

/-- The scales, the points of the table and the range of the tail. -/
theorem tail_place {g m : ℕ} (g1 : 20 ≤ g) (g2 : g ≤ 23) (m1 : tailFirst g ≤ m) (m2 : m < 2^24)
    (top : g = 20 → m < 10616832) : 2^23 ≤ m ∧ 3/2 ≤ (m:ℝ)/2^g ∧ (m:ℝ)/2^g < 83/8 := by
  have hm : (m:ℝ) < 2^24 := by exact_mod_cast m2
  interval_cases g
  · have m1 : 2^23 ≤ m := m1
    have h : (m:ℝ) < 10616832 := by exact_mod_cast top rfl
    have h1 : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
    exact ⟨m1, by rw [le_div_iff₀ (by positivity)]; linarith, by rw [div_lt_iff₀ (by positivity)]; linarith⟩
  · have m1 : 2^23 ≤ m := m1
    have h1 : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
    exact ⟨m1, by rw [le_div_iff₀ (by positivity)]; linarith, by rw [div_lt_iff₀ (by positivity)]; linarith⟩
  · have m1 : 2^23 ≤ m := m1
    have h1 : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
    exact ⟨m1, by rw [le_div_iff₀ (by positivity)]; linarith, by rw [div_lt_iff₀ (by positivity)]; linarith⟩
  · have m1 : 3*2^22 ≤ m := m1
    have h1 : (3:ℝ)*2^22 ≤ m := by exact_mod_cast m1
    exact ⟨by omega, by rw [le_div_iff₀ (by positivity)]; linarith, by rw [div_lt_iff₀ (by positivity)]; linarith⟩

theorem tail_nearest {a : BitVec 32} {g m : ℕ} (g1 : 20 ≤ g) (g2 : g ≤ 23) (m1 : tailFirst g ≤ m) (m2 : m < tailLast g)
    (ea : a.toNat = (149-g)*2^23 + m) (tab : a ∉ AsIf.Erfc.hardWords) : Nearest (erfc (real a)) (tailOut a) := by
  have last : tailLast g ≤ 2^24 ∧ (g = 20 → tailLast g < 10616832) := by interval_cases g <;> decide
  obtain ⟨m0, x0, x1⟩ := tail_place g1 g2 m1 (by omega) (by omega)
  obtain ⟨r, fa⟩ := code_real (by omega) (by omega) m0 (by omega) ea
  obtain ⟨cover, groups⟩ := tail_cover g (by interval_cases g <;> decide)
  obtain ⟨p, hp, p1, p2⟩ := covers_spec cover m1 m2
  obtain ⟨k, hk, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨sk, kn⟩ := groups k hk
  obtain ⟨tk, ts, C⟩ := tailClear_spec (tail_clears k kn) hp
  have R := List.all_eq_true.mp (tail_runs k kn) p hp
  rw [sk] at C R
  obtain ⟨e7, size, i1, i2, -⟩ := Patch.clear_spec ts C
  have size : (m+1)^2 ≤ 2^(p.e+2*g) := by
    have a : (m+1)^2 ≤ p.last^2 := Nat.pow_le_pow_left p2 2
    rw [show p.e+1+2*g = (p.e+2*g)+1 by omega, Nat.pow_succ 2 (p.e+2*g)] at size
    omega
  obtain ⟨V, N, hV⟩ := tail_core g1 g2 m0 (by omega) ea (by rw [r]; exact x0) (by rw [r]; exact x1) e7 size
  rw [r] at hV ⊢
  rw [← tail_eq] at hV ⊢
  have i3 : p.i ≤ limOf 2 := by
    rw [show limOf 2 = 332 from rfl]
    clear size C R cover
    interval_cases g
    · have t : m < 10616832 := lt_of_lt_of_le m2 (last.2 rfl).le
      norm_num at i1 i2 m0; omega
    · norm_num at i1 i2 m0; omega
    · norm_num at i1 i2 m0; omega
    · norm_num at i1 i2 m0; omega
  exact patch_nearest (.inr rfl) kappa_near factor_pos.le factor_two (by omega) (by omega) (by unfold tailBase; norm_num) ts C
    i3 R p1 p2 (by rw [wordOf_eq ea]; exact tab) (fun k h => by rw [wordOf_eq ea] at h; exact tailF_sound h) hV N

/-- From `goneFrom` on the value is below the least midpoint. -/
theorem gone_value {x : ℝ} (h : (goneFrom : ℝ)/2^20 ≤ x) : (1+1000/2^48)*erfc x < 1/2^150 := by
  have g := gone_small (c := 2) (.inr rfl) gone_ok kappa_near factor_pos.le factor_two (by decide) (by decide)
  rw [tail_eq] at g
  have m : erfc x ≤ erfc ((goneFrom : ℝ)/2^20) := by
    unfold erfc; linarith [erf_strictMono.monotone h]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left m (by positivity)) ?_
  exact_mod_cast g

theorem gone_nearest {a : BitVec 32} {m : ℕ} (m1 : goneFrom ≤ m) (m2 : m < 10616832)
    (ea : a.toNat = (149-20)*2^23 + m) : Nearest (erfc (real a)) (tailOut a) := by
  have m0 : 2^23 ≤ m := by unfold goneFrom at m1; omega
  obtain ⟨-, x0, x1⟩ := tail_place (g := 20) le_rfl (by omega) (m := m) m0 (by omega) (fun _ => m2)
  obtain ⟨r, fa⟩ := code_real (by omega) (by omega) m0 (by omega) ea
  obtain ⟨V, N, hV⟩ := tail_core (e := 7) le_rfl (by omega) m0 (by omega) ea (by rw [r]; exact x0) (by rw [r]; exact x1) le_rfl
    ((Nat.pow_le_pow_left (show m+1 ≤ 10616832 by omega) 2).trans (by decide +kernel))
  have g := gone_value (x := real a) (by rw [r]; gcongr)
  have pos := erfc_pos (real a)
  have hV := (abs_le.mp hV).2
  refine Erf.nearest_zero N ?_ ?_
  · unfold tailBase at hV; norm_num at *; linarith
  · norm_num at *; linarith

/-! ### Constant results -/

theorem word_cuts : cut ((0x3f800000#32 : BitVec 32).toNat - 1) = 1 - 1/2^25 ∧ cut (0x3f800000#32 : BitVec 32).toNat = 1 + 1/2^24 ∧
    cut ((0x40000000#32 : BitVec 32).toNat - 1) = 2 - 1/2^24 ∧ 2 < cut (0x40000000#32 : BitVec 32).toNat := by
  unfold cut
  rw [show mid ((0x3f800000#32 : BitVec 32).toNat - 1) = (2^25-1)*2^125 by decide +kernel,
    show mid (0x3f800000#32 : BitVec 32).toNat = (2^24+1)*2^126 by decide +kernel,
    show mid ((0x40000000#32 : BitVec 32).toNat - 1) = (2^25-1)*2^126 by decide +kernel,
    show mid (0x40000000#32 : BitVec 32).toNat = (2^24+1)*2^127 by decide +kernel]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

theorem one_nearest {x : ℝ} (h : |x| < 1/2^26) : Nearest (erfc x) 0x3f800000#32 := by
  have b : |erf x| < 1/2^25 := by
    have e : |erf x| = erf |x| := by
      rcases le_total 0 x with c | c
      · rw [abs_of_nonneg c, abs_of_nonneg (erf_zero ▸ erf_strictMono.monotone c)]
      · rw [abs_of_nonpos c, erf_neg, abs_of_nonpos (erf_zero ▸ erf_strictMono.monotone c)]
    rw [e]
    have a0 := abs_nonneg x
    have l := (abs_le.mp (erf_linear a0)).2
    have k := factor_le
    have k0 := factor_ge
    have cube : |x|^3/3 ≤ |x| * (1/100) := by
      have : |x|^2 ≤ 1/100 := by
        calc |x|^2 ≤ (1/2^26)^2 := by gcongr
          _ ≤ _ := by norm_num
      nlinarith
    have m1 : 2/√π*(|x|^3/3) ≤ 1.15*(|x| * (1/100)) := mul_le_mul k cube (by positivity) (by norm_num)
    have m2 : 2/√π*|x| ≤ 1.15*|x| := mul_le_mul_of_nonneg_right k a0
    norm_num [-abs_nonneg] at *; linarith
  obtain ⟨c1, c2, -, -⟩ := word_cuts
  obtain ⟨b1, b2⟩ := abs_lt.mp b
  unfold erfc
  refine nearest_of_cuts (by decide) (by decide) ?_ ?_
  · rw [c1]; linarith
  · rw [c2]; norm_num at b1 ⊢; linarith

/-- One of the values from which the limits are reached. -/
theorem erfc_small {x : ℝ} (h : 97/25 ≤ x) : erfc x < 1/2^24 := by
  have m : erfc x ≤ erfc (97/25) := by unfold erfc; linarith [erf_strictMono.monotone h]
  refine lt_of_le_of_lt m ?_
  rw [erfc_eq_erfcx]
  have s : (1.7:ℝ) ≤ √π := le_sqrt_of_sq_le (by norm_num; linarith [pi_gt_three])
  have i : erfcx (97/25) ≤ 1/6.59 :=
    (erfcx_le_inv (by norm_num)).trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have e : exp (-(97/25:ℝ)^2) ≤ 1/2900000 := by
    rw [exp_neg, one_div]
    refine inv_anti₀ (by positivity) ?_
    have k := pow_le_pow_left₀ (by norm_num) (show (2.7:ℝ) ≤ exp 1 by linarith [exp_one_gt_d9]) 15
    rw [← exp_natCast_mul] at k
    refine le_trans (le_trans (by norm_num) k) (exp_le_exp.mpr (by norm_num))
  calc exp (-(97/25:ℝ)^2)*erfcx (97/25) ≤ 1/2900000*(1/6.59) := mul_le_mul e i (erfcx_pos _).le (by positivity)
    _ < _ := by norm_num

theorem two_nearest {x : ℝ} (h : 4 ≤ x) : Nearest (erfc (-x)) 0x40000000#32 := by
  obtain ⟨-, -, c1, c2⟩ := word_cuts
  have small := erfc_small (x := x) (by linarith)
  have p := erfc_pos x
  rw [erfc_neg]
  refine nearest_of_cuts (by decide) (by decide) ?_ ?_
  · rw [c1]; linarith
  · linarith

/-! ### The assembly -/

theorem hard_nearest' {l : List (BitVec 32)} (hl : l ∈ ASIF_HARD_ERFC) : Nearest (erfc (real (at1 l 0#32))) (at1 l 1#32) := by
  have ok := hard_ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := ok
  have tailW {g i m : ℕ} {a y : BitVec 32} (h : hardAt 2 kappa i g m y = true) (i1 : i ≤ limOf 2)
      (g1 : 20 ≤ g) (g2 : g ≤ 23) (m1 : 2^23 ≤ m) (m2 : m < 2^24) (ea : a.toNat = (149-g)*2^23 + m) : Nearest (erfc (real a)) y := by
    have n := hard_nearest (.inr rfl) h kappa_near factor_pos.le factor_two i1 (by omega)
    rwa [tail_eq, ← (code_real (a := a) (by omega) (by omega) m1 m2 ea).1] at n
  have posW {g m : ℕ} {a y : BitVec 32} (h : exactOk false g m y = true) (le : m ≤ 2^(g+2)) (g1 : 20 ≤ g) (g2 : g ≤ 49)
      (m1 : 2^23 ≤ m) (m2 : m < 2^24) (ea : a.toNat = (149-g)*2^23 + m) : Nearest (erfc (real a)) y := by
    have n := exactOk_nearest h le
    rwa [← erfc_sign, Bool.cond_false, ← (code_real (a := a) (by omega) (by omega) m1 m2 ea).1] at n
  have table : ASIF_HARD_ERFC.map (fun l => (at1 l 0#32, at1 l 1#32)) = [(0x3fac815a#32, 0x3d681349#32), (0x3faf0760#32, 0x3d59a537#32),
      (0x3fdf148b#32, 0x3c60a9c3#32), (0x40991821#32, 0x2d691bc0#32), (0x410ca417#32, 0x05bc9701#32),
      (0xb76c9f62#32, 0x3f800085#32)] := by decide +kernel
  have mem := List.mem_map_of_mem (f := fun l => (at1 l 0#32, at1 l 1#32)) hl
  rw [table] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
  · exact posW h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact posW h2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact posW h3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact tailW h4 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · exact tailW h5 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  · have n := exactOk_nearest h6 (by norm_num)
    have e : real 0xb76c9f62#32 = -(((0xec9f62 : ℕ) : ℝ)/2^40) := by
      unfold real; rw [show val 0xb76c9f62#32 = -(0xec9f62*2^109) by decide +kernel]
      push_cast; rw [show (2:ℝ)^149 = 2^40*2^109 by norm_num]; field_simp; norm_num
    rw [e]
    rwa [← erfc_sign, Bool.cond_true] at n

theorem main_nearest {x : BitVec 32} (lo : 0x32800000 ≤ x.toNat % 2^31) (neg : 2^31 ≤ x.toNat → x.toNat % 2^31 < 0x40800000)
    (pos : x.toNat < 2^31 → x.toNat < 0x41220000) (tab : x ∉ AsIf.Erfc.hardWords) : Nearest (erfc (real x)) (main x) := by
  have ma := AsIf.Atan.mag_toNat x
  have sr : real x = cond (decide (2^31 ≤ x.toNat)) (-real (AsIf.Atan.mag x)) (real (AsIf.Atan.mag x)) := by
    have : real x = if AsIf.Sincos.neg? x then -real (AsIf.Atan.mag x) else real (AsIf.Atan.mag x) := AsIfReal.real_sign x
    rw [this, show AsIf.Sincos.neg? x = decide (2^31 ≤ x.toNat) from rfl]
    cases decide (2^31 ≤ x.toNat) <;> rfl
  have fx : finite x := by
    unfold finite; rw [F_sign, F_inf]
    by_cases c : 2^31 ≤ x.toNat
    · have := neg c; omega
    · have := pos (by omega); omega
  have code (g m : ℕ) (e : (AsIf.Atan.mag x).toNat = (149-g)*2^23 + m) : signed (decide (2^31 ≤ x.toNat)) g m = x := by
    apply BitVec.eq_of_toNat_eq
    unfold signed
    have := x.isLt
    rw [BitVec.toNat_ofNat, ← e, ma]
    by_cases c : 2^31 ≤ x.toNat
    · rw [decide_eq_true c, Bool.cond_true]; omega
    · rw [decide_eq_false c, Bool.cond_false]; omega
  unfold main
  have sn : (AsIf.Atan.sign x != 0#32) = decide (2^31 ≤ x.toNat) := sign_ne x
  rw [sn]
  have top : (AsIf.Atan.mag x).toNat < 0x41220000 := by
    rw [ma]
    by_cases c : 2^31 ≤ x.toNat
    · have := neg c; omega
    · have := pos (by omega); omega
  have n4 : decide (2^31 ≤ x.toNat) = true → (AsIf.Atan.mag x).toNat < 0x40800000 := fun h => by
    rw [ma]; exact neg (of_decide_eq_true h)
  have p0 : decide (2^31 ≤ x.toNat) = false → AsIf.Atan.mag x = x := fun h => by
    apply BitVec.eq_of_toNat_eq; rw [ma]; have := of_decide_eq_false h; omega
  rw [← ma] at lo
  rw [sr, erfc_sign]
  generalize decide (2^31 ≤ x.toNat) = s at *
  generalize AsIf.Atan.mag x = a at *
  rcases Nat.lt_or_ge a.toNat 0x3f000000 with c | c
  · rw [AsIf.Atan.ult_t (by change a.toNat < 0x3f000000; exact c), cond_t]
    exact head_nearest (g := 150 - a.toNat/2^23) (m := 2^23 + a.toNat%2^23) (by omega) (by omega) (by omega) (by omega) (by omega)
      (code _ _ (by omega)) fx sr tab
  rw [AsIf.Atan.ult_f (by change 0x3f000000 ≤ a.toNat; exact c), cond_f]
  by_cases d : s = true ∨ a.toNat < 0x3fc00000
  · have b : (s || BitVec.ult a 0x3fc00000#32) = true := by
      rcases d with d | d
      · rw [d, Bool.true_or]
      · rw [AsIf.Atan.ult_t (by change a.toNat < 0x3fc00000; exact d), Bool.or_true]
    rw [b, cond_t]
    have four : a.toNat < 0x40800000 := by
      rcases d with d | d
      · exact n4 d
      · omega
    have w (i m : ℕ) (h : i ≤ 6 ∧ (s = true ∨ i ≤ 1) ∧ segFirst i ≤ m ∧ m < segEnd i ∧ a.toNat = (149-segScale i)*2^23 + m) :
        Nearest (1 + sg s*erf (real a)) (fadd (segPair s a).hi (segPair s a).lo) :=
      seg_nearest h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 (code _ _ h.2.2.2.2) tab
    have e0 : segFirst 0 = 2^23 ∧ segEnd 0 = 2^24 ∧ segScale 0 = 24 := by decide
    have e1 : segFirst 1 = 2^23 ∧ segEnd 1 = 3*2^22 ∧ segScale 1 = 23 := by decide
    have e2 : segFirst 2 = 3*2^22 ∧ segEnd 2 = 2^24 ∧ segScale 2 = 23 := by decide
    have e3 : segFirst 3 = 2^23 ∧ segEnd 3 = 5*2^21 ∧ segScale 3 = 22 := by decide
    have e4 : segFirst 4 = 5*2^21 ∧ segEnd 4 = 6*2^21 ∧ segScale 4 = 22 := by decide
    have e5 : segFirst 5 = 6*2^21 ∧ segEnd 5 = 7*2^21 ∧ segScale 5 = 22 := by decide
    have e6 : segFirst 6 = 7*2^21 ∧ segEnd 6 = 2^24 ∧ segScale 6 = 22 := by decide
    have big (h : 0x3fc00000 ≤ a.toNat) : s = true := d.resolve_right (by omega)
    rcases (show a.toNat < 0x3f800000 ∨ (0x3f800000 ≤ a.toNat ∧ a.toNat < 0x3fc00000) ∨
        (0x3fc00000 ≤ a.toNat ∧ a.toNat < 0x40000000) ∨ (0x40000000 ≤ a.toNat ∧ a.toNat < 0x40200000) ∨
        (0x40200000 ≤ a.toNat ∧ a.toNat < 0x40400000) ∨ (0x40400000 ≤ a.toNat ∧ a.toNat < 0x40600000) ∨
        0x40600000 ≤ a.toNat by omega) with h | h | h | h | h | h | h
    · exact w 0 (a.toNat - 125*2^23) ⟨by omega, .inr (by omega), by omega, by omega, by omega⟩
    · exact w 1 (a.toNat - 126*2^23) ⟨by omega, .inr (by omega), by omega, by omega, by omega⟩
    · exact w 2 (a.toNat - 126*2^23) ⟨by omega, .inl (big (by omega)), by omega, by omega, by omega⟩
    · exact w 3 (a.toNat - 127*2^23) ⟨by omega, .inl (big (by omega)), by omega, by omega, by omega⟩
    · exact w 4 (a.toNat - 127*2^23) ⟨by omega, .inl (big (by omega)), by omega, by omega, by omega⟩
    · exact w 5 (a.toNat - 127*2^23) ⟨by omega, .inl (big (by omega)), by omega, by omega, by omega⟩
    · exact w 6 (a.toNat - 127*2^23) ⟨by omega, .inl (big (by omega)), by omega, by omega, by omega⟩
  · have d := not_or.mp d
    have s0 : s = false := Bool.eq_false_iff.mpr d.1
    have ax := p0 s0
    rw [s0, AsIf.Atan.ult_f (by change 0x3fc00000 ≤ a.toNat; omega), Bool.or_false, cond_f, ← erfc_sign, Bool.cond_false]
    rw [← ax] at tab
    have gf : goneFrom < 10616832 := by decide
    rcases (show a.toNat < 0x40000000 ∨ (0x40000000 ≤ a.toNat ∧ a.toNat < 0x40800000) ∨
        (0x40800000 ≤ a.toNat ∧ a.toNat < 0x41000000) ∨ 0x41000000 ≤ a.toNat by omega) with h | h | h | h
    · exact tail_nearest (g := 23) (m := a.toNat - 126*2^23) (by omega) (by omega) (by change 3*2^22 ≤ _; omega)
        (by change _ < 2^24; omega) (by omega) tab
    · exact tail_nearest (g := 22) (m := a.toNat - 127*2^23) (by omega) (by omega) (by change 2^23 ≤ _; omega)
        (by change _ < 2^24; omega) (by omega) tab
    · exact tail_nearest (g := 21) (m := a.toNat - 128*2^23) (by omega) (by omega) (by change 2^23 ≤ _; omega)
        (by change _ < 2^24; omega) (by omega) tab
    · rcases Nat.lt_or_ge (a.toNat - 129*2^23) goneFrom with t | t
      · exact tail_nearest (g := 20) (m := a.toNat - 129*2^23) (by omega) (by omega) (by change 2^23 ≤ _; omega) t (by omega) tab
      · exact gone_nearest (m := a.toNat - 129*2^23) t (by omega) (by omega)

end AsIfReal.Erfcf

namespace AsIfReal
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real
set_option maxRecDepth 10000

/-- **Every finite input.** -/
theorem erfcf_correct {x : BitVec 32} (fx : finite x) : Nearest (erfc (real x)) (as_if_erfcf_cr x) := by
  have f : x.toNat % 2^31 < 0x7f800000 := by
    have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  have m := AsIf.Atan.mag_toNat x
  have sg : real x = if AsIf.Sincos.neg? x then -real (AsIf.Atan.mag x) else real (AsIf.Atan.mag x) := AsIfReal.real_sign x
  have rm := Atan.real_of_code (a := AsIf.Atan.mag x) (by omega)
  have order {b : BitVec 32} (hb : b.toNat < 2^31) (h : b.toNat ≤ (AsIf.Atan.mag x).toNat) : real b ≤ real (AsIf.Atan.mag x) := by
    rw [rm, Atan.real_of_code hb]
    have : value F.n b.toNat ≤ value F.n (AsIf.Atan.mag x).toNat := value_le.mpr h
    have : (value F.n b.toNat : ℝ) ≤ value F.n (AsIf.Atan.mag x).toNat := by exact_mod_cast this
    gcongr
  rcases Nat.lt_or_ge (x.toNat % 2^31) 0x32800000 with a | a
  · rw [AsIf.Erfc.eq_one a]
    refine Erfcf.one_nearest ?_
    have b : real (AsIf.Atan.mag x) < 1/2^26 := by
      have r : real 0x32800000#32 = 1/2^26 := by unfold real; rw [show val 0x32800000#32 = 2^123 by decide +kernel]; norm_num
      rw [← r, rm, Atan.real_of_code (by decide)]
      have : value F.n (AsIf.Atan.mag x).toNat < value F.n (0x32800000#32 : BitVec 32).toNat :=
        Nat.lt_of_not_le fun c => by have := value_le.mp c; change 0x32800000 ≤ _ at this; omega
      have : (value F.n (AsIf.Atan.mag x).toNat : ℝ) < value F.n (0x32800000#32 : BitVec 32).toNat := by exact_mod_cast this
      gcongr
    have b0 : 0 ≤ real (AsIf.Atan.mag x) := by rw [rm]; positivity
    rw [sg]; split
    · rw [abs_neg, abs_of_nonneg b0]; exact b
    · rw [abs_of_nonneg b0]; exact b
  by_cases s : 2^31 ≤ x.toNat
  · rw [show AsIf.Sincos.neg? x = true from decide_eq_true s, ite_eq_left rfl] at sg
    rcases Nat.lt_or_ge (x.toNat % 2^31) 0x40800000 with c | c
    · rcases AsIf.Erfc.eq_main a (fun _ => c) (fun h => by omega) with ⟨l, hl, e, r⟩ | ⟨n, r⟩
      · rw [r, e]; exact Erfcf.hard_nearest' hl
      · rw [r]; exact Erfcf.main_nearest a (fun _ => c) (fun h => by omega) n
    · rw [AsIf.Erfc.eq_two s c f.le, sg]
      refine Erfcf.two_nearest ?_
      have r : real 0x40800000#32 = 4 := by unfold real; rw [show val 0x40800000#32 = 2^151 by decide +kernel]; norm_num
      rw [← r]; exact order (by decide) (by rw [m]; exact c)
  · rcases Nat.lt_or_ge x.toNat 0x41220000 with c | c
    · rcases AsIf.Erfc.eq_main a (fun h => by omega) (fun _ => c) with ⟨l, hl, e, r⟩ | ⟨n, r⟩
      · rw [r, e]; exact Erfcf.hard_nearest' hl
      · rw [r]; exact Erfcf.main_nearest a (fun h => by omega) (fun _ => c) n
    · rw [AsIf.Erfc.eq_gone (by omega) c (by omega)]
      refine Erf.nearest_nil ?_
      have r : real 0x41220000#32 = 10.125 := by unfold real; rw [show val 0x41220000#32 = 81*2^146 by decide +kernel]; norm_num
      have le : 10.125 ≤ real x := by
        rw [sg, show AsIf.Sincos.neg? x = false from decide_eq_false s, ← r]
        exact order (by decide) (by rw [m]; change 0x41220000 ≤ _; omega)
      have g := Erfcf.gone_value (x := real x) (by unfold AsIf.Erfc.goneFrom; norm_num at *; linarith)
      have p := Erf.erfc_pos (real x)
      norm_num at *; linarith

/-- The infinities give the limits 0 and 2. -/
theorem erfcf_infinity : as_if_erfcf_cr 0x7f800000#32 = 0#32 ∧ as_if_erfcf_cr 0xff800000#32 = 0x40000000#32 :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- A NaN gives the default NaN. -/
theorem erfcf_nan {x : BitVec 32} (h : 0x7f800000 < x.toNat % 2^31) : as_if_erfcf_cr x = 0x7fc00000#32 := by
  rw [AsIf.Erfc.eq_nan h]
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  change EFT.Lane.add x x = _
  unfold EFT.Lane.add
  rw [nan]
  rfl

/-- **The remaining inputs.** Both zeros give 1, and the infinities give 0 and 2. A NaN gives the default NaN. -/
theorem erfcf_special : as_if_erfcf_cr 0x00000000#32 = 0x3f800000#32 ∧ as_if_erfcf_cr 0x80000000#32 = 0x3f800000#32 ∧
    as_if_erfcf_cr 0x7f800000#32 = 0#32 ∧ as_if_erfcf_cr 0xff800000#32 = 0x40000000#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → as_if_erfcf_cr x = 0x7fc00000#32 :=
  ⟨by decide +kernel, by decide +kernel, erfcf_infinity.1, erfcf_infinity.2, fun _ h => erfcf_nan h⟩

end AsIfReal
