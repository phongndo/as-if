import AsIfReal.BesselICells
import AsIf.MathCore.BesselIScaled

/-!
`e^(-x)*I_n x` for `n < 2`. Both functions solve a system whose errors do not grow, so a polynomial with a small
residual stays close to them. The polynomials are in `AsIf/MathCore/BesselIScaled.lean`.
-/

namespace AsIfReal.BesselI
open Real Set Filter Topology
open AsIf AsIf.Erf AsIf.BesselI AsIf.Poly AsIfReal.Erf
open AsIf.Cell (forceInts_eq)

set_option maxRecDepth 10000
set_option exponentiation.threshold 6000

/-- `e^(-x)*I_n x`. -/
noncomputable def W (n : ℕ) (x : ℝ) : ℝ := exp (-x)*besselI n x

theorem hasDerivAt_expNeg (x : ℝ) : HasDerivAt (fun x : ℝ => exp (-x)) (-exp (-x)) x :=
  (hasDerivAt_neg x).exp.congr_deriv (by ring)

theorem hasDerivAt_W0 (x : ℝ) : HasDerivAt (W 0) (W 1 x - W 0 x) x := by
  have h : HasDerivAt (fun y => exp (-y)*besselI 0 y) (-exp (-x)*besselI 0 x + exp (-x)*besselI 1 x) x :=
    (hasDerivAt_expNeg x).mul (hasDerivAt_I0 x)
  exact h.congr_deriv (by unfold W; ring)

theorem hasDerivAt_W1 {x : ℝ} (hx : x ≠ 0) : HasDerivAt (W 1) (W 0 x - W 1 x - W 1 x/x) x := by
  have h : HasDerivAt (fun y => exp (-y)*besselI 1 y) (-exp (-x)*besselI 1 x + exp (-x)*(besselI 0 x - besselI 1 x/x)) x :=
    (hasDerivAt_expNeg x).mul (hasDerivAt_I1 hx)
  exact h.congr_deriv (by unfold W; ring)

theorem continuous_W (n : ℕ) : Continuous (W n) := by
  have hF : Continuous (F n) := continuous_iff_continuousAt.mpr fun z => (hasDerivAt_F n z).continuousAt
  have h : W n = fun x => exp (-x)*((x/2)^n*F n (x^2/4)) := by funext x; rw [W, besselI_eq]
  rw [h]
  have q : Continuous fun x : ℝ => F n (x^2/4) := hF.comp (by fun_prop)
  fun_prop

theorem W_zero : W 0 0 = 1 ∧ W 1 0 = 0 := by
  constructor <;> simp [W, besselI_at_zero]

theorem W_pos (n : ℕ) {x : ℝ} (h : 0 < x) : 0 < W n x := mul_pos (exp_pos _) (besselI_pos n h)

theorem W1_le_W0 (x : ℝ) : W 1 x ≤ W 0 x :=
  mul_le_mul_of_nonneg_left I1_le_I0 (exp_pos _).le

/-- `W 0` decreases. -/
theorem W0_anti : Antitone (W 0) :=
  antitone_of_deriv_nonpos (fun x => (hasDerivAt_W0 x).differentiableAt) fun x => by
    rw [(hasDerivAt_W0 x).deriv]; linarith [W1_le_W0 x]

/-! ### The maximum of `W 1` -/

/-- `x*e^(2x)` times the slope of `W 1`. It increases up to 1 and decreases from there on. -/
noncomputable def H (x : ℝ) : ℝ := exp (2*x)*(x*W 0 x - (x+1)*W 1 x)

theorem W1_slope {x : ℝ} (hx : x ≠ 0) : HasDerivAt (W 1) (exp (-(2*x))*H x/x) x :=
  (hasDerivAt_W1 hx).congr_deriv (by
    have e : exp (-(2*x))*exp (2*x) = 1 := by rw [← exp_add]; simp
    unfold H
    rw [← mul_assoc, e]; field_simp; ring)

theorem hasDerivAt_H {x : ℝ} (hx : x ≠ 0) : HasDerivAt H (exp (2*x)*((1-x)*W 1 x)/x) x := by
  have h1 : HasDerivAt (fun y : ℝ => exp (2*y)) (exp (2*x)*2) x := by
    simpa using ((hasDerivAt_id x).const_mul 2).exp
  have h2 : HasDerivAt (fun y => y*W 0 y) (1*W 0 x + x*(W 1 x - W 0 x)) x := (hasDerivAt_id x).mul (hasDerivAt_W0 x)
  have h3 : HasDerivAt (fun y => (y+1)*W 1 y) (1*W 1 x + (x+1)*(W 0 x - W 1 x - W 1 x/x)) x :=
    ((hasDerivAt_id x).add_const 1).mul (hasDerivAt_W1 hx)
  have h : HasDerivAt (fun y => exp (2*y)*(y*W 0 y - (y+1)*W 1 y)) (exp (2*x)*2*(x*W 0 x - (x+1)*W 1 x) +
      exp (2*x)*(1*W 0 x + x*(W 1 x - W 0 x) - (1*W 1 x + (x+1)*(W 0 x - W 1 x - W 1 x/x)))) x := h1.mul (h2.sub h3)
  exact h.congr_deriv (by field_simp; ring)

theorem continuous_H : Continuous H := by
  have := continuous_W 0
  have := continuous_W 1
  unfold H; fun_prop

theorem H_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ H x := by
  have m : MonotoneOn H (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) continuous_H.continuousOn (fun y hy => ?_) fun y hy => ?_ <;>
      rw [interior_Icc] at hy
    · exact (hasDerivAt_H hy.1.ne').differentiableAt.differentiableWithinAt
    · rw [(hasDerivAt_H hy.1.ne').deriv]
      have := W_pos 1 hy.1
      have := hy.1
      have : 0 ≤ 1-y := by linarith [hy.2]
      positivity
  have h := m ⟨le_rfl, zero_le_one⟩ ⟨h0, h1⟩ h0
  rwa [show H 0 = 0 by simp [H, W_zero.2]] at h

theorem H_anti : AntitoneOn H (Ici 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 1) continuous_H.continuousOn (fun y hy => ?_) fun y hy => ?_ <;>
    rw [interior_Ici, mem_Ioi] at hy
  · exact (hasDerivAt_H (by linarith : y ≠ 0)).differentiableAt.differentiableWithinAt
  · have y0 : 0 < y := by linarith
    rw [(hasDerivAt_H y0.ne').deriv]
    have := W_pos 1 y0
    have : 0 ≤ y-1 := by linarith
    have : 0 ≤ exp (2*y)*((y-1)*W 1 y)/y := by positivity
    rw [show exp (2*y)*((1-y)*W 1 y)/y = -(exp (2*y)*((y-1)*W 1 y)/y) by ring]
    linarith

theorem W1_mono {m : ℝ} (h : ∀ y, 0 < y → y ≤ m → 0 ≤ H y) : MonotoneOn (W 1) (Icc 0 m) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 m) (continuous_W 1).continuousOn (fun y hy => ?_) fun y hy => ?_ <;>
    rw [interior_Icc] at hy
  · exact (W1_slope hy.1.ne').differentiableAt.differentiableWithinAt
  · rw [(W1_slope hy.1.ne').deriv]
    have := h y hy.1 hy.2.le
    have := hy.1
    positivity

theorem W1_anti {m : ℝ} (m0 : 0 < m) (h : ∀ y, m ≤ y → H y ≤ 0) : AntitoneOn (W 1) (Ici m) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici m) (continuous_W 1).continuousOn (fun y hy => ?_) fun y hy => ?_ <;>
    rw [interior_Ici, mem_Ioi] at hy
  · exact (W1_slope (m0.trans hy).ne').differentiableAt.differentiableWithinAt
  · have y0 := m0.trans hy
    rw [(W1_slope y0.ne').deriv, show exp (-(2*y))*H y/y = -(exp (-(2*y))*(-H y)/y) by ring]
    have : 0 ≤ -H y := by linarith [h y hy.le]
    have : 0 ≤ exp (-(2*y))*(-H y)/y := by positivity
    linarith

/-- `W 1` has one maximum, so between two points it is not below both. -/
theorem W1_dip {a m b : ℝ} (a0 : 0 ≤ a) (h1 : a ≤ m) (h2 : m ≤ b) : W 1 a ≤ W 1 m ∨ W 1 b ≤ W 1 m := by
  rcases le_or_gt 0 (H m) with c | c
  · refine .inl (W1_mono (m := m) (fun y y0 ym => ?_) ⟨a0, h1⟩ ⟨a0.trans h1, le_rfl⟩ h1)
    rcases le_total y 1 with d | d
    · exact H_nonneg y0.le d
    · exact c.trans (H_anti (mem_Ici.mpr d) (mem_Ici.mpr (d.trans ym)) ym)
  · have m1 : 1 < m := by
      by_contra n
      exact absurd (H_nonneg (a0.trans h1) (not_lt.mp n)) (not_le.mpr c)
    exact .inr (W1_anti (by linarith) (fun y hy => (H_anti (mem_Ici.mpr m1.le) (mem_Ici.mpr (m1.le.trans hy)) hy).trans c.le)
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr h2) h2)

/-- **The scaled system.** `p` and `q` follow the equations of `κ*W 0` and `κ*W 1` up to `r`. The distance grows by
at most the integral of `r`. -/
theorem W_system {p q r : ℝ → ℝ} {κ a b ρ : ℝ} (ha : 0 < a) (ρ0 : 0 ≤ ρ)
    (hp : ∀ x ∈ Icc a b, HasDerivAt p (q x - p x) x)
    (hq : ∀ x ∈ Icc a b, HasDerivAt q (p x - q x - q x/x + r x) x)
    (hr : ∀ x ∈ Icc a b, |r x| ≤ ρ) {x : ℝ} (hx : x ∈ Icc a b) :
    √((p x - κ*W 0 x)^2 + (q x - κ*W 1 x)^2) ≤ √((p a - κ*W 0 a)^2 + (q a - κ*W 1 a)^2) + ρ*(x-a) := by
  have S := system (β := 0) (ρ := ρ) (a := a) (b := b) (d := fun y => p y - κ*W 0 y) (e := fun y => q y - κ*W 1 y)
    (d' := fun y => q y - p y - κ*(W 1 y - W 0 y)) (e' := fun y => p y - q y - q y/y + r y - κ*(W 0 y - W 1 y - W 1 y/y))
    (fun y hy => (hp y hy).sub ((hasDerivAt_W0 y).const_mul κ))
    (fun y hy => (hq y hy).sub ((hasDerivAt_W1 (ha.trans_le hy.1).ne').const_mul κ)) le_rfl ρ0 (fun y hy => ?_) hx
  · simpa only [zero_mul, exp_zero, one_mul] using S
  · have y0 : 0 < y := ha.trans_le hy.1
    obtain ⟨D, hD⟩ : ∃ D, D = p y - κ*W 0 y := ⟨_, rfl⟩
    obtain ⟨G, hG⟩ : ∃ G, G = q y - κ*W 1 y := ⟨_, rfl⟩
    have e1 : q y - p y - κ*(W 1 y - W 0 y) = G - D := by rw [hD, hG]; ring
    have e2 : p y - q y - q y/y + r y - κ*(W 0 y - W 1 y - W 1 y/y) = D - G - G/y + r y := by rw [hD, hG]; ring
    rw [← hD, ← hG, e1, e2]
    have g : 0 ≤ G^2/y := by positivity
    have w : G*r y ≤ ρ*√(D^2+G^2) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, mul_comm]
      exact mul_le_mul (hr y hy) (abs_le_pair D G).2 (abs_nonneg _) ρ0
    have e3 : D*(G-D) + G*(D-G-G/y+r y) = -(D-G)^2 - G^2/y + G*r y := by ring
    rw [e3]
    linarith [sq_nonneg (D-G)]

/-- The same from 0 on, where the equation of `W 1` is singular. -/
theorem W_system_zero {p q r : ℝ → ℝ} {κ b ρ : ℝ} (ρ0 : 0 ≤ ρ)
    (hp : ∀ x ∈ Ioc 0 b, HasDerivAt p (q x - p x) x)
    (hq : ∀ x ∈ Ioc 0 b, HasDerivAt q (p x - q x - q x/x + r x) x)
    (hr : ∀ x ∈ Ioc 0 b, |r x| ≤ ρ) (cp : ContinuousAt p 0) (cq : ContinuousAt q 0) (p0 : p 0 = κ) (q0 : q 0 = 0)
    {x : ℝ} (hx : x ∈ Ioc 0 b) : √((p x - κ*W 0 x)^2 + (q x - κ*W 1 x)^2) ≤ ρ*x := by
  have c : ContinuousAt (fun a => √((p a - κ*W 0 a)^2 + (q a - κ*W 1 a)^2) + ρ*x) 0 := by
    have w0 := (continuous_W 0).continuousAt (x := 0)
    have w1 := (continuous_W 1).continuousAt (x := 0)
    exact ((((cp.sub (continuousAt_const.mul w0)).pow 2).add ((cq.sub (continuousAt_const.mul w1)).pow 2)).sqrt).add
      continuousAt_const
  have t : Tendsto (fun a => √((p a - κ*W 0 a)^2 + (q a - κ*W 1 a)^2) + ρ*x) (𝓝[>] 0) (𝓝 (ρ*x)) := by
    have h := c.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [p0, q0, W_zero.1, W_zero.2] using h
  refine ge_of_tendsto t ?_
  filter_upwards [Ioc_mem_nhdsGT hx.1] with a ha
  have s : ∀ y ∈ Icc a x, y ∈ Ioc 0 b := fun y hy => ⟨ha.1.trans_le hy.1, hy.2.trans hx.2⟩
  have h := W_system (κ := κ) ha.1 ρ0 (fun y hy => hp y (s y hy)) (fun y hy => hq y (s y hy)) (fun y hy => hr y (s y hy))
    (x := x) ⟨ha.2, le_rfl⟩
  have m : ρ*(x-a) ≤ ρ*x := mul_le_mul_of_nonneg_left (by linarith [ha.1]) ρ0
  linarith

/-! ### Up to 8 -/

theorem ev_nearRes (p q r : List ℤ) (v : ℝ) : ev (nearRes p q r) v = v*ev r v + (16*v+1)*ev q v + 8*ev p v := by
  rw [nearRes, ev_add, ev_add, ev_scale, ev_add, ev_scale, ev, ev]; push_cast; ring

/-- `e^(-x)*I_0 x` and `e^(-x)*I_1 x` up to 8, for `x = 8v`. -/
theorem near_scaled {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) (ok : nearResOk = true) :
    |ev nearW0 v/2^130 - W 0 (8*v)| ≤ 1/2^112 ∧ |ev nearW1 v/2^133 - W 1 (8*v)| ≤ 1/2^112 := by
  have res : ∃ t, nearRes nearW0 (der nearW0) (der (der nearW0)) = 0::t ∧ total t ≤ 2^20 := by
    simp only [nearResOk, serI_eq, forceInts_eq] at ok
    change (match nearRes nearW0 (der nearW0) (der (der nearW0)) with
      | [] => false
      | c::t => decide (c = 0) && totalN t 0 fun R => Nat.ble R (2^20)) = true at ok
    split at ok
    · simp at ok
    · rename_i c t e
      rw [totalN_eq, add_zero, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at ok
      exact ⟨t, by rw [e, ok.1], ok.2⟩
  obtain ⟨t, et, ht⟩ := res
  have ht : (total t : ℝ) ≤ 2^20 := by exact_mod_cast ht
  have id' (v : ℝ) : v*ev (der (der nearW0)) v + (16*v+1)*ev (der nearW0) v + 8*ev nearW0 v = v*ev t v := by
    rw [← ev_nearRes, et, ev]; push_cast; ring
  have w1 (v : ℝ) : ev nearW1 v = 8*ev nearW0 v + ev (der nearW0) v := by
    rw [nearW1, ev_add, ev_scale]; push_cast; ring
  have a0 : ev nearW0 0 = 2^130 := by rw [nearW0, ev]; push_cast; ring
  have a1 : ev nearW1 0 = 0 := by have := id' 0; rw [w1]; linarith
  have lin (y : ℝ) : HasDerivAt (fun y : ℝ => y/8) (1/8) y := (hasDerivAt_id y).div_const 8
  have cv (p : List ℤ) (y : ℝ) : HasDerivAt (fun y => ev p (y/8)) (ev (der p) (y/8)*(1/8)) y :=
    (hasDerivAt_ev p (y/8)).comp y (lin y)
  have dp (y : ℝ) : HasDerivAt (fun y => ev nearW0 (y/8)) (ev (der nearW0) (y/8)*(1/8)) y := cv nearW0 y
  have dq (y : ℝ) : HasDerivAt (fun y => ev (der nearW0) (y/8)) (ev (der (der nearW0)) (y/8)*(1/8)) y :=
    cv (der nearW0) y
  have dw (y : ℝ) : HasDerivAt (fun y => ev nearW1 (y/8)/8)
      ((8*(ev (der nearW0) (y/8)*(1/8)) + ev (der (der nearW0)) (y/8)*(1/8))/8) y := by
    have h : HasDerivAt (fun y => (8*ev nearW0 (y/8) + ev (der nearW0) (y/8))/8)
        ((8*(ev (der nearW0) (y/8)*(1/8)) + ev (der (der nearW0)) (y/8)*(1/8))/8) y :=
      (((dp y).const_mul 8).add (dq y)).div_const 8
    simpa only [w1] using h
  rcases h0.eq_or_lt with z | pos
  · rw [← z, mul_zero, a0, a1, W_zero.1, W_zero.2]; norm_num
  have S := W_system_zero (p := fun y => ev nearW0 (y/8)) (q := fun y => ev nearW1 (y/8)/8)
    (r := fun y => ev t (y/8)/64) (κ := 2^130) (b := 8) (ρ := 2^20/64) (by norm_num)
    (fun y _ => (dp y).congr_deriv (by simp only [w1]; ring))
    (fun y hy => (dw y).congr_deriv (by
      have y0 := hy.1.ne'
      have h := id' (y/8)
      simp only [w1]
      generalize ev (der (der nearW0)) (y/8) = A at *
      generalize ev (der nearW0) (y/8) = B at *
      generalize ev nearW0 (y/8) = C at *
      generalize ev t (y/8) = T at *
      field_simp
      linear_combination (512:ℝ)*h))
    (fun y hy => by
      have h := (ev_total t (x := y/8) (by rw [abs_le]; constructor <;> linarith [hy.1, hy.2])).trans ht
      rw [abs_div, abs_of_pos (show (0:ℝ) < 64 by norm_num)]
      gcongr)
    (dp 0).continuousAt (dw 0).continuousAt (by simp only [zero_div]; exact a0) (by simp only [zero_div]; rw [a1, zero_div])
    (x := 8*v) ⟨by linarith, by linarith⟩
  simp only [show 8*v/8 = v by ring] at S
  have b : (2:ℝ)^20/64*(8*v) ≤ 2^17 := by norm_num; linarith
  obtain ⟨s0, s1⟩ := abs_le_pair (ev nearW0 v - 2^130*W 0 (8*v)) (ev nearW1 v/8 - 2^130*W 1 (8*v))
  have s0 := (s0.trans S).trans b
  have s1 := (s1.trans S).trans b
  have P : (0:ℝ) < 2^130 := by positivity
  constructor
  · rw [show ev nearW0 v/2^130 - W 0 (8*v) = (ev nearW0 v - 2^130*W 0 (8*v))/2^130 by field_simp, abs_div, abs_of_pos P,
      div_le_iff₀ P]
    exact s0.trans (by norm_num)
  · rw [show ev nearW1 v/2^133 - W 1 (8*v) = (ev nearW1 v/8 - 2^130*W 1 (8*v))/2^130 by field_simp; ring, abs_div, abs_of_pos P,
      div_le_iff₀ P]
    exact s1.trans (by norm_num)

/-! ### From 8 on -/

theorem ev_wideRes (a z : ℕ) (p q r : List ℤ) (t : ℝ) :
    ev (wideRes a z p q r) t = 2*((a+t)*ev r t + ev q t) + z*(2*((a+t)*ev q t) + ev p t) := by
  rw [wideRes, ev_add, ev_scale, ev_scale, ev_add, ev_add, ev_scale, ev_times, ev_times]; push_cast; ring

theorem wide_near {a z R : ℕ} (a17 : 17 ≤ a) (z1 : 1 ≤ z) {p : List ℤ}
    (hR : total (wideRes a z p (der p) (der (der p))) ≤ R) {l s x : ℝ} (hl : l = z*(a-1)/2) (h1 : l ≤ x) (h2 : x ≤ l+z)
    (start : √((ev p (-1) - 2^120*W 0 l)^2 + (ev p (-1) + 2*ev (der p) (-1)/z - 2^120*W 1 l)^2) ≤ s) :
    √((ev p (2*x/z-a) - 2^120*W 0 x)^2 + (ev p (2*x/z-a) + 2*ev (der p) (2*x/z-a)/z - 2^120*W 1 x)^2) ≤ s + R/(8*z) := by
  have z0 : (0:ℝ) < z := by exact_mod_cast z1
  have a0 : (17:ℝ) ≤ a := by exact_mod_cast a17
  have l8 : 8*z ≤ l := by rw [hl]; nlinarith
  have l0 : 0 < l := by linarith
  have lin (y : ℝ) : HasDerivAt (fun y : ℝ => 2*y/z-a) (2/z) y := by
    have h : HasDerivAt (fun y : ℝ => 2*y/z-a) (2*1/z) y := (((hasDerivAt_id y).const_mul 2).div_const (z:ℝ)).sub_const (a:ℝ)
    exact h.congr_deriv (by ring)
  have dp (y : ℝ) : HasDerivAt (fun y => ev p (2*y/z-a)) (ev (der p) (2*y/z-a)*(2/z)) y := (hasDerivAt_ev p _).comp y (lin y)
  have dq (y : ℝ) : HasDerivAt (fun y => ev (der p) (2*y/z-a)) (ev (der (der p)) (2*y/z-a)*(2/z)) y :=
    (hasDerivAt_ev (der p) _).comp y (lin y)
  have dw (y : ℝ) : HasDerivAt (fun y => ev p (2*y/z-a) + 2*ev (der p) (2*y/z-a)/z)
      (ev (der p) (2*y/z-a)*(2/z) + 2*(ev (der (der p)) (2*y/z-a)*(2/z))/z) y :=
    (dp y).add (((dq y).const_mul 2).div_const (z:ℝ))
  have S := W_system (p := fun y => ev p (2*y/z-a)) (q := fun y => ev p (2*y/z-a) + 2*ev (der p) (2*y/z-a)/z)
    (r := fun y => ev (wideRes a z p (der p) (der (der p))) (2*y/z-a)/(z*y)) (κ := 2^120) (a := l) (b := l+z) (ρ := R/(z*l))
    l0 (by positivity) (fun y _ => (dp y).congr_deriv (by ring))
    (fun y hy => (dw y).congr_deriv (by
      have y0 : y ≠ 0 := (l0.trans_le hy.1).ne'
      have zn := z0.ne'
      rw [ev_wideRes, show (a:ℝ) + (2*y/z-a) = 2*y/z by ring]
      generalize ev (der (der p)) (2*y/z-a) = A
      generalize ev (der p) (2*y/z-a) = B
      generalize ev p (2*y/z-a) = C
      field_simp
      ring))
    (fun y hy => by
      have y0 : 0 < y := l0.trans_le hy.1
      have t1 : |2*y/z-a| ≤ 1 := by
        have u1 : (a:ℝ)-1 ≤ 2*y/z := by rw [le_div_iff₀ z0]; have := hy.1; rw [hl] at this; linarith
        have u2 : 2*y/z ≤ a+1 := by rw [div_le_iff₀ z0]; have := hy.2; rw [hl] at this; linarith
        rw [abs_le]; constructor <;> linarith
      have h := (ev_total (wideRes a z p (der p) (der (der p))) t1).trans (Nat.cast_le.mpr hR)
      rw [abs_div, abs_of_pos (show 0 < z*y by positivity)]
      have := hy.1
      gcongr)
    ⟨h1, h2⟩
  rw [show 2*l/z-a = -1 by rw [hl]; field_simp; ring] at S
  refine S.trans (add_le_add start ?_)
  calc (R:ℝ)/(z*l)*(x-l) ≤ R/(z*l)*z := by gcongr; linarith
    _ = R/l := by field_simp
    _ ≤ R/(8*z) := by gcongr

theorem wideAt_step (i : ℕ) : (wideAt (i+1) : ℝ) = wideAt i + wideZ i ∧ (wideAt i : ℝ) = wideZ i*((wideA i : ℕ)-1)/2 ∧
    17 ≤ wideA i ∧ 1 ≤ wideZ i := by
  refine ⟨?_, ?_, by unfold wideA; omega, Nat.one_le_two_pow⟩
  · have h : wideAt (i+1) = wideAt i + wideZ i := by
      unfold wideAt wideZ
      rcases (show (i+1)/8 = i/8 ∧ (i+1)%8 = i%8+1 ∨ (i+1)/8 = i/8+1 ∧ (i+1)%8 = 0 ∧ i%8 = 7 by omega) with ⟨a, b⟩ | ⟨a, b, c⟩
      · rw [a, b]; ring
      · rw [a, b, c, pow_succ]; ring
    exact_mod_cast h
  · unfold wideAt wideA; push_cast; ring

/-- What the chain of cells proves about the cell `i` with the center `c`. -/
def WideOk (i : ℕ) (c : ℤ) : Prop := ∀ x ∈ Icc (wideAt i : ℝ) (wideAt (i+1)),
  |ev (wide (wideA i) (wideZ i) c) (2*x/wideZ i - wideA i) - 2^120*W 0 x| ≤ 2^26 ∧
  |ev (wide1 (wideA i) (wideZ i) c) (2*x/wideZ i - wideA i)/wideZ i - 2^120*W 1 x| ≤ 2^26

theorem wides_sound {l : List ℤ} {i E : ℕ} {P Q : ℤ} (h : wides i l P Q E = true)
    (start : √((P - 2^120*W 0 (wideAt i))^2 + (Q - 2^120*W 1 (wideAt i))^2) ≤ E) {j : ℕ} {c : ℤ} (hc : l[j]? = some c) :
    WideOk (i+j) c := by
  induction l generalizing i P Q E j with
  | nil => simp at hc
  | cons w l ih =>
    simp only [wides, wideI_eq, forceInts_eq, totalN_eq, Arc.evalI_eq, AsIf.Sweep.forceNat_eq, AsIf.EFT.Lane.forceInt_eq,
      add_zero, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨next, first, a17, z1⟩ := wideAt_step i
    generalize hp : wide (wideA i) (wideZ i) w = p at *
    have p1 (t : ℝ) : ev (wide1 (wideA i) (wideZ i) w) t = wideZ i*ev p t + 2*ev (der p) t := by
      rw [wide1, hp, ev_add, ev_scale, ev_scale]; push_cast; ring
    generalize hR : total (wideRes (wideA i) (wideZ i) p (der p) (der (der p))) = R at *
    generalize ha : wideA i = a at *
    generalize hz : wideZ i = z at *
    have z0 : (0:ℝ) < z := by exact_mod_cast z1
    have a1 : ev p (-1) = (eval p (-1) : ℤ) := by rw [← ev_int]; norm_num
    have b1 : ev (der p) (-1) = (eval (der p) (-1) : ℤ) := by rw [← ev_int]; norm_num
    have a2 : ev p 1 = (eval p 1 : ℤ) := by rw [← ev_int]; norm_num
    have b2 : ev (der p) 1 = (eval (der p) 1 : ℤ) := by rw [← ev_int]; norm_num
    generalize eval p (-1) = u at *
    generalize eval (der p) (-1) = v at *
    generalize hE : E + (P-u).natAbs + (Q-(u+2*v/z)).natAbs + R/(8*z) + 3 = E' at *
    have fl (v : ℤ) : |((2*v/z : ℤ) : ℝ) - 2*v/z| ≤ 1 := by have := floor_near (2*v) z1; push_cast at this ⊢; exact this
    have s := sqrt_shift (P - 2^120*W 0 (wideAt i)) (Q - 2^120*W 1 (wideAt i)) (u - P) (u + 2*v/z - Q)
    rw [show (P:ℝ) - 2^120*W 0 (wideAt i) + (u - P) = ev p (-1) - 2^120*W 0 (wideAt i) by rw [a1]; ring,
      show (Q:ℝ) - 2^120*W 1 (wideAt i) + (u + 2*v/z - Q) = ev p (-1) + 2*ev (der p) (-1)/z - 2^120*W 1 (wideAt i) by
        rw [a1, b1]; ring] at s
    have s := s.trans (add_le_add (add_le_add start le_rfl) le_rfl)
    have big : (E:ℝ) + |(u:ℝ) - P| + |(u:ℝ) + 2*v/z - Q| + R/(8*z) + 1 ≤ E' := by
      have f : (R:ℝ)/(8*z) ≤ (R/(8*z) : ℕ) + 1 := by
        have := (Nat.div_lt_iff_lt_mul (show 0 < 8*z by omega)).mp (Nat.lt_succ_self (R/(8*z)))
        have : (R:ℝ) < ((R/(8*z) : ℕ) + 1)*(8*z) := by exact_mod_cast this
        rw [div_le_iff₀ (by positivity)]; exact this.le
      have g1 : ((P - u).natAbs : ℝ) = |(u:ℝ) - P| := by rw [abs_sub_comm, Nat.cast_natAbs]; push_cast; rfl
      have g2 : |(u:ℝ) + 2*v/z - Q| ≤ ((Q - (u+2*v/z)).natAbs : ℝ) + 1 := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_sub_comm, Int.cast_sub, Int.cast_add]
        have t := abs_add_le ((Q:ℝ) - (u + ((2*v/z : ℤ) : ℝ))) (((2*v/z : ℤ) : ℝ) - 2*v/z)
        rw [show (Q:ℝ) - (u + ((2*v/z : ℤ) : ℝ)) + (((2*v/z : ℤ) : ℝ) - 2*v/z) = Q - (u + 2*v/z) by ring] at t
        linarith [fl v]
      have : (E:ℝ) + (P-u).natAbs + (Q-(u+2*v/z)).natAbs + (R/(8*z) : ℕ) + 3 = E' := by exact_mod_cast hE
      linarith
    have at' (x : ℝ) (hx : x ∈ Icc (wideAt i : ℝ) (wideAt (i+1))) :=
      wide_near a17 z1 hR.le first hx.1 (hx.2.trans next.le) s
    have at' (x : ℝ) (hx : x ∈ Icc (wideAt i : ℝ) (wideAt (i+1))) := (at' x hx).trans (show _ ≤ (E':ℝ) - 1 by linarith)
    rcases j with _ | j
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
      subst hc
      rw [Nat.add_zero, WideOk, ha, hz, hp]
      intro x hx
      have here := at' x hx
      have k : (E':ℝ) ≤ 2^26 := by exact_mod_cast h1
      obtain ⟨s0, s1⟩ := abs_le_pair (ev p (2*x/z-a) - 2^120*W 0 x) (ev p (2*x/z-a) + 2*ev (der p) (2*x/z-a)/z - 2^120*W 1 x)
      refine ⟨(s0.trans here).trans (by linarith), ?_⟩
      rw [p1, show (z*ev p (2*x/z-a) + 2*ev (der p) (2*x/z-a))/z = ev p (2*x/z-a) + 2*ev (der p) (2*x/z-a)/z by field_simp]
      exact (s1.trans here).trans (by linarith)
    · rw [List.getElem?_cons_succ] at hc
      have right := at' (wideAt (i+1)) ⟨by rw [next]; linarith, le_rfl⟩
      rw [show 2*(wideAt (i+1) : ℝ)/z-a = 1 by rw [next, first]; field_simp; ring, a2, b2] at right
      generalize eval p 1 = P' at *
      generalize eval (der p) 1 = v' at *
      have t := sqrt_shift (P' - 2^120*W 0 (wideAt (i+1))) (P' + 2*v'/z - 2^120*W 1 (wideAt (i+1))) 0
        (((2*v'/z : ℤ) : ℝ) - 2*v'/z)
      rw [abs_zero, add_zero, add_zero, show (P':ℝ) + 2*v'/z - 2^120*W 1 (wideAt (i+1)) + (((2*v'/z : ℤ) : ℝ) - 2*v'/z) =
        ((P' + 2*v'/z : ℤ) : ℝ) - 2^120*W 1 (wideAt (i+1)) by push_cast; ring] at t
      have := ih h2 (by linarith [fl v']) hc
      rwa [show i+1+j = i+(j+1) by omega] at this

end AsIfReal.BesselI
