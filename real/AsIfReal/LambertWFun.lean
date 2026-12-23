import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
The principal branch of the Lambert W function, and one step of Halley's iteration for it in exact
arithmetic. Mathlib has no name for `W`, so it is defined here as the inverse of `w ↦ w * e^w` on
`[-1, ∞)`. That inverse is an arbitrary number where no preimage exists, so every statement about it needs
`-exp (-1) ≤ x`. There `lambertW_spec` and `lambertW_eq` determine it.
-/

namespace AsIfReal
open Real Set

/-- The solution `w ≥ -1` of `w * e^w = x`. -/
noncomputable def lambertW (x : ℝ) : ℝ := Function.invFunOn (fun w : ℝ => w*exp w) (Ici (-1)) x

namespace LambertW

/-- `w * e^w` -/
noncomputable def back (w : ℝ) : ℝ := w*exp w

theorem back_continuous : Continuous back := by unfold back; fun_prop

theorem back_deriv (w : ℝ) : HasDerivAt back ((1+w)*exp w) w := by
  have h : HasDerivAt (fun y : ℝ => y*exp y) (1*exp w + w*exp w) w :=
    (hasDerivAt_id' w).mul (hasDerivAt_exp w)
  exact h.congr_deriv (by ring)

theorem back_strict : StrictMonoOn back (Ici (-1)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) back_continuous.continuousOn
  intro w hw
  rw [interior_Ici, mem_Ioi] at hw
  rw [(back_deriv w).deriv]
  exact mul_pos (by linarith) (exp_pos w)

theorem back_onto {x : ℝ} (h : -exp (-1) ≤ x) : ∃ w ∈ Ici (-1:ℝ), back w = x := by
  have a : back (-1) ≤ x := by unfold back; linarith
  have b : x ≤ back (max x 0) := by
    unfold back
    rcases le_total x 0 with n | p
    · rw [max_eq_right n]; simpa using n
    · rw [max_eq_left p]
      nlinarith [one_le_exp p]
  obtain ⟨w, hw, e⟩ := intermediate_value_Icc (show (-1:ℝ) ≤ max x 0 by
    have := le_max_right x 0; linarith) back_continuous.continuousOn ⟨a, b⟩
  exact ⟨w, hw.1, e⟩

end LambertW

open LambertW

/-- **The defining property.** -/
theorem lambertW_spec {x : ℝ} (h : -exp (-1) ≤ x) :
    -1 ≤ lambertW x ∧ lambertW x*exp (lambertW x) = x :=
  Function.invFunOn_pos (f := fun w : ℝ => w*exp w) (s := Ici (-1)) (back_onto h)

/-- No other number at or above `-1` has it. -/
theorem lambertW_unique {w : ℝ} (h : -1 ≤ w) : lambertW (w*exp w) = w := by
  have low : -exp (-1) ≤ w*exp w := by
    have := back_strict.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
    unfold back at this; linarith
  have s := lambertW_spec low
  exact back_strict.injOn (mem_Ici.mpr s.1) (mem_Ici.mpr h) s.2

/-- The solution in `lambertW_spec` is the only one: every `w ≥ -1` with `w * e^w = x` is `lambertW x`. -/
theorem lambertW_eq {x w : ℝ} (h : -1 ≤ w) (e : w*exp w = x) : w = lambertW x := by
  rw [← e, lambertW_unique h]

/-- `lambertW x` is characterized by its two properties. -/
theorem lambertW_iff {x w : ℝ} (hx : -exp (-1) ≤ x) : w = lambertW x ↔ -1 ≤ w ∧ w*exp w = x :=
  ⟨fun e => e ▸ lambertW_spec hx, fun h => lambertW_eq h.1 h.2⟩

namespace LambertW

theorem le_of_back {a b : ℝ} (hb : -1 ≤ b) (h : back a ≤ back b) (ha : -1 ≤ a) : a ≤ b :=
  (back_strict.le_iff_le ha hb).mp h

theorem lt_of_back {a b : ℝ} (hb : -1 ≤ b) (h : back a < back b) (ha : -1 ≤ a) : a < b :=
  (back_strict.lt_iff_lt ha hb).mp h

/-- `back` is Lipschitz from below and above between two points. -/
theorem back_slope {a b : ℝ} (ha : -1 ≤ a) (h : a ≤ b) :
    0 ≤ back b - back a ∧ back b - back a ≤ (1+b)*exp b*(b-a) := by
  refine ⟨by linarith [back_strict.monotoneOn (mem_Ici.mpr ha) (mem_Ici.mpr (ha.trans h)) h], ?_⟩
  have := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le (f := back) (C := (1+b)*exp b)
    back_continuous.continuousOn (fun x _ => (back_deriv x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [interior_Icc] at hx
      rw [(back_deriv x).deriv]
      have := exp_le_exp.mpr hx.2.le
      have := hx.1; have := hx.2
      gcongr
      linarith) a ⟨le_rfl, h⟩ b ⟨h, le_rfl⟩ h
  exact this

/-! One step of Halley's iteration. `d` is the error before the step, `u = 1 + w`, and
`r = (w e^w - x)/e^w = w - W e^(-d)` with `W = w - d`. -/

theorem exp_four {d : ℝ} (h : |d| ≤ 0.3) :
    |exp (-d) - (1 - d + d^2/2 - d^3/6)| ≤ 0.0157*|d|^3 := by
  have b := exp_bound (x := -d) (by rw [abs_neg]; linarith) (show 0 < 4 by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at b
  push_cast at b
  rw [abs_neg] at b
  have e : exp (-d) - (1 - d + d^2/2 - d^3/6) =
      exp (-d) - (0 + (-d)^0/1 + (-d)^1/1 + (-d)^2/2 + (-d)^3/6) := by ring
  rw [e]
  refine b.trans ?_
  have p : |d|^4 ≤ 0.3*|d|^3 := by
    rw [pow_succ' |d| 3]; gcongr
  have p0 : 0 ≤ |d|^3 := by positivity
  norm_num
  linarith

/-- The distance between `r` and its second-order expansion. -/
theorem residual_near {w d : ℝ} (u0 : 0 < 1+w) (h : |d| ≤ 0.3) :
    |(w - (w-d)*exp (-d)) - ((1+w)*d - (w+2)*d^2/2)| ≤ (0.183*(1+w) + 0.41)*|d|^3 := by
  have b := exp_four h
  generalize exp (-d) = E at *
  set t := E - (1 - d + d^2/2 - d^3/6) with ht
  have e : (w - (w-d)*E) - ((1+w)*d - (w+2)*d^2/2) =
      (1+w)*(d^3/6 - t) + (1/3*d^3 - (1/6)*d*d^3 + (1+d)*t) := by
    rw [ht]; ring
  have c : |d^3| = |d|^3 := abs_pow d 3
  have p0 : 0 ≤ |d|^3 := by positivity
  have b1 : |d^3/6 - t| ≤ 0.183*|d|^3 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div, c, abs_of_pos (show (0:ℝ) < 6 by norm_num)]
    linarith
  have b2 : |1/3*d^3 - (1/6)*d*d^3 + (1+d)*t| ≤ 0.41*|d|^3 := by
    have h1 : |(1/6)*d*d^3| ≤ 0.05*|d|^3 := by
      rw [abs_mul, abs_mul, c, abs_of_pos (show (0:ℝ) < 1/6 by norm_num)]
      gcongr; linarith
    have h2 : |(1+d)*t| ≤ 1.3*(0.0157*|d|^3) := by
      rw [abs_mul]
      gcongr
      have := abs_le.mp h
      rw [abs_le]; constructor <;> linarith
    have h3 : |1/3*d^3| = 1/3*|d|^3 := by
      rw [abs_mul, c]; norm_num
    refine (abs_add_le _ _).trans ?_
    have := abs_sub (1/3*d^3) ((1/6)*d*d^3)
    linarith
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos u0]
  have := mul_le_mul_of_nonneg_left b1 u0.le
  linarith

theorem small_aux {u a K r : ℝ} (u0 : 0 < u) (a0 : 0 ≤ a) (aK : a ≤ K) (hK : K ≤ 0.3)
    (h : (u+1)*a ≤ K*u) (all : r ≤ u*a + (u+1)*a^2/2 + (0.183*u + 0.41)*a^3) :
    (u+1)*r ≤ 1.2*K*u^2 := by
  have K0 : 0 ≤ K := a0.trans aK
  have b0 : 0 ≤ (u+1)*a := by positivity
  have s : ((u+1)*a)^2 ≤ (K*u)^2 := by gcongr
  have t3 : (u+1)*((0.183*u + 0.41)*a^3) ≤ 0.41*(((u+1)*a)^2*a) := by
    have : 0 ≤ (u+1)*a^3*(0.227*u) := by positivity
    have e : 0.41*(((u+1)*a)^2*a) - (u+1)*((0.183*u + 0.41)*a^3) = (u+1)*a^3*(0.227*u) := by ring
    linarith
  have t4 : ((u+1)*a)^2*a ≤ (K*u)^2*K := by gcongr
  have t1 : u*((u+1)*a) ≤ u*(K*u) := by gcongr
  have e1 : (K*u)^2 ≤ 0.3*(K*u^2) := by
    calc (K*u)^2 = K*(K*u^2) := by ring
      _ ≤ _ := by gcongr
  have e2 : (K*u)^2*K ≤ 0.09*(K*u^2) := by
    calc (K*u)^2*K ≤ (0.3*(K*u^2))*0.3 := by gcongr
      _ = _ := by ring
  have all := mul_le_mul_of_nonneg_left all (show 0 ≤ u+1 by linarith)
  have p : 0 ≤ K*u^2 := by positivity
  have x1 : (u+1)*(u*a + (u+1)*a^2/2 + (0.183*u + 0.41)*a^3) =
      u*((u+1)*a) + ((u+1)*a)^2/2 + (u+1)*((0.183*u + 0.41)*a^3) := by ring
  have x2 : u*(K*u) = K*u^2 := by ring
  have x3 : 1.2*K*u^2 = 1.2*(K*u^2) := by ring
  rw [x1] at all
  rw [x3]
  linarith

/-- The size of the residual. -/
theorem residual_small {w d K : ℝ} (u0 : 0 < 1+w) (hK : K ≤ 0.3) (h : (w+2)*|d| ≤ K*(1+w)) :
    (w+2)*|w - (w-d)*exp (-d)| ≤ 1.2*K*(1+w)^2 := by
  have d0 := abs_nonneg d
  have dK : |d| ≤ K := by
    by_contra c
    push Not at c
    have : K*(1+w) < |d| * (1+w) := by gcongr
    linarith
  have near := residual_near u0 (dK.trans hK)
  generalize w - (w-d)*exp (-d) = r at *
  have t : |(1+w)*d - (w+2)*d^2/2| ≤ (1+w)*|d| + (w+2)*|d|^2/2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos u0, abs_div, abs_mul, abs_pow, abs_of_pos (show (0:ℝ) < 2 by norm_num),
      abs_of_pos (show 0 < w+2 by linarith)]
  have s := abs_sub_abs_le_abs_sub r ((1+w)*d - (w+2)*d^2/2)
  have e : w+2 = 1+w+1 := by ring
  have := small_aux (u := 1+w) (a := |d|) (K := K) (r := |r|) u0 d0 dK hK (by rw [← e]; exact h)
    (by rw [← e]; linarith)
  rwa [← e] at this

/-- The exact step, as a function of the residual. -/
noncomputable def jump (u r : ℝ) : ℝ := 2*u*r/(2*u^2 - (u+1)*r)

theorem jump_room {u r K : ℝ} (u0 : 0 < u) (h : (u+1)*|r| ≤ K*u^2) :
    (2-K)*u^2 ≤ 2*u^2 - (u+1)*r := by
  have := mul_le_mul_of_nonneg_left (le_abs_self r) (show 0 ≤ u+1 by linarith)
  linarith

theorem halley_aux {u d r : ℝ} (u0 : 0 < u) (h : (u+1)*|d| ≤ 0.3*u) (small : (u+1)*|r| ≤ 0.36*u^2)
    (near : |r - (u*d - (u+1)*d^2/2)| ≤ (0.183*u + 0.41)*|d|^3) :
    |d - jump u r| ≤ 0.6*((u+1)/u)^2*|d|^3 := by
  have room := jump_room u0 small
  have pos : 0 < 2*u^2 - (u+1)*r := lt_of_lt_of_le (by norm_num; positivity) room
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = r - (u*d - (u+1)*d^2/2) := ⟨_, rfl⟩
  rw [← hρ] at near
  have e : d - jump u r = ((u+1)^2*d^3/2 - ρ*((u+1)*d + 2*u))/(2*u^2 - (u+1)*r) := by
    unfold jump
    rw [eq_div_iff pos.ne', sub_mul, div_mul_cancel₀ _ pos.ne', hρ]; ring
  rw [e, abs_div, abs_of_pos pos, div_le_iff₀ pos]
  have c : |d^3| = |d|^3 := abs_pow d 3
  have p0 : 0 ≤ |d|^3 := by positivity
  have t1 : |(u+1)^2*d^3/2| = (u+1)^2/2*|d|^3 := by
    rw [show (u+1)^2*d^3/2 = (u+1)^2/2*d^3 by ring, abs_mul, c, abs_of_nonneg (by positivity)]
  have t2 : |(u+1)*d + 2*u| ≤ 2.3*u := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (show 0 < u+1 by linarith), abs_of_pos (show 0 < 2*u by linarith)]
    linarith
  have t3 : |ρ*((u+1)*d + 2*u)| ≤ (0.183*u + 0.41)*|d|^3*(2.3*u) := by
    rw [abs_mul]; gcongr
  have t4 : (0.183*u + 0.41)*(2.3*u) ≤ 0.48*(u+1)^2 := by nlinarith
  refine (abs_sub _ _).trans ?_
  rw [t1]
  have t5 : (0.183*u + 0.41)*|d|^3*(2.3*u) ≤ 0.48*(u+1)^2*|d|^3 := by
    calc _ = (0.183*u + 0.41)*(2.3*u)*|d|^3 := by ring
      _ ≤ _ := by gcongr
  have q : 0.6*((u+1)/u)^2*|d|^3*((2-0.36)*u^2) = 0.984*((u+1)^2*|d|^3) := by
    field_simp; norm_num; ring
  have p1 : 0 ≤ (u+1)^2*|d|^3 := by positivity
  have last : 0.6*((u+1)/u)^2*|d|^3*((2-0.36)*u^2) ≤ 0.6*((u+1)/u)^2*|d|^3*(2*u^2 - (u+1)*r) := by
    gcongr
  linarith

/-- **Cubic convergence.** -/
theorem halley {w d : ℝ} (u0 : 0 < 1+w) (h : (w+2)*|d| ≤ 0.3*(1+w)) :
    |d - jump (1+w) (w - (w-d)*exp (-d))| ≤ 0.6*((w+2)/(1+w))^2*|d|^3 := by
  have small := residual_small u0 le_rfl h
  have d3 : |d| ≤ 0.3 := by
    by_contra c
    push Not at c
    have : 0.3*(1+w) < |d| * (1+w) := by gcongr
    linarith [abs_nonneg d]
  have near := residual_near u0 d3
  have e : w+2 = 1+w+1 := by ring
  rw [e] at h small near ⊢
  exact halley_aux u0 h (small.trans (le_of_eq (by ring))) near

/-- The step depends on the residual with slope about `1/u`. -/
theorem jump_near {u r s K : ℝ} (u0 : 0 < u) (hK : K < 2) (hr : (u+1)*|r| ≤ K*u^2)
    (hs : (u+1)*|s| ≤ K*u^2) : |jump u s - jump u r| ≤ 4/(2-K)^2*(|s - r|/u) := by
  have a := jump_room u0 hr
  have b := jump_room u0 hs
  have m : 0 < (2-K)*u^2 := by have : 0 < 2-K := by linarith
                               positivity
  have pa := lt_of_lt_of_le m a
  have pb := lt_of_lt_of_le m b
  have e : jump u s - jump u r = 4*u^3*(s-r)/((2*u^2 - (u+1)*s)*(2*u^2 - (u+1)*r)) := by
    unfold jump
    rw [div_sub_div _ _ pb.ne' pa.ne']; congr 1; ring
  rw [e, abs_div, abs_of_pos (mul_pos pb pa), div_le_iff₀ (mul_pos pb pa), abs_mul,
    abs_of_pos (show 0 < 4*u^3 by positivity)]
  have k : 0 < 2-K := by linarith
  calc 4*u^3*|s-r| = 4/(2-K)^2*(|s - r|/u)*(((2-K)*u^2)*((2-K)*u^2)) := by field_simp
    _ ≤ _ := by gcongr

end LambertW
end AsIfReal
