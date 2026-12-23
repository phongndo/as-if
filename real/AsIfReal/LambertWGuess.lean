import AsIfReal.LambertWFun

/-!
The first guesses of `lambert_w0f` in exact arithmetic. `w * e^w` grows with `w`, so a guess is within
`d` of `W(x)` when `x` lies between the images of the two numbers at distance `d`.
-/

namespace AsIfReal.LambertW
open Real

set_option maxRecDepth 10000

theorem exp_five {t : ℝ} (h : |t| ≤ 1) :
    |exp t - (1 + t + t^2/2 + t^3/6 + t^4/24)| ≤ |t|^5/100 := by
  have b := exp_bound h (show 0 < 5 by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at b
  push_cast at b
  refine le_trans (le_of_eq ?_) (b.trans (le_of_eq ?_))
  · congr 1; ring
  · ring

/-- The first Padé approximant is below `e^(-t)`. -/
theorem pade {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) : 1 - t/2 ≤ exp (-t)*(1 + t/2) := by
  have b := (abs_le.mp (exp_five (t := -t) (by rw [abs_neg, abs_of_nonneg t0]; exact t1))).1
  rw [abs_neg, abs_of_nonneg t0] at b
  have l : 1 - t + t^2/2 - t^3/6 + t^4/24 - t^5/100 ≤ exp (-t) := by
    have e : 1 + -t + (-t)^2/2 + (-t)^3/6 + (-t)^4/24 = 1 - t + t^2/2 - t^3/6 + t^4/24 := by ring
    rw [e] at b; linarith
  have h3 : 0 ≤ t^3 := by positivity
  have h4 : t^4 ≤ t^3 := pow_le_pow_of_le_one t0 t1 (by norm_num)
  have h5 : 0 ≤ t^5 := by positivity
  have h6 : t^6 ≤ t^5 := pow_le_pow_of_le_one t0 t1 (by norm_num)
  have e : (1 - t + t^2/2 - t^3/6 + t^4/24 - t^5/100)*(1 + t/2) =
      1 - t/2 + t^3/12 - t^4/24 + (1/48-1/100)*t^5 - t^6/200 := by ring
  calc 1 - t/2 ≤ (1 - t + t^2/2 - t^3/6 + t^4/24 - t^5/100)*(1 + t/2) := by rw [e]; linarith
    _ ≤ _ := by gcongr

/-! ### The rational guess, for `-0.32 ≤ x ≤ 3`. -/

noncomputable def top (x : ℝ) : ℝ := 1 + x*(1.6 + 0.35*x)
noncomputable def bot (x : ℝ) : ℝ := 1 + x*(2.6 + x*(1.45 + 0.14*x))

/-- Substitute `x = s - 0.32`. Every coefficient is positive then. -/
theorem from_low {x : ℝ} (h : -0.32 ≤ x) : ∃ s : ℝ, 0 ≤ s ∧ x = s - 0.32 := ⟨x + 0.32, by linarith, by ring⟩

theorem top_low {x : ℝ} (h : -0.32 ≤ x) : 0.5238 ≤ top x := by
  obtain ⟨s, s0, rfl⟩ := from_low h
  unfold top; rw [← sub_nonneg]; ring_nf; positivity

theorem bot_low {x : ℝ} (h : -0.32 ≤ x) : 0.3118 ≤ bot x := by
  obtain ⟨s, s0, rfl⟩ := from_low h
  unfold bot; rw [← sub_nonneg]; ring_nf; positivity

theorem powers {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 3) (n k : ℕ) : 0 ≤ x^n ∧ x^(n+k) ≤ 3^k*x^n := by
  refine ⟨by positivity, ?_⟩
  rw [pow_add, mul_comm]
  gcongr

theorem ratio_high {x R : ℝ} (lo : -0.32 ≤ x) (hi : x ≤ 3) (hR : R*bot x = x*top x) :
    bot x ≤ 10/9*top x*exp (10/9*R) := by
  have P0 : 0 < top x := lt_of_lt_of_le (by norm_num) (top_low lo)
  have Q0 : 0 < bot x := lt_of_lt_of_le (by norm_num) (bot_low lo)
  rcases le_total 0 x with x0 | x0
  · have R0 : 0 ≤ R := by
      by_contra n
      have := mul_neg_of_neg_of_pos (not_le.mp n) Q0
      have := mul_nonneg x0 P0.le
      linarith
    have e := quadratic_le_exp_of_nonneg (show 0 ≤ 10/9*R by positivity)
    have key : bot x*bot x^2 ≤ 10/9*top x*(bot x^2 + 10/9*(x*top x)*bot x + 50/81*(x*top x)^2) := by
      have a1 := (powers x0 hi 1 0).1; have a2 := (powers x0 hi 2 0).1; have a3 := (powers x0 hi 3 0).1
      have a4 := (powers x0 hi 4 0).1; have a5 := (powers x0 hi 5 0).1; have a6 := (powers x0 hi 6 0).1
      have a7 := (powers x0 hi 6 1).2; have a8 := (powers x0 hi 6 2).2; have a9 := (powers x0 hi 6 3).2
      norm_num at a7 a8 a9
      unfold top bot
      nlinarith only [a1, a2, a3, a4, a5, a6, a7, a8, a9]
    have m : bot x ≤ 10/9*top x*(1 + 10/9*R + (10/9*R)^2/2) := by
      refine le_of_mul_le_mul_right ?_ (show 0 < bot x^2 by positivity)
      calc _ ≤ _ := key
        _ = _ := by rw [← hR]; ring
    exact m.trans (by gcongr)
  · -- `t` is the exponent with the sign changed.
    obtain ⟨t, ht⟩ : ∃ t, t = -(10/9*R) := ⟨_, rfl⟩
    have tQ : t*bot x = -(10/9)*(x*top x) := by rw [ht, ← hR]; ring
    have t0 : 0 ≤ t := by
      by_contra n
      have := mul_neg_of_neg_of_pos (not_le.mp n) Q0
      have := mul_nonneg_of_nonpos_of_nonpos x0 (neg_nonpos.mpr P0.le)
      linarith
    have t1 : t ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ Q0
      rw [tQ]
      obtain ⟨s, s0, rfl⟩ := from_low lo
      unfold top bot; rw [← sub_nonneg]; ring_nf; positivity
    have key : bot x*(bot x + -(5/9)*(x*top x)) ≤ 10/9*top x*(bot x - -(5/9)*(x*top x)) := by
      obtain ⟨s, s0, rfl⟩ := from_low lo
      unfold top bot; rw [← sub_nonneg]; ring_nf; positivity
    have m : bot x*(1 + t/2) ≤ 10/9*top x*(1 - t/2) := by
      refine le_of_mul_le_mul_right ?_ Q0
      have e : t/2*bot x = -(5/9)*(x*top x) := by linear_combination tQ/2
      calc bot x*(1 + t/2)*bot x = bot x*(bot x + t/2*bot x) := by ring
        _ ≤ 10/9*top x*(bot x - t/2*bot x) := by rw [e]; exact key
        _ = _ := by ring
    have p := pade t0 t1
    rw [show 10/9*R = -t by rw [ht]; ring]
    refine le_of_mul_le_mul_right ?_ (show 0 < 1 + t/2 by linarith)
    calc _ ≤ _ := m
      _ ≤ 10/9*top x*(exp (-t)*(1 + t/2)) := by gcongr
      _ = _ := by ring

theorem ratio_low {x R : ℝ} (lo : -0.32 ≤ x) (hi : x ≤ 3) (hR : R*bot x = x*top x) :
    8/9*top x*exp (8/9*R) ≤ bot x := by
  have P0 : 0 < top x := lt_of_lt_of_le (by norm_num) (top_low lo)
  have Q0 : 0 < bot x := lt_of_lt_of_le (by norm_num) (bot_low lo)
  rcases le_total 0 x with x0 | x0
  · obtain ⟨y, hy⟩ : ∃ y, y = 8/9*R := ⟨_, rfl⟩
    have yQ : y*bot x = 8/9*(x*top x) := by rw [hy, ← hR]; ring
    have a1 := (powers x0 hi 1 0).1; have a2 := (powers x0 hi 2 0).1; have a3 := (powers x0 hi 3 0).1
    have a4 := (powers x0 hi 4 0).1; have a5 := (powers x0 hi 4 1).2; have a6 := (powers x0 hi 4 2).2
    have b3 := (powers x0 hi 1 2).2
    norm_num at a5 a6 b3
    have y0 : 0 ≤ y := by
      by_contra n
      have := mul_neg_of_neg_of_pos (not_le.mp n) Q0
      have := mul_nonneg x0 P0.le
      linarith
    have y1 : y ≤ 1 := by
      refine le_of_mul_le_mul_right ?_ Q0
      rw [yQ]
      unfold top bot
      nlinarith only [a1, a2, b3]
    have key : 8/9*top x*(bot x + 4/9*(x*top x)) ≤ bot x*(bot x - 4/9*(x*top x)) := by
      unfold top bot
      nlinarith only [a1, a2, a3, a4, a5, a6]
    have m : 8/9*top x*(1 + y/2) ≤ bot x*(1 - y/2) := by
      refine le_of_mul_le_mul_right ?_ Q0
      have e : y/2*bot x = 4/9*(x*top x) := by linear_combination yQ/2
      calc 8/9*top x*(1 + y/2)*bot x = 8/9*top x*(bot x + y/2*bot x) := by ring
        _ ≤ bot x*(bot x - y/2*bot x) := by rw [e]; exact key
        _ = _ := by ring
    have p := pade y0 y1
    rw [← hy]
    have one : exp y*exp (-y) = 1 := by rw [← exp_add]; simp
    have q : exp y*(1 - y/2) ≤ 1 + y/2 := by
      calc exp y*(1 - y/2) ≤ exp y*(exp (-y)*(1 + y/2)) := by gcongr
        _ = (exp y*exp (-y))*(1 + y/2) := by ring
        _ = _ := by rw [one, one_mul]
    refine le_of_mul_le_mul_right ?_ (show 0 < 1 - y/2 by linarith)
    calc 8/9*top x*exp y*(1 - y/2) = 8/9*top x*(exp y*(1 - y/2)) := by ring
      _ ≤ 8/9*top x*(1 + y/2) := by gcongr
      _ ≤ _ := m
  · obtain ⟨t, ht⟩ : ∃ t, t = -(8/9*R) := ⟨_, rfl⟩
    have tQ : t*bot x = -(8/9)*(x*top x) := by rw [ht, ← hR]; ring
    have t0 : 0 ≤ t := by
      by_contra n
      have := mul_neg_of_neg_of_pos (not_le.mp n) Q0
      have := mul_nonneg_of_nonpos_of_nonpos x0 (neg_nonpos.mpr P0.le)
      linarith
    have key : 8/9*top x*bot x ≤ bot x^2 + -(8/9)*(x*top x)*bot x + (-(8/9)*(x*top x))^2/2 := by
      obtain ⟨s, s0, rfl⟩ := from_low lo
      unfold top bot; rw [← sub_nonneg]; ring_nf; positivity
    have m : 8/9*top x ≤ bot x*(1 + t + t^2/2) := by
      refine le_of_mul_le_mul_right ?_ Q0
      calc _ ≤ _ := key
        _ = _ := by rw [← tQ]; ring
    have q := quadratic_le_exp_of_nonneg t0
    have one : exp (8/9*R)*exp t = 1 := by rw [← exp_add, ht]; simp
    calc 8/9*top x*exp (8/9*R) ≤ bot x*exp t*exp (8/9*R) := by
          exact mul_le_mul_of_nonneg_right (m.trans (mul_le_mul_of_nonneg_left q Q0.le)) (exp_pos _).le
      _ = bot x*(exp (8/9*R)*exp t) := by ring
      _ = _ := by rw [one, mul_one]

/-- **The rational guess is within a ninth.** -/
theorem ratio_near {x R w : ℝ} (lo : -0.32 ≤ x) (hi : x ≤ 3) (hR : R*bot x = x*top x) (hw : -1 ≤ w)
    (e : w*exp w = x) : |R - w| ≤ |R|/9 ∧ -0.5385 ≤ R ∧ R ≤ 1.15 := by
  have P0 : 0 < top x := lt_of_lt_of_le (by norm_num) (top_low lo)
  have Q0 : 0 < bot x := lt_of_lt_of_le (by norm_num) (bot_low lo)
  have h := ratio_high lo hi hR
  have l := ratio_low lo hi hR
  have R1 : -0.5385 ≤ R := by
    refine le_of_mul_le_mul_right ?_ Q0
    rw [hR]
    obtain ⟨s, s0, rfl⟩ := from_low lo
    unfold top bot; rw [← sub_nonneg]; ring_nf; positivity
  have im (c : ℝ) : back (c*R)*bot x = x*(c*top x*exp (c*R)) := by
    unfold back; linear_combination c*exp (c*R)*hR
  change back w = x at e
  rcases le_total 0 x with x0 | x0
  · have R0 : 0 ≤ R := by
      by_contra n
      have := mul_neg_of_neg_of_pos (not_le.mp n) Q0
      have := mul_nonneg x0 P0.le
      linarith
    have a : back (8/9*R) ≤ back w := by
      refine le_of_mul_le_mul_right ?_ Q0
      rw [im, e]; gcongr
    have b : back w ≤ back (10/9*R) := by
      refine le_of_mul_le_mul_right ?_ Q0
      rw [im, e]; gcongr
    have a := le_of_back hw a (by linarith)
    have b := le_of_back (by linarith) b hw
    refine ⟨?_, R1, ?_⟩
    · rw [abs_of_nonneg R0, abs_le]; constructor <;> linarith
    · refine le_of_mul_le_mul_right ?_ Q0
      rw [hR]
      have a2 := (powers x0 hi 2 0).1
      have a3 := (powers x0 hi 1 2).2
      norm_num at a3
      unfold top bot
      nlinarith only [x0, a2, a3]
  · have R0 : R ≤ 0 := by
      by_contra n
      have := mul_pos (not_le.mp n) Q0
      have := mul_nonneg_of_nonpos_of_nonpos x0 (neg_nonpos.mpr P0.le)
      linarith
    have a : back w ≤ back (8/9*R) := by
      refine le_of_mul_le_mul_right ?_ Q0
      rw [im, e]
      exact mul_le_mul_of_nonpos_left l x0
    have b : back (10/9*R) ≤ back w := by
      refine le_of_mul_le_mul_right ?_ Q0
      rw [im, e]
      exact mul_le_mul_of_nonpos_left h x0
    have a := le_of_back (by linarith) a hw
    have b := le_of_back hw b (by linarith)
    refine ⟨?_, R1, by linarith⟩
    rw [abs_of_nonpos R0, abs_le]; constructor <;> linarith

/-! ### The guess near the branch point, from `p` with `p^2/2` close to `1 + e*x`. -/

/-- `1 + e*x` as a function of `v = 1 + w` -/
theorem branch (v : ℝ) : 1 + exp 1*back (v-1) = 1 - (1-v)*exp v := by
  unfold back
  have : exp v = exp 1*exp (v-1) := by rw [← exp_add]; congr 1; ring
  rw [this]; ring

theorem branch_bounds {v : ℝ} (v0 : 0 ≤ v) (v1 : v ≤ 0.8) :
    v^2/2 + v^3/3 ≤ 1 - (1-v)*exp v ∧ 1 - (1-v)*exp v ≤ v^2/2 + v^3/3 + v^4/6 := by
  have b := abs_le.mp (exp_five (t := v) (by rw [abs_of_nonneg v0]; linarith))
  rw [abs_of_nonneg v0] at b
  have h4 : 0 ≤ v^4 := by positivity
  have h5 : 0 ≤ v^5 := by positivity
  have h6 : 0 ≤ v^6 := by positivity
  have g5 : v^5 ≤ 0.8*v^4 := by
    rw [pow_succ' v 4]; gcongr
  have p : 0 ≤ 1 - v := by linarith
  have a1 := mul_le_mul_of_nonneg_left (show exp v ≤ 1 + v + v^2/2 + v^3/6 + v^4/24 + v^5/100 by linarith) p
  have a2 := mul_le_mul_of_nonneg_left (show 1 + v + v^2/2 + v^3/6 + v^4/24 - v^5/100 ≤ exp v by linarith) p
  have e1 : (1-v)*(1 + v + v^2/2 + v^3/6 + v^4/24 + v^5/100) =
      1 - v^2/2 - v^3/3 - v^4/8 - (1/24-1/100)*v^5 - v^6/100 := by ring
  have e2 : (1-v)*(1 + v + v^2/2 + v^3/6 + v^4/24 - v^5/100) =
      1 - v^2/2 - v^3/3 - v^4/8 - (1/24+1/100)*v^5 + v^6/100 := by ring
  rw [e1] at a1
  rw [e2] at a2
  constructor <;> linarith

/-- The guess for `1 + W`. -/
noncomputable def series (p : ℝ) : ℝ := p*(1 + p*(-1/3 + 11/72*p))

theorem series_size {p : ℝ} (p0 : 0 < p) (p1 : p ≤ 0.52) :
    p*(1 - p/3) ≤ series p ∧ series p ≤ p*(1 - p/4) := by
  unfold series
  constructor
  · gcongr
    have : 0 ≤ p*p := by positivity
    linarith
  · gcongr
    have : p*p ≤ p*0.52 := by gcongr
    linarith

theorem edge_near {p w : ℝ} (p0 : 0 < p) (p1 : p ≤ 0.52) (hw : -1 ≤ w)
    (lo : 0.95*(p^2/2) ≤ 1 + exp 1*(w*exp w)) (hi : 1 + exp 1*(w*exp w) ≤ 1.02*(p^2/2)) :
    |series p - (1 + w)| ≤ series p/10 := by
  obtain ⟨s1, s2⟩ := series_size p0 p1
  have q0 : 0 < 1 - p/3 := by linarith
  have q1 : 0 < 1 - p/4 := by linarith
  have s0 : 0 < series p := lt_of_lt_of_le (by positivity) s1
  have sp : series p ≤ p := s2.trans (by nlinarith)
  change _ ≤ 1 + exp 1*back w at lo
  change 1 + exp 1*back w ≤ _ at hi
  have E : 0 < exp 1 := exp_pos 1
  generalize series p = S at *
  have pp : 0 < p^2 := by positivity
  -- The point below.
  have a : 0.9*S - 1 ≤ w := by
    refine le_of_back hw ?_ (by linarith)
    refine le_of_mul_le_mul_left ?_ E
    have b := (branch_bounds (v := 0.9*S) (by linarith) (by linarith)).2
    rw [← branch] at b
    have c : (0.9*S)^2/2 + (0.9*S)^3/3 + (0.9*S)^4/6 ≤ 0.95*(p^2/2) := by
      have l : 0.9*S ≤ 0.9*p := by linarith
      have q : (0.9*S)^2 ≤ (0.9*(p*(1 - p/4)))^2 := by gcongr
      have poly : (0.9*(1 - p/4))^2*(1/2 + 0.9*p/3 + (0.9*p)^2/6) ≤ 0.475 := by
        have h2 : p^2 ≤ 0.52*p := by rw [pow_two]; gcongr
        have h3 : 0 ≤ p^3 := by positivity
        have h4 : p^4 ≤ 0.52*p^3 := by rw [pow_succ' p 3]; gcongr
        nlinarith only [p0, p1, h2, h3, h4]
      calc _ = (0.9*S)^2*(1/2 + 0.9*S/3 + (0.9*S)^2/6) := by ring
        _ ≤ (0.9*(p*(1 - p/4)))^2*(1/2 + 0.9*p/3 + (0.9*p)^2/6) := by gcongr
        _ = p^2*((0.9*(1 - p/4))^2*(1/2 + 0.9*p/3 + (0.9*p)^2/6)) := by ring
        _ ≤ p^2*0.475 := by gcongr
        _ = _ := by ring
    linarith
  -- The point above.
  have b : w ≤ 1.1*S - 1 := by
    refine le_of_back (by linarith) ?_ hw
    refine le_of_mul_le_mul_left ?_ E
    have b := (branch_bounds (v := 1.1*S) (by linarith) (by linarith)).1
    rw [← branch] at b
    have c : 1.02*(p^2/2) ≤ (1.1*S)^2/2 + (1.1*S)^3/3 := by
      have q : (1.1*(p*(1 - p/3)))^2 ≤ (1.1*S)^2 := by gcongr
      have poly : 0.51 ≤ (1.1*(1 - p/3))^2*(1/2 + 1.1*(p*(1 - p/3))/3) := by
        have h1 : 1 - 2/3*p ≤ (1 - p/3)^2 := by nlinarith
        have h2 : 1/2 + 0.3*p ≤ 1/2 + 1.1*(p*(1 - p/3))/3 := by nlinarith
        have h3 : 0 ≤ 1 - 2/3*p := by linarith
        calc (0.51:ℝ) ≤ 1.21*((1 - 2/3*p)*(1/2 + 0.3*p)) := by nlinarith
          _ ≤ 1.21*((1 - p/3)^2*(1/2 + 1.1*(p*(1 - p/3))/3)) := by gcongr
          _ = _ := by ring
      calc 1.02*(p^2/2) = p^2*0.51 := by ring
        _ ≤ p^2*((1.1*(1 - p/3))^2*(1/2 + 1.1*(p*(1 - p/3))/3)) := by gcongr
        _ = (1.1*(p*(1 - p/3)))^2*(1/2 + 1.1*(p*(1 - p/3))/3) := by ring
        _ ≤ (1.1*S)^2*(1/2 + 1.1*S/3) := by gcongr
        _ = _ := by ring
    linarith
  rw [abs_le]; constructor <;> linarith

/-! ### The guess from logarithms, for `x = e^A` with `A ≥ 1.09`. -/

theorem log_small {A : ℝ} (h : 1 ≤ A) : 0 ≤ log A ∧ log A ≤ A - 1 ∧ log A ≤ 0.368*A ∧ log A ≤ A/2 - 0.3068 := by
  have A0 : 0 < A := by linarith
  refine ⟨log_nonneg h, log_le_sub_one_of_pos A0, ?_, ?_⟩
  · have e := exp_one_gt_d9
    have E : 0 < exp 1 := exp_pos 1
    have a := log_le_sub_one_of_pos (show 0 < A/exp 1 by positivity)
    rw [log_div A0.ne' E.ne', log_exp] at a
    have b : A/exp 1 ≤ 0.368*A := by
      rw [div_le_iff₀ E]
      nlinarith
    linarith
  · have a := log_le_sub_one_of_pos (show 0 < A/2 by positivity)
    rw [log_div A0.ne' two_ne_zero] at a
    have := log_two_lt_d9
    linarith

theorem far_near {A w : ℝ} (hA : 1.09 ≤ A) (hw : -1 ≤ w) (e : w*exp w = exp A) :
    |(A - log A + log A/A) - w| ≤ 0.13 ∧ 1.08 ≤ A - log A + log A/A := by
  have A0 : 0 < A := by linarith
  obtain ⟨l0, l1, l2, l3⟩ := log_small (show 1 ≤ A by linarith)
  have eA : exp (log A) = A := exp_log A0
  generalize log A = l at *
  obtain ⟨q, hq⟩ : ∃ q, q = l/A := ⟨_, rfl⟩
  have ql : q*A = l := by rw [hq]; field_simp
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have q1 : q ≤ 0.368 := by rw [hq, div_le_iff₀ A0]; exact l2
  have q2 : q ≤ 0.13*(1+A) := by
    refine le_of_mul_le_mul_right ?_ A0
    rw [ql]; nlinarith [sq_nonneg (A - 1.42)]
  have low : 1.08 ≤ A - l + q := by
    have : q*A ≤ A - 1 := by rw [ql]; exact l1
    have t : (1.08:ℝ)*A ≤ (A - q*A + q)*A := by
      have := mul_nonneg (show 0 ≤ A - 1 by linarith) (show 0 ≤ A - 1 - q*A by linarith)
      linarith
    rw [← ql]
    exact le_of_mul_le_mul_right t A0
  rw [← hq]
  -- `back` near the guess, divided by `e^A/A`.
  have im (d : ℝ) : back (A - l + q + d)*A = (A - l + q + d)*exp (q + d)*exp A := by
    unfold back
    have : exp (A - l + q + d)*exp l = exp (q+d)*exp A := by rw [← exp_add, ← exp_add]; congr 1; ring
    rw [eA] at this
    linear_combination (A - l + q + d)*this
  change back w = exp A at e
  have E := exp_pos A
  have hi : w ≤ A - l + q + 0.13 := by
    refine le_of_back (by linarith) ?_ hw
    refine le_of_mul_le_mul_right ?_ A0
    rw [im, e, mul_comm (exp A)]
    gcongr
    have x := quadratic_le_exp_of_nonneg (show 0 ≤ q + 0.13 by linarith)
    have g0 : 0 ≤ A - l + q + 0.13 := by linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left x g0)
    have f : 1 ≤ (1-q)*(1 + (q+0.13) + (q+0.13)^2/2) := by
      have h2 : q^2 ≤ 0.368*q := by rw [pow_two]; gcongr
      have h3 : q^3 ≤ 0.368*q^2 := by rw [pow_succ' q 2]; gcongr
      nlinarith only [q0, q1, h2, h3]
    have f' := mul_le_mul_of_nonneg_left f A0.le
    have p : 0 ≤ (q+0.13)*(1 + (q+0.13) + (q+0.13)^2/2) := by positivity
    rw [← ql]
    linarith
  have lo : A - l + q + -0.13 ≤ w := by
    refine le_of_back hw ?_ (by linarith)
    refine le_of_mul_le_mul_right ?_ A0
    rw [im, e, mul_comm (exp A)]
    gcongr
    -- `e^(-r) ≥ 1 - r`
    have x := add_one_le_exp (-(q + -0.13))
    have one : exp (q + -0.13)*exp (-(q + -0.13)) = 1 := by rw [← exp_add]; simp
    have g : A - l + q + -0.13 ≤ A*exp (-(q + -0.13)) := by
      have := mul_le_mul_of_nonneg_left x A0.le
      rw [← ql]; linarith
    calc _ ≤ A*exp (-(q + -0.13))*exp (q + -0.13) := by gcongr
      _ = A*(exp (q + -0.13)*exp (-(q + -0.13))) := by ring
      _ = A := by rw [one, mul_one]
  refine ⟨?_, low⟩
  rw [abs_le]; constructor <;> linarith

end AsIfReal.LambertW
