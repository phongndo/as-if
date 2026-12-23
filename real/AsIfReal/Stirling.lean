import AsIfReal.Nearest
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
The digamma function, the logarithmic derivative of the real gamma function, and its derivative, the
trigamma function. The recurrences and the convexity of `log Γ` give the series of the trigamma
function, and telescoping sums enclose it between two partial sums of its Stirling series.
-/

namespace AsIfReal

/-- The logarithmic derivative of the gamma function. -/
noncomputable def digamma (x : ℝ) : ℝ := logDeriv Real.Gamma x

/-- The derivative of the digamma function. -/
noncomputable def trigamma (x : ℝ) : ℝ := deriv digamma x

namespace Stirling
open Real Filter Topology Set

variable {x y : ℝ}

theorem not_pole (h : 0 < x) (m : ℕ) : x ≠ -m := by
  have : (0:ℝ) ≤ m := Nat.cast_nonneg m
  intro e; linarith

theorem gamma_deriv (h : ∀ m : ℕ, x ≠ -m) : HasDerivAt Gamma (digamma x*Gamma x) x := by
  have g := Gamma_ne_zero h
  have e : digamma x*Gamma x = deriv Gamma x := by
    unfold digamma; rw [logDeriv_apply, div_mul_cancel₀ _ g]
  rw [e]
  exact (differentiableAt_Gamma h).hasDerivAt

theorem logGamma_deriv (h : 0 < x) : HasDerivAt (log ∘ Gamma) (digamma x) x := by
  have g := Gamma_pos_of_pos h
  have := (gamma_deriv (not_pole h)).log g.ne'
  rwa [mul_div_cancel_right₀ _ g.ne'] at this

theorem digamma_add_one (h : ∀ m : ℕ, x ≠ -m) : digamma (x+1) = digamma x + 1/x := by
  have x0 : x ≠ 0 := by simpa using h 0
  have h1 : ∀ m : ℕ, x+1 ≠ -m := fun m e => h (m+1) (by push_cast; linarith)
  have d1 : HasDerivAt (fun y => Gamma (y+1)) (digamma (x+1)*Gamma (x+1)) x := (gamma_deriv h1).comp_add_const x 1
  have d2 : HasDerivAt (fun y => y*Gamma y) (1*Gamma x + x*(digamma x*Gamma x)) x :=
    (hasDerivAt_id' x).mul (gamma_deriv h)
  have near : (fun y => Gamma (y+1)) =ᶠ[𝓝 x] fun y => y*Gamma y :=
    (eventually_ne_nhds x0).mono fun y hy => Gamma_add_one hy
  have u := d1.unique (d2.congr_of_eventuallyEq near)
  have g := Gamma_ne_zero h
  rw [Gamma_add_one x0] at u
  have : (digamma (x+1) - (digamma x + 1/x))*(x*Gamma x) = 0 := by field_simp; linarith
  rcases mul_eq_zero.mp this with z | z
  · linarith
  · exact absurd z (mul_ne_zero x0 g)

/-- The logarithm lies between two values of the digamma function. -/
theorem digamma_bounds (h : 0 < x) : log x - 1/x ≤ digamma x ∧ digamma x ≤ log x := by
  have h1 : 0 < x+1 := by linarith
  have s : slope (log ∘ Gamma) x (x+1) = log x := by
    rw [slope_def_field, Function.comp_apply, Function.comp_apply, Gamma_add_one h.ne',
      log_mul h.ne' (Gamma_pos_of_pos h).ne']
    ring
  have a := convexOn_log_Gamma.le_slope_of_hasDerivAt (mem_Ioi.mpr h) (mem_Ioi.mpr h1) (by linarith) (logGamma_deriv h)
  have b := convexOn_log_Gamma.slope_le_of_hasDerivAt (mem_Ioi.mpr h) (mem_Ioi.mpr h1) (by linarith) (logGamma_deriv h1)
  rw [s] at a b
  rw [digamma_add_one (not_pole h)] at b
  exact ⟨by linarith, a⟩

/-! Telescoping sums. -/

theorem tele_sum (h : ℝ → ℝ) (x : ℝ) (n : ℕ) :
    h x - h (x+n) = ∑ k ∈ Finset.range n, (h (x+k) - h (x+k+1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; push_cast; rw [← add_assoc]; ring

theorem tele_upper {f h : ℝ → ℝ} (f0 : ∀ y, 0 < y → 0 ≤ f y) (h0 : ∀ y, 0 < y → 0 ≤ h y)
    (step : ∀ y, 0 < y → f y ≤ h y - h (y+1)) (hx : 0 < x) :
    Summable (fun k : ℕ => f (x+k)) ∧ ∑' k : ℕ, f (x+k) ≤ h x := by
  have pos (k : ℕ) : 0 < x + k := by positivity
  have b (n : ℕ) : ∑ k ∈ Finset.range n, f (x+k) ≤ h x := by
    have := Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) => step (x+k) (pos k)
    rw [← tele_sum h] at this
    linarith [h0 _ (pos n)]
  exact ⟨summable_of_sum_range_le (fun k => f0 _ (pos k)) b, Real.tsum_le_of_sum_range_le (fun k => f0 _ (pos k)) b⟩

theorem tele_lower {f h : ℝ → ℝ} (lim : Tendsto (fun n : ℕ => h (x+n)) atTop (𝓝 0))
    (s : Summable fun k : ℕ => f (x+k)) (step : ∀ y, 0 < y → h y - h (y+1) ≤ f y) (hx : 0 < x) :
    h x ≤ ∑' k : ℕ, f (x+k) := by
  have b (n : ℕ) : h x - h (x+n) ≤ ∑ k ∈ Finset.range n, f (x+k) := by
    rw [tele_sum h]
    exact Finset.sum_le_sum fun k _ => step (x+k) (by positivity)
  have l : Tendsto (fun n : ℕ => h x - h (x+n)) atTop (𝓝 (h x - 0)) := tendsto_const_nhds.sub lim
  rw [sub_zero] at l
  exact le_of_tendsto_of_tendsto' l s.hasSum.tendsto_sum_nat b

theorem tele_above {f h : ℝ → ℝ} (lim : Tendsto (fun n : ℕ => h (x+n)) atTop (𝓝 0))
    (s : Summable fun k : ℕ => f (x+k)) (step : ∀ y, 0 < y → f y ≤ h y - h (y+1)) (hx : 0 < x) :
    ∑' k : ℕ, f (x+k) ≤ h x := by
  have := tele_lower (f := fun y => -f y) (h := fun y => -h y) (by simpa using lim.neg) s.neg
    (fun y hy => by have := step y hy; linarith) hx
  rw [tsum_neg] at this
  linarith

/-- A polynomial in `1/y` without a constant term vanishes at infinity. -/
theorem vanish {p : ℝ → ℝ} (c : Continuous p) (z : p 0 = 0) (x : ℝ) :
    Tendsto (fun n : ℕ => p (1/(x+n))) atTop (𝓝 0) := by
  have t : Tendsto (fun n : ℕ => 1/(x+(n:ℝ))) atTop (𝓝 0) := by
    simp only [one_div]
    exact (tendsto_atTop_add_const_left _ x tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have := (c.tendsto 0).comp t
  rwa [z] at this

/-! The Stirling series of the trigamma function in `w = 1/y`. -/

/-- The partial sum up to `B₁₄`. -/
noncomputable def tail (w : ℝ) : ℝ := w + w^2/2 + w^3/6 - w^5/30 + w^7/42 - w^9/30 + 5*w^11/66 - 691*w^13/2730 + 7*w^15/6

theorem tail_up {y : ℝ} (h : 0 < y) : 1/y^2 ≤ tail (1/y) - tail (1/(y+1)) := by
  have e : tail (1/y) - tail (1/(y+1)) - 1/y^2 =
      (35035 + 525525*y^1 + 3671074*y^2 + 15826910*y^3 + 47026945*y^4 + 101785775*y^5 + 165212684*y^6 + 203644532*y^7 + 190408205*y^8 + 132824835*y^9 + 66391754*y^10 + 21723702*y^11 + 3620617*y^12)/(30030*y^15*(y+1)^15) := by
    unfold tail; field_simp; ring
  have : 0 ≤ tail (1/y) - tail (1/(y+1)) - 1/y^2 := by rw [e]; positivity
  linarith

theorem tail_down {y : ℝ} (h : 0 < y) :
    (tail (1/y) - 3617/510*(1/y)^17) - (tail (1/(y+1)) - 3617/510*(1/(y+1))^17) ≤ 1/y^2 := by
  have e : 1/y^2 - ((tail (1/y) - 3617/510*(1/y)^17) - (tail (1/(y+1)) - 3617/510*(1/(y+1))^17)) =
      (3620617 + 61550489*y^1 + 491808317*y^2 + 2451894445*y^3 + 8536196757*y^4 + 22001570085*y^5 + 43408774729*y^6 + 66815427641*y^7 + 80948409227*y^8 + 77207652795*y^9 + 57444290215*y^10 + 32614897783*y^11 + 13522734303*y^12 + 3732423695*y^13 + 533203385*y^14)/(510510*y^17*(y+1)^17) := by
    unfold tail; field_simp; ring
  have : 0 ≤ 1/y^2 - ((tail (1/y) - 3617/510*(1/y)^17) - (tail (1/(y+1)) - 3617/510*(1/(y+1))^17)) := by
    rw [e]; positivity
  linarith

theorem crude_up {y : ℝ} (h : 0 < y) : 1/y^2 ≤ (1/y + 1/y^2) - (1/(y+1) + 1/(y+1)^2) := by
  have e : (1/y + 1/y^2) - (1/(y+1) + 1/(y+1)^2) - 1/y^2 = y/(y^2*(y+1)^2) := by field_simp; ring
  have : 0 ≤ (1/y + 1/y^2) - (1/(y+1) + 1/(y+1)^2) - 1/y^2 := by rw [e]; positivity
  linarith

theorem squares (h : 0 < x) : Summable (fun k : ℕ => 1/(x+k)^2) :=
  (tele_upper (f := fun y => 1/y^2) (h := fun y => 1/y + 1/y^2) (fun _ _ => by positivity)
    (fun _ _ => by positivity) (fun _ hy => crude_up hy) h).1

/-- The sum of the inverse squares, enclosed. -/
theorem squares_near (h : 0 < x) : |(∑' k : ℕ, 1/(x+k)^2) - tail (1/x)| ≤ 3617/510*(1/x)^17 := by
  have s := squares h
  have a := tele_above (f := fun y => 1/y^2) (h := fun y => tail (1/y))
    (vanish (by unfold tail; fun_prop) (by norm_num [tail]) x) s (fun _ hy => tail_up hy) h
  have b := tele_lower (f := fun y => 1/y^2) (h := fun y => tail (1/y) - 3617/510*(1/y)^17)
    (vanish (p := fun w => tail w - 3617/510*w^17) (by unfold tail; fun_prop) (by norm_num [tail]) x) s
    (fun _ hy => tail_down hy) h
  have p : 0 ≤ 3617/510*(1/x)^17 := by positivity
  rw [abs_le]
  constructor <;> linarith

/-! The series. -/

theorem digamma_add_nat (h : 0 < x) (n : ℕ) : digamma (x+n) = digamma x + ∑ k ∈ Finset.range n, 1/(x+k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, ← add_assoc, digamma_add_one (not_pole (by positivity)), ih]; ring

theorem digamma_gap (h : 0 < x) : Tendsto (fun n : ℕ => digamma (1+n) - digamma (x+n)) atTop (𝓝 0) := by
  have r (a : ℝ) : Tendsto (fun n : ℕ => 1/(a+n)) atTop (𝓝 0) := by
    simp only [one_div]
    exact (tendsto_atTop_add_const_left _ a tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have l (a : ℝ) (ha : 0 < a) : Tendsto (fun n : ℕ => digamma (a+n) - log (a+n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (r a)
    have b := digamma_bounds (show 0 < a+n by positivity)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [show 0 ≤ 1/(a+n) by positivity]
  have q : Tendsto (fun n : ℕ => log (1+n) - log (x+n)) atTop (𝓝 0) := by
    have t : Tendsto (fun n : ℕ => 1 + (1-x)*(1/(x+n))) atTop (𝓝 (1 + (1-x)*0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (r x))
    have t := (continuousAt_log (by norm_num : (1:ℝ) + (1-x)*0 ≠ 0)).tendsto.comp t
    rw [mul_zero, add_zero, log_one] at t
    refine t.congr fun n => ?_
    have p : 0 < x+n := by positivity
    rw [← log_div (by positivity) p.ne', Function.comp_apply]
    congr 1; field_simp; ring
  have s := ((l 1 one_pos).sub (l x h)).add q
  rw [sub_zero, add_zero] at s
  exact s.congr fun n => by ring

/-- **The derivative of the digamma function is the sum of the inverse squares.** -/
theorem digamma_deriv (h : 0 < x) : HasDerivAt digamma (∑' k : ℕ, 1/(x+k)^2) x := by
  obtain ⟨a, a0, ax, a1⟩ : ∃ a, 0 < a ∧ a < x ∧ a < 1 :=
    ⟨min x 1/2, by positivity, by linarith [min_le_left x 1, lt_min h one_pos], by linarith [min_le_right x 1]⟩
  have d (k : ℕ) (y : ℝ) (hy : y ∈ Ioi a) : HasDerivAt (fun y : ℝ => 1/(1+(k:ℝ)) - 1/(y+k)) (1/(y+k)^2) y := by
    have p : y + k ≠ 0 := by have := a0.trans (mem_Ioi.mp hy); positivity
    have i := ((hasDerivAt_id' y).add_const (k:ℝ)).inv p
    have i := i.const_sub (1/(1+(k:ℝ)))
    simp only [one_div] at i ⊢
    convert i using 1
    field_simp
  have b (k : ℕ) (y : ℝ) (hy : y ∈ Ioi a) : ‖1/(y+k)^2‖ ≤ 1/(a+k)^2 := by
    have ya := mem_Ioi.mp hy
    have : 0 < y := a0.trans ya
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr
  have z : Summable fun k : ℕ => (fun y : ℝ => 1/(1+(k:ℝ)) - 1/(y+k)) 1 := by
    simp
  have D := hasDerivAt_tsum_of_isPreconnected (squares a0) isOpen_Ioi isPreconnected_Ioi d b (mem_Ioi.mpr a1) z (mem_Ioi.mpr ax)
  -- The sum is a difference of two values.
  have val : ∀ y ∈ Ioi a, ∑' k : ℕ, (1/(1+(k:ℝ)) - 1/(y+k)) = digamma y - digamma 1 := by
    intro y hy
    have y0 := a0.trans (mem_Ioi.mp hy)
    have S := summable_of_summable_hasDerivAt_of_isPreconnected (squares a0) isOpen_Ioi isPreconnected_Ioi d b
      (mem_Ioi.mpr a1) z hy
    refine tendsto_nhds_unique S.hasSum.tendsto_sum_nat ?_
    have g := (digamma_gap y0).add_const (digamma y - digamma 1)
    rw [zero_add] at g
    refine g.congr fun n => ?_
    rw [Finset.sum_sub_distrib, digamma_add_nat one_pos, digamma_add_nat y0]; ring
  have D := (D.congr_of_eventuallyEq (f₁ := fun y => digamma y - digamma 1)
    (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (mem_Ioi.mpr ax)) fun y hy => (val y hy).symm)).add_const (digamma 1)
  simpa using D

theorem trigamma_sum (h : 0 < x) : trigamma x = ∑' k : ℕ, 1/(x+k)^2 := (digamma_deriv h).deriv

theorem trigamma_near (h : 0 < x) : |trigamma x - tail (1/x)| ≤ 3617/510*(1/x)^17 := by
  rw [trigamma_sum h]; exact squares_near h

theorem trigamma_add_one (h : 0 < x) : trigamma x = 1/x^2 + trigamma (x+1) := by
  rw [trigamma_sum h, trigamma_sum (by linarith), (squares h).tsum_eq_zero_add]
  simp only [Nat.cast_zero, add_zero, Nat.cast_succ]
  congr 2; funext k; ring_nf

theorem trigamma_anti (h : 0 < x) (hy : x ≤ y) : trigamma y ≤ trigamma x := by
  rw [trigamma_sum h, trigamma_sum (h.trans_le hy)]
  refine (squares (h.trans_le hy)).tsum_le_tsum (fun k => ?_) (squares h)
  gcongr

theorem trigamma_pos (h : 0 < x) : 1/x^2 ≤ trigamma x := by
  rw [trigamma_sum h]
  have := (squares h).le_tsum 0 fun k _ => by positivity
  simpa using this

/-- `ζ(2)`. -/
theorem trigamma_one : trigamma 1 = π^2/6 := by
  rw [trigamma_sum one_pos]
  have h := hasSum_zeta_two
  have := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.sum_range_one, Nat.cast_zero, Nat.cast_add, Nat.cast_one] at this
  rw [show π^2/6 = π^2/6 - 1/(0:ℝ)^2 by simp, ← this.tsum_eq]
  congr 1; funext k; rw [add_comm]

/-! The reflection formula. -/

theorem sin_ne {x : ℝ} (h : ∀ n : ℤ, x ≠ n) : sin (π*x) ≠ 0 := by
  intro z
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.mp z
  exact h n (mul_left_cancel₀ pi_ne_zero (by rw [← hn]; ring))

theorem digamma_reflect (h : ∀ n : ℤ, x ≠ n) : digamma x = digamma (1-x) - π*(cos (π*x)/sin (π*x)) := by
  have p1 (m : ℕ) : x ≠ -m := by have := h (-m); push_cast at this; exact this
  have p2 (m : ℕ) : 1-x ≠ -m := fun e => h (1+m) (by push_cast; linarith)
  have s := sin_ne h
  have d1 : HasDerivAt (fun y => Gamma (1-y)) (-(digamma (1-x)*Gamma (1-x))) x := (gamma_deriv p2).comp_const_sub 1 x
  have d := (gamma_deriv p1).mul d1
  have e : (fun y => Gamma y*Gamma (1-y)) = fun y => π*(sin (π*y))⁻¹ := by
    funext y; rw [Gamma_mul_Gamma_one_sub, div_eq_mul_inv]
  have t := ((((hasDerivAt_id' x).const_mul π).sin).inv s).const_mul π
  have u := (show HasDerivAt (fun y => Gamma y*Gamma (1-y)) _ x from d).unique (by rw [e]; exact t)
  have g := Gamma_mul_Gamma_one_sub x
  have g1 := Gamma_ne_zero p1
  have g2 := Gamma_ne_zero p2
  have key : (digamma x - digamma (1-x))*(Gamma x*Gamma (1-x)) = -(π*(cos (π*x)/sin (π*x)))*(Gamma x*Gamma (1-x)) := by
    calc _ = digamma x*Gamma x*Gamma (1-x) + Gamma x*(-(digamma (1-x)*Gamma (1-x))) := by ring
      _ = _ := by rw [u, g]; field_simp
  have := mul_right_cancel₀ (mul_ne_zero g1 g2) key
  linarith

theorem digamma_deriv_reflect (h : ∀ n : ℤ, x ≠ n) (h1 : x < 1) :
    HasDerivAt digamma (π^2/(sin (π*x))^2 - trigamma (1-x)) x := by
  have s := sin_ne h
  have x1 : 0 < 1-x := by linarith
  have d1 : HasDerivAt (fun y => digamma (1-y)) (-trigamma (1-x)) x := by
    rw [trigamma_sum x1]; exact (digamma_deriv x1).comp_const_sub 1 x
  have a := (hasDerivAt_id' x).const_mul π
  have d := d1.sub ((a.cos.div a.sin s).const_mul π)
  have o : {y : ℝ | ∀ n : ℤ, y ≠ n} ∈ 𝓝 x := by
    have c : IsClosed (range ((↑) : ℤ → ℝ)) := Int.isClosedEmbedding_coe_real.isClosed_range
    refine Filter.mem_of_superset (c.isOpen_compl.mem_nhds fun ⟨n, e⟩ => h n e.symm) fun y hy n e => hy ⟨n, e.symm⟩
  have d := d.congr_of_eventuallyEq (f₁ := digamma) (Filter.eventually_of_mem o fun y hy => digamma_reflect hy)
  convert d using 1
  have := sin_sq_add_cos_sq (π*x)
  rw [show -sin (π*x)*(π*1)*sin (π*x) - cos (π*x)*(cos (π*x)*(π*1)) = -π by linear_combination (-π)*this]
  ring

/-- **The reflection formula of the trigamma function.** -/
theorem trigamma_reflect (h : ∀ n : ℤ, x ≠ n) (h1 : x < 1) :
    trigamma x = π^2/(sin (π*x))^2 - trigamma (1-x) := (digamma_deriv_reflect h h1).deriv

/-- The recurrence on the other side of the pole at 0. -/
theorem trigamma_low (lo : -1 < x) (hi : x < 0) : trigamma x = 1/x^2 + trigamma (1+x) := by
  have p (y : ℝ) (a : -1 < y) (b : y < 0) (m : ℕ) : y ≠ -m := by
    intro e
    rcases Nat.eq_zero_or_pos m with z | z
    · rw [z] at e; simp at e; linarith
    · have : (1:ℝ) ≤ m := by exact_mod_cast z
      linarith
  have x1 : 0 < x+1 := by linarith
  have d1 : HasDerivAt (fun y => digamma (y+1)) (trigamma (x+1)) x := by
    rw [trigamma_sum x1]; exact (digamma_deriv x1).comp_add_const x 1
  have d := d1.sub ((hasDerivAt_inv hi.ne))
  have d := d.congr_of_eventuallyEq (f₁ := digamma) (Filter.eventually_of_mem (Ioo_mem_nhds lo hi) fun y hy => by
    have := digamma_add_one (p y hy.1 hy.2)
    change digamma y = digamma (y+1) - y⁻¹
    rw [this, one_div]; ring)
  rw [trigamma, d.deriv, add_comm 1 x]
  rw [one_div]; ring

end Stirling
end AsIfReal
