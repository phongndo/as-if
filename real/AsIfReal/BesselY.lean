import AsIfReal.BesselJ
import AsIfReal.BesselYConst
import Mathlib.NumberTheory.Harmonic.Defs

/-!
The Bessel functions of the second kind of integer order on the positive real numbers: the definition by the series with the
logarithm, and the differential equations of the orders 0 and 1. Nothing here depends on the C code.
-/

namespace AsIfReal
open Real Set Finset

/-- The Bessel function of the second kind of integer order `n` for `x > 0`. This is DLMF 10.8.1,
`Y_n x = 2/π*ln (x/2)*J_n x - (x/2)^(-n)/π*Σ_(k<n) (n-k-1)!/k!*(x²/4)^k - (x/2)^n/π*Σ_k (ψ(k+1)+ψ(n+k+1))*(-x²/4)^k/(k!*(n+k)!)`,
with `ψ(m+1) = H_m - γ`, where `H_m` is the harmonic number and `γ` is Euler's constant. -/
noncomputable def besselY (n : ℕ) (x : ℝ) : ℝ :=
  2/π*(log (x/2) + eulerMascheroniConstant)*besselJ n x - 1/π*((x/2)^n)⁻¹*∑ k ∈ range n, (n-k-1).factorial/k.factorial*(x^2/4)^k -
    1/π*∑' k : ℕ, (-1)^k*(harmonic k + harmonic (k+n))*(x/2)^(2*k+n)/(k.factorial*(k+n).factorial)

namespace BesselY
open BesselI (F fact_pos)

set_option maxRecDepth 10000

/-! ### Power series with the weights `1/k!^2` -/

/-- `Σ c_k*z^k/k!^2`. -/
noncomputable def S (c : ℕ → ℝ) (z : ℝ) : ℝ := ∑' k : ℕ, c k*z^k/(k.factorial*k.factorial)

theorem S_term {c : ℕ → ℝ} {C : ℝ} (hc : ∀ k, |c k| ≤ C*k.factorial) (z : ℝ) (k : ℕ) :
    ‖c k*z^k/(k.factorial*k.factorial)‖ ≤ C*(|z|^k/k.factorial) := by
  have h := fact_pos k
  rw [norm_div, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  calc |c k| * |z|^k ≤ C*k.factorial * |z|^k := by gcongr; exact hc k
    _ = _ := by field_simp

theorem S_summable {c : ℕ → ℝ} {C : ℝ} (hc : ∀ k, |c k| ≤ C*k.factorial) (z : ℝ) :
    Summable fun k : ℕ => c k*z^k/(k.factorial*k.factorial) :=
  .of_norm_bounded ((Real.summable_pow_div_factorial |z|).mul_left C) (S_term hc z)

theorem S_deriv {c : ℕ → ℝ} {C : ℝ} (hc : ∀ k, |c k| ≤ C*k.factorial) (z : ℝ) :
    HasDerivAt (S c) (∑' k : ℕ, c k*(k*z^(k-1))/(k.factorial*k.factorial)) z := by
  have hu : Summable fun k : ℕ => C*((k:ℝ)*(|z|+1)^(k-1)/k.factorial) := by
    refine Summable.mul_left C ?_
    rw [← summable_nat_add_iff 1]
    refine (Real.summable_pow_div_factorial (|z|+1)).congr fun k => ?_
    have h1 := (fact_pos k).ne'
    have h3 : ((k:ℝ)+1) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.add_sub_cancel]; push_cast; field_simp
  refine hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0:ℝ) (|z|+1))
    (g := fun (k : ℕ) (y : ℝ) => c k*y^k/(k.factorial*k.factorial))
    (g' := fun (k : ℕ) (y : ℝ) => c k*(k*y^(k-1))/(k.factorial*k.factorial)) hu Metric.isOpen_ball
    (convex_ball _ _).isPreconnected (fun k y _ => ((hasDerivAt_pow k y).const_mul (c k)).div_const _) (fun k y hy => ?_)
    (y₀ := z) (y := z) (by simp) (S_summable hc z) (by simp)
  have h1 := fact_pos k
  have hy' : |y| ≤ |z|+1 := by simpa using (Metric.mem_ball.mp hy).le
  rw [norm_div, norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show (0:ℝ) ≤ (k:ℝ) from Nat.cast_nonneg k),
    Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  calc |c k| * (k*|y|^(k-1)) ≤ C*k.factorial*(k*(|z|+1)^(k-1)) := by gcongr; exacts [(abs_nonneg _).trans (hc k), hc k]
    _ = _ := by field_simp

/-- `z*(d/dz)` multiplies the coefficients by `k`. -/
theorem mul_deriv (c : ℕ → ℝ) (z : ℝ) : z*∑' k : ℕ, c k*(k*z^(k-1))/(k.factorial*k.factorial) = S (fun k => k*c k) z := by
  unfold S
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rcases k with _ | k
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]; ring

/-- `z` times the series shifts the coefficients. -/
theorem S_shift {c : ℕ → ℝ} {C : ℝ} (hc : ∀ k : ℕ, |(k:ℝ)^2*c (k-1)| ≤ C*k.factorial) (z : ℝ) : z*S c z = S (fun k => (k:ℝ)^2*c (k-1)) z := by
  unfold S
  rw [(S_summable hc z).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div, zero_add]
  refine tsum_congr fun k => ?_
  have h1 := (fact_pos k).ne'
  have h3 : ((k:ℝ)+1) ≠ 0 := by positivity
  rw [Nat.add_sub_cancel, Nat.factorial_succ, pow_succ]; push_cast; field_simp; ring

theorem S_add {a b : ℕ → ℝ} {A B : ℝ} (ha : ∀ k, |a k| ≤ A*k.factorial) (hb : ∀ k, |b k| ≤ B*k.factorial) (z : ℝ) :
    S (fun k => a k + b k) z = S a z + S b z := by
  unfold S
  rw [← (S_summable ha z).tsum_add (S_summable hb z)]
  exact tsum_congr fun k => by ring

/-- The first `N` terms. -/
theorem S_near {c : ℕ → ℝ} {C : ℝ} (hc : ∀ k, |c k| ≤ C*k.factorial) {N : ℕ} {z : ℝ} (h : 2*|z| ≤ N+1) :
    |S c z - ∑ k ∈ Finset.range N, c k*z^k/(k.factorial*k.factorial)| ≤ 2*(C*(|z|^N/N.factorial)) := by
  have hN := fact_pos N
  have C0 : 0 ≤ C := by have := (abs_nonneg _).trans (hc 0); simpa using this
  have step : ∀ j : ℕ, |z|^(j+N)/(j+N).factorial ≤ |z|^N/N.factorial*(1/2)^j := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := fact_pos (j+N)
      have e : |z|^(j+1+N)/(j+1+N).factorial = |z|^(j+N)/(j+N).factorial*(|z|/(j+N+1)) := by
        rw [show j+1+N = j+N+1 by omega, Nat.factorial_succ (j+N), pow_succ]
        push_cast
        have h3 : ((j:ℝ)+N+1) ≠ 0 := by positivity
        field_simp
      have q : |z|/((j:ℝ)+N+1) ≤ 1/2 := by
        rw [div_le_iff₀ (by positivity)]
        have : (0:ℝ) ≤ j := Nat.cast_nonneg j
        linarith
      rw [e, pow_succ, ← mul_assoc]
      exact mul_le_mul ih q (by positivity) (by positivity)
  unfold S
  rw [← (S_summable hc z).sum_add_tsum_nat_add N, add_sub_cancel_left, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (by rw [mul_comm]; exact hasSum_geometric_two.mul_left (C*(|z|^N/N.factorial))) fun j => ?_
  refine (S_term hc z (j+N)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (step j) C0

/-! ### The harmonic weights -/

/-- The harmonic number. -/
noncomputable def H (k : ℕ) : ℝ := (harmonic k : ℝ)

theorem H_succ (k : ℕ) : H (k+1) = H k + 1/(k+1) := by
  unfold H; rw [harmonic_succ]; push_cast; rw [one_div]

theorem H_zero : H 0 = 0 := by unfold H; simp

theorem H_bounds (k : ℕ) : 0 ≤ H k ∧ H k ≤ k := by
  induction k with
  | zero => simp [H_zero]
  | succ k ih =>
    rw [H_succ]
    have : (1:ℝ)/(k+1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    have : (0:ℝ) ≤ 1/((k:ℝ)+1) := by positivity
    push_cast
    constructor <;> linarith [ih.1, ih.2]

theorem cube_le (k : ℕ) : (k:ℝ)^3 ≤ 5*k.factorial ∧ (k:ℝ)^2 ≤ 2*k.factorial ∧ (k:ℝ) ≤ k.factorial := by
  have h : ∀ k : ℕ, k^3 ≤ 5*k.factorial ∧ k^2 ≤ 2*k.factorial ∧ k ≤ k.factorial := by
    intro k
    refine ⟨?_, ?_, Nat.self_le_factorial k⟩
    · by_cases c : k < 6
      · interval_cases k <;> decide
      · induction k, (Nat.le_of_not_lt c) using Nat.le_induction with
        | base => decide
        | succ m hm ih =>
          have := ih (by omega)
          rw [Nat.factorial_succ]
          have : (m+1)^3 ≤ (m+1)*m^3 := by nlinarith [Nat.mul_le_mul hm hm, Nat.mul_le_mul (Nat.mul_le_mul hm hm) hm]
          nlinarith
    · by_cases c : k < 4
      · interval_cases k <;> decide
      · induction k, (Nat.le_of_not_lt c) using Nat.le_induction with
        | base => decide
        | succ m hm ih =>
          have := ih (by omega)
          rw [Nat.factorial_succ]
          have : (m+1)^2 ≤ (m+1)*m^2 := by nlinarith [Nat.mul_le_mul hm hm]
          nlinarith
  obtain ⟨a, b, c⟩ := h k
  exact ⟨by exact_mod_cast a, by exact_mod_cast b, by exact_mod_cast c⟩

/-- The coefficients of `Y_0` and of `x*Y_1`. -/
noncomputable def c0 (k : ℕ) : ℝ := 2*H k
noncomputable def c1 (k : ℕ) : ℝ := 2*k*H k - if k = 0 then 0 else 1

theorem c0_le (k : ℕ) : |c0 k| ≤ 2*k.factorial := by
  obtain ⟨a, b⟩ := H_bounds k
  have := (cube_le k).2.2
  unfold c0; rw [abs_of_nonneg (by linarith)]; linarith

theorem c1_le (k : ℕ) : |c1 k| ≤ 5*k.factorial := by
  obtain ⟨a, b⟩ := H_bounds k
  have h2 := (cube_le k).2.1
  have h1 : (1:ℝ) ≤ k.factorial := BesselI.one_le_fact k
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have e : (0:ℝ) ≤ (if k = 0 then 0 else 1) ∧ (if k = 0 then (0:ℝ) else 1) ≤ 1 := by split <;> norm_num
  have p1 : 0 ≤ 2*(k:ℝ)*H k := by positivity
  have p2 : 2*(k:ℝ)*H k ≤ 2*k^2 := by nlinarith
  unfold c1; rw [abs_le]; constructor <;> linarith [e.1, e.2]

theorem F0_eq : F 0 = S fun _ => 1 := by
  funext z; unfold F S; exact tsum_congr fun k => by rw [Nat.add_zero, one_mul]

theorem one_le : ∀ k : ℕ, |(1:ℝ)| ≤ 1*k.factorial := fun k => by rw [abs_one, one_mul]; exact BesselI.one_le_fact k

/-- `z*F_1` has the coefficients `k`. -/
theorem F1_eq (z : ℝ) : z*F 1 z = S (fun k => (k:ℝ)) z := by
  have s : Summable fun k : ℕ => (k:ℝ)*z^k/(k.factorial*k.factorial) :=
    S_summable (C := 1) (fun k => by rw [abs_of_nonneg (Nat.cast_nonneg k), one_mul]; exact (cube_le k).2.2) z
  unfold F S
  rw [s.tsum_eq_zero_add, ← tsum_mul_left]
  simp only [Nat.cast_zero, zero_mul, zero_div, zero_add]
  refine tsum_congr fun k => ?_
  have h1 := (fact_pos k).ne'
  have h3 : ((k:ℝ)+1) ≠ 0 := by positivity
  rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp

/-- `z*(S c0)' = S c1 + F_0 - 1`. -/
theorem c0_deriv (z : ℝ) : z*∑' k : ℕ, c0 k*(k*z^(k-1))/(k.factorial*k.factorial) = S c1 z + F 0 z - 1 := by
  have b (k : ℕ) : |if k = 0 then (0:ℝ) else 1| ≤ 1*k.factorial := by
    have := BesselI.one_le_fact k
    split <;> simp [this]
  have e : S (fun k => k*c0 k) z = S c1 z + S (fun k => if k = 0 then (0:ℝ) else 1) z := by
    rw [← S_add c1_le b]
    unfold S; exact tsum_congr fun k => by unfold c0 c1; ring
  have s : S (fun k => if k = 0 then (0:ℝ) else 1) z = F 0 z - 1 := by
    rw [F0_eq]
    unfold S
    rw [(S_summable b z).tsum_eq_zero_add, (S_summable one_le z).tsum_eq_zero_add]
    simp
  rw [mul_deriv, e, s]; ring

/-- `(S c1)' = S c0 + F_1`. -/
theorem c1_deriv {z : ℝ} (hz : z ≠ 0) : ∑' k : ℕ, c1 k*(k*z^(k-1))/(k.factorial*k.factorial) = S c0 z + F 1 z := by
  have b1 (k : ℕ) : |(k:ℝ)^2*c0 (k-1)| ≤ 10*k.factorial := by
    obtain ⟨a, b⟩ := H_bounds (k-1)
    have h3 := (cube_le k).1
    have le : ((k-1 : ℕ):ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
    unfold c0
    rw [abs_of_nonneg (by positivity)]
    calc (k:ℝ)^2*(2*H (k-1)) ≤ k^2*(2*k) := by gcongr; linarith
      _ ≤ _ := by nlinarith
  have b2 (k : ℕ) : |(k:ℝ)| ≤ 1*k.factorial := by rw [abs_of_nonneg (Nat.cast_nonneg k), one_mul]; exact (cube_le k).2.2
  refine mul_left_cancel₀ hz ?_
  rw [mul_deriv, mul_add, S_shift b1, F1_eq, ← S_add b1 b2]
  unfold S
  refine tsum_congr fun k => ?_
  congr 2
  rcases k with _ | k
  · simp [c1, c0, H_zero]
  · have h3 : ((k:ℝ)+1) ≠ 0 := by positivity
    unfold c0 c1
    beta_reduce
    rw [Nat.add_sub_cancel, H_succ, ite_eq_right (Nat.succ_ne_zero k)]
    push_cast; field_simp; ring

/-! ### The orders 0 and 1 -/

theorem Y0_eq (x : ℝ) : besselY 0 x = 2/π*(log (x/2) + eulerMascheroniConstant)*besselJ 0 x - 1/π*S c0 (-(x^2/4)) := by
  unfold besselY S
  rw [Finset.sum_range_zero, mul_zero, sub_zero]
  congr 2
  refine tsum_congr fun k => ?_
  unfold c0 H
  rw [Nat.add_zero, Nat.add_zero, show -(x^2/4) = (-1)*(x/2)^2 by ring, mul_pow, ← pow_mul]; ring

theorem Y1_eq {x : ℝ} (hx : 0 < x) : besselY 1 x =
    2/π*(log (x/2) + eulerMascheroniConstant)*besselJ 1 x - 2/π/x + 2/π/x*S c1 (-(x^2/4)) := by
  have h : ∑' k : ℕ, (-1)^k*((harmonic k : ℝ) + (harmonic (k+1) : ℝ))*(x/2)^(2*k+1)/(k.factorial*(k+1).factorial) = -(2/x)*S c1 (-(x^2/4)) := by
    unfold S
    rw [(S_summable c1_le _).tsum_eq_zero_add]
    have z : c1 0 = 0 := by simp [c1]
    rw [z, zero_mul, zero_div, zero_add, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have h1 := (fact_pos k).ne'
    have h3 : ((k:ℝ)+1) ≠ 0 := by positivity
    have e : (harmonic (k+1) : ℝ) = (harmonic k : ℝ) + 1/(k+1) := H_succ k
    unfold c1
    rw [ite_eq_right (Nat.succ_ne_zero k), H_succ, e, Nat.factorial_succ, show -(x^2/4) = (-1)*(x/2)^2 by ring, mul_pow, ← pow_mul,
      show 2*(k+1) = 2*k+1+1 by ring, pow_succ (x/2) (2*k+1), pow_succ (-1:ℝ) k]
    unfold H
    push_cast
    field_simp
    ring
  unfold besselY
  rw [h, Finset.sum_range_one]
  simp only [pow_one, pow_zero, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  field_simp
  ring

theorem quarter_deriv {c : ℕ → ℝ} {C : ℝ} (hc : ∀ k, |c k| ≤ C*k.factorial) (x : ℝ) : HasDerivAt (fun x : ℝ => S c (-(x^2/4)))
    ((∑' k : ℕ, c k*(k*(-(x^2/4))^(k-1))/(k.factorial*k.factorial))*(-(x/2))) x := by
  have h := (S_deriv hc (-(x^2/4))).comp x ((hasDerivAt_pow 2 x).div_const 4).neg
  exact h.congr_deriv (by push_cast; ring)

theorem log_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt (fun x : ℝ => log (x/2) + eulerMascheroniConstant) (1/x) x := by
  have h := (((hasDerivAt_id x).div_const 2).log (by simp only [id]; positivity)).add_const eulerMascheroniConstant
  exact h.congr_deriv (by simp only [id]; field_simp)

/-- `Y_0' = -Y_1`. -/
theorem hasDerivAt_Y0 {x : ℝ} (hx : 0 < x) : HasDerivAt (besselY 0) (-besselY 1 x) x := by
  rw [show besselY 0 = fun x => 2/π*(log (x/2) + eulerMascheroniConstant)*besselJ 0 x - 1/π*S c0 (-(x^2/4)) from funext Y0_eq]
  have h := (((log_deriv hx).const_mul (2/π)).mul (BesselJ.hasDerivAt_J0 x)).sub ((quarter_deriv c0_le x).const_mul (1/π))
  refine h.congr_deriv ?_
  have z : -(x^2/4) ≠ 0 := by have : 0 < x^2/4 := by positivity
                              linarith
  have d := c0_deriv (-(x^2/4))
  have J : F 0 (-(x^2/4)) = besselJ 0 x := by rw [BesselJ.besselJ_eq, pow_zero, one_mul]
  rw [J] at d
  rw [Y1_eq hx]
  generalize ∑' k : ℕ, c0 k*(k*(-(x^2/4))^(k-1))/(k.factorial*k.factorial) = D at *
  have D' : D = -(4/x^2)*(S c1 (-(x^2/4)) + besselJ 0 x - 1) := by rw [← d]; field_simp
  rw [D']
  field_simp
  ring

/-- `Y_1' = Y_0 - Y_1/x`. -/
theorem hasDerivAt_Y1 {x : ℝ} (hx : 0 < x) : HasDerivAt (besselY 1) (besselY 0 x - besselY 1 x/x) x := by
  have z : -(x^2/4) ≠ 0 := by have : 0 < x^2/4 := by positivity
                              linarith
  have di : HasDerivAt (fun x : ℝ => 2/π/x) (-(2/π/x^2)) x := by
    have := (hasDerivAt_inv hx.ne').const_mul (2/π)
    exact (this.congr_deriv (by ring)).congr_of_eventuallyEq (.of_forall fun y => by simp only [div_eq_mul_inv])
  have h := ((((log_deriv hx).const_mul (2/π)).mul (BesselJ.hasDerivAt_J1 hx.ne')).sub di).add (di.mul (quarter_deriv c1_le x))
  have h := h.congr_of_eventuallyEq (f₁ := besselY 1) (by
    filter_upwards [Ioi_mem_nhds hx] with y hy using Y1_eq hy)
  refine h.congr_deriv ?_
  rw [c1_deriv z, Y0_eq, Y1_eq hx]
  have J : F 1 (-(x^2/4)) = 2/x*besselJ 1 x := by rw [BesselJ.besselJ_eq, pow_one]; field_simp
  rw [J]
  field_simp
  ring

/-- `Y_0` and `Y_1` solve the Bessel equation of the orders 0 and 1. -/
theorem besselY_equation {x : ℝ} (hx : 0 < x) :
    x^2*deriv (deriv (besselY 0)) x + x*deriv (besselY 0) x + x^2*besselY 0 x = 0 ∧
    x^2*deriv (deriv (besselY 1)) x + x*deriv (besselY 1) x + (x^2-1)*besselY 1 x = 0 := by
  constructor
  · have e : deriv (besselY 0) =ᶠ[nhds x] fun y => -besselY 1 y := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using (hasDerivAt_Y0 hy).deriv
    rw [e.deriv_eq, (hasDerivAt_Y0 hx).deriv, (show deriv (fun y => -besselY 1 y) x = _ from (hasDerivAt_Y1 hx).neg.deriv)]
    field_simp; ring
  · have e : deriv (besselY 1) =ᶠ[nhds x] fun y => besselY 0 y - besselY 1 y/y := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using (hasDerivAt_Y1 hy).deriv
    have d := (hasDerivAt_Y0 hx).sub ((hasDerivAt_Y1 hx).div (hasDerivAt_id x) hx.ne')
    rw [e.deriv_eq, (hasDerivAt_Y1 hx).deriv, (show deriv (fun y => besselY 0 y - besselY 1 y/y) x = _ from d.deriv)]
    simp only [id]
    field_simp; ring

end BesselY
end AsIfReal
