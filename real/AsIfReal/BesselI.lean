import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
The modified Bessel functions of the first kind on real numbers: the power series, the differential
equation, and error bounds for approximate solutions of linear differential equations. Nothing here
depends on the C code, and the lemmas about `F`, `energy`, `system` and `Liouville` serve the other
Bessel functions too.
-/

namespace AsIfReal
open Real Set Filter Topology

/-- The modified Bessel function of the first kind of order `n`. -/
noncomputable def besselI (n : ℕ) (x : ℝ) : ℝ := ∑' k : ℕ, (x/2)^(2*k+n)/(k.factorial*(k+n).factorial)

namespace BesselI

/-! ### The power series -/

/-- `Σ z^k/(k!*(k+n)!)`. `I_n x` is `(x/2)^n*F n (x^2/4)`, and `J_n x` is `(x/2)^n*F n (-x^2/4)`. -/
noncomputable def F (n : ℕ) (z : ℝ) : ℝ := ∑' k : ℕ, z^k/(k.factorial*(k+n).factorial)

theorem fact_pos (n : ℕ) : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
theorem one_le_fact (n : ℕ) : (1:ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos

theorem term_le (n k : ℕ) (z : ℝ) : ‖z^k/(k.factorial*(k+n).factorial)‖ ≤ |z|^k/k.factorial := by
  have h1 := fact_pos k
  have h2 := fact_pos (k+n)
  rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left (by positivity) h1 (le_mul_of_one_le_right h1.le (one_le_fact _))

theorem summable (n : ℕ) (z : ℝ) : Summable fun k : ℕ => z^k/(k.factorial*(k+n).factorial) :=
  .of_norm_bounded (Real.summable_pow_div_factorial |z|) fun k => term_le n k z

theorem besselI_eq (n : ℕ) (x : ℝ) : besselI n x = (x/2)^n*F n (x^2/4) := by
  unfold besselI F
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [show x^2/4 = (x/2)^2 by ring, ← pow_mul, pow_add]; ring

theorem besselI_summable (n : ℕ) (x : ℝ) :
    Summable fun k : ℕ => (x/2)^(2*k+n)/(k.factorial*(k+n).factorial) := by
  refine ((summable n (x^2/4)).mul_left ((x/2)^n)).congr fun k => ?_
  rw [show x^2/4 = (x/2)^2 by ring, ← pow_mul, pow_add]; ring

theorem hasDerivAt_F (n : ℕ) (z : ℝ) : HasDerivAt (F n) (F (n+1) z) z := by
  have tail : ∀ y : ℝ, ∀ k : ℕ, ((k+1:ℕ):ℝ)*y^k/((k+1).factorial*(k+1+n).factorial) =
      y^k/(k.factorial*(k+(n+1)).factorial) := fun y k => by
    have h1 := (fact_pos k).ne'
    have h2 := (fact_pos (k+(n+1))).ne'
    have h3 : ((k:ℝ)+1) ≠ 0 := by positivity
    rw [show k+1+n = k+(n+1) by omega, Nat.factorial_succ k]
    push_cast
    field_simp
  have hu : Summable fun k : ℕ => (k:ℝ)*(|z|+1)^(k-1)/k.factorial := by
    rw [← summable_nat_add_iff 1]
    refine (Real.summable_pow_div_factorial (|z|+1)).congr fun k => ?_
    have h1 := (fact_pos k).ne'
    have h3 : ((k:ℝ)+1) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.add_sub_cancel]; push_cast; field_simp
  have d := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0:ℝ) (|z|+1))
    (g := fun (k : ℕ) (y : ℝ) => y^k/(k.factorial*(k+n).factorial))
    (g' := fun (k : ℕ) (y : ℝ) => (k:ℝ)*y^(k-1)/(k.factorial*(k+n).factorial)) hu Metric.isOpen_ball
    (convex_ball _ _).isPreconnected (fun k y _ => (hasDerivAt_pow k y).div_const _) (fun k y hy => ?_)
    (y₀ := z) (y := z) (by simp) (summable n z) (by simp)
  · refine d.congr_deriv ?_
    have s : Summable fun k : ℕ => (k:ℝ)*z^(k-1)/(k.factorial*(k+n).factorial) := by
      rw [← summable_nat_add_iff 1]
      exact (summable (n+1) z).congr fun k => (tail z k).symm
    rw [s.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, zero_div, zero_add]
    exact tsum_congr fun k => tail z k
  · have h1 := fact_pos k
    have hy' : |y| ≤ |z|+1 := by simpa using (Metric.mem_ball.mp hy).le
    rw [norm_div, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k),
      Real.norm_of_nonneg (by positivity)]
    calc (k:ℝ)*|y|^(k-1)/(k.factorial*(k+n).factorial) ≤ k*|y|^(k-1)/k.factorial :=
          div_le_div_of_nonneg_left (by positivity) h1 (le_mul_of_one_le_right h1.le (one_le_fact _))
      _ ≤ k*(|z|+1)^(k-1)/k.factorial := by gcongr

theorem F_step (n : ℕ) (z : ℝ) : F n z = (n+1)*F (n+1) z + z*F (n+2) z := by
  have s0 := summable n z
  have s1 := (summable (n+1) z).mul_left ((n:ℝ)+1)
  have s2 := (summable (n+2) z).mul_left z
  unfold F
  rw [← tsum_mul_left, ← tsum_mul_left, s0.tsum_eq_zero_add, s1.tsum_eq_zero_add]
  have e0 : z^0/((0:ℕ).factorial*(0+n).factorial) = ((n:ℝ)+1)*(z^0/((0:ℕ).factorial*(0+(n+1)).factorial)) := by
    have h1 := (fact_pos n).ne'
    have h3 : ((n:ℝ)+1) ≠ 0 := by positivity
    rw [Nat.zero_add, Nat.zero_add, Nat.factorial_succ n]; push_cast; field_simp
  rw [e0, add_assoc, ← ((summable_nat_add_iff 1).mpr s1).tsum_add s2]
  congr 1
  refine tsum_congr fun k => ?_
  have h1 := (fact_pos k).ne'
  have h2 := (fact_pos (k+(n+1))).ne'
  have h3 : ((k:ℝ)+1) ≠ 0 := by positivity
  have h4 : ((k:ℝ)+n+2) ≠ 0 := by positivity
  rw [show k+1+n = k+(n+1) by omega, show k+1+(n+1) = (k+(n+1))+1 by omega, show k+(n+2) = (k+(n+1))+1 by omega,
    Nat.factorial_succ k, Nat.factorial_succ (k+(n+1))]
  push_cast
  have h5 : ((k:ℝ)+(n+1)+1) ≠ 0 := by positivity
  field_simp
  ring

/-- The first `N` terms, with the first dropped term twice as the error. -/
theorem F_near (n N : ℕ) {z : ℝ} (h : 2*|z| ≤ (N+1)*(N+n+1)) :
    |F n z - ∑ k ∈ Finset.range N, z^k/(k.factorial*(k+n).factorial)| ≤ 2*(|z|^N/(N.factorial*(N+n).factorial)) := by
  have hN := fact_pos N
  have hM := fact_pos (N+n)
  have step : ∀ j : ℕ, |z|^(j+N)/((j+N).factorial*(j+N+n).factorial) ≤
      |z|^N/(N.factorial*(N+n).factorial)*(1/2)^j := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := fact_pos (j+N)
      have h2 := fact_pos (j+N+n)
      have e : |z|^(j+1+N)/((j+1+N).factorial*(j+1+N+n).factorial) =
          |z|^(j+N)/((j+N).factorial*(j+N+n).factorial)*(|z|/((j+N+1)*(j+N+n+1))) := by
        rw [show j+1+N = j+N+1 by omega, show j+N+1+n = (j+N+n)+1 by omega, Nat.factorial_succ (j+N),
          Nat.factorial_succ (j+N+n), pow_succ]
        push_cast
        have h3 : ((j:ℝ)+N+1) ≠ 0 := by positivity
        have h4 : ((j:ℝ)+N+n+1) ≠ 0 := by positivity
        field_simp
      have q : |z|/(((j:ℝ)+N+1)*(j+N+n+1)) ≤ 1/2 := by
        rw [div_le_iff₀ (by positivity)]
        have : ((N:ℝ)+1)*(N+n+1) ≤ (j+N+1)*(j+N+n+1) := by
          have : (0:ℝ) ≤ j := Nat.cast_nonneg j
          gcongr <;> linarith
        linarith
      rw [e, pow_succ, ← mul_assoc]
      exact mul_le_mul ih q (by positivity) (by positivity)
  unfold F
  rw [← (summable n z).sum_add_tsum_nat_add N, add_sub_cancel_left, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (by rw [mul_comm]; exact hasSum_geometric_two.mul_left (|z|^N/(N.factorial*(N+n).factorial))) fun j => ?_
  rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact step j

theorem F_ge (n : ℕ) {z : ℝ} (h : 0 ≤ z) : 1/n.factorial ≤ F n z := by
  have := (summable n z).le_tsum 0 fun k _ => by positivity
  simpa [F] using this

theorem F_pos (n : ℕ) {z : ℝ} (h : 0 ≤ z) : 0 < F n z :=
  lt_of_lt_of_le (div_pos one_pos (fact_pos n)) (F_ge n h)

theorem F_mono (n : ℕ) : MonotoneOn (F n) (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (hasDerivAt_F n x).continuousAt.continuousWithinAt)
    (fun x _ => (hasDerivAt_F n x).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [interior_Ici, mem_Ioi] at hx
  rw [(hasDerivAt_F n x).deriv]
  exact (F_pos (n+1) hx.le).le

/-! ### The differential equation -/

theorem besselI_zero (n : ℕ) (x : ℝ) : besselI n (-x) = (-1)^n*besselI n x := by
  rw [besselI_eq, besselI_eq, show -x/2 = (-1)*(x/2) by ring, mul_pow, neg_sq]; ring

theorem hasDerivAt_quarter (n : ℕ) (x : ℝ) : HasDerivAt (fun x : ℝ => F n (x^2/4)) (F (n+1) (x^2/4)*(x/2)) x := by
  have h := (hasDerivAt_F n (x^2/4)).comp x ((hasDerivAt_pow 2 x).div_const 4)
  exact h.congr_deriv (by push_cast; ring)

theorem hasDerivAt_besselI (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (besselI n) (besselI (n+1) x + n/x*besselI n x) x := by
  have h : HasDerivAt (besselI n) (n*(x/2)^(n-1)*(1/2)*F n (x^2/4) + (x/2)^n*(F (n+1) (x^2/4)*(x/2))) x := by
    rw [show besselI n = fun y : ℝ => (y/2)^n*F n (y^2/4) from funext fun y => besselI_eq n y]
    exact (((hasDerivAt_id x).div_const 2).pow n).mul (hasDerivAt_quarter n x)
  refine h.congr_deriv ?_
  rw [besselI_eq, besselI_eq]
  rcases n with _ | n
  · simp; ring
  · rw [Nat.add_sub_cancel, pow_succ (x/2) (n+1), pow_succ (x/2) n]; field_simp; ring

theorem hasDerivAt_succ (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (besselI (n+1)) (besselI n x - (n+1)/x*besselI (n+1) x) x := by
  refine (hasDerivAt_besselI (n+1) hx).congr_deriv ?_
  rw [besselI_eq, besselI_eq, besselI_eq, F_step n]
  push_cast
  rw [pow_succ (x/2) (n+1), pow_succ (x/2) n]
  field_simp
  ring

/-- The second derivative, for the slope `I_{n+1} + n/x*I_n`. -/
theorem hasDerivAt_slope (n : ℕ) {x : ℝ} (hx : x ≠ 0) : HasDerivAt (fun y => besselI (n+1) y + n/y*besselI n y)
    ((1+n^2/x^2)*besselI n x - (besselI (n+1) x + n/x*besselI n x)/x) x := by
  have d : HasDerivAt (fun y => besselI (n+1) y + n/y*besselI n y) (besselI n x - (n+1)/x*besselI (n+1) x +
      ((0*x - n*1)/x^2*besselI n x + n/x*(besselI (n+1) x + n/x*besselI n x))) x :=
    (hasDerivAt_succ n hx).add (((hasDerivAt_const x (n:ℝ)).div (hasDerivAt_id x) hx).mul (hasDerivAt_besselI n hx))
  refine d.congr_deriv ?_
  field_simp
  ring

/-- `I_n` solves the modified Bessel equation. -/
theorem besselI_equation (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    x^2*deriv (deriv (besselI n)) x + x*deriv (besselI n) x = (x^2+n^2)*besselI n x := by
  have e : deriv (besselI n) =ᶠ[𝓝 x] fun y => besselI (n+1) y + n/y*besselI n y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy using (hasDerivAt_besselI n hy).deriv
  rw [e.deriv_eq, (hasDerivAt_besselI n hx).deriv, (hasDerivAt_slope n hx).deriv]
  field_simp
  ring

/-- `I_0` is 1 at 0, and the other orders vanish there. -/
theorem besselI_at_zero (n : ℕ) : besselI n 0 = if n = 0 then 1 else 0 := by
  have : F 0 0 = 1 := by
    have := F_near 0 1 (z := 0) (by simp)
    simpa [sub_eq_zero] using this
  rcases n with _ | n <;> simp [besselI_eq, this]

theorem hasDerivAt_I0 (x : ℝ) : HasDerivAt (besselI 0) (besselI 1 x) x := by
  have e : besselI 0 = fun x : ℝ => F 0 (x^2/4) := funext fun y => by rw [besselI_eq]; simp
  have h := hasDerivAt_quarter 0 x
  rw [← e] at h
  exact h.congr_deriv (by rw [besselI_eq]; ring)

theorem hasDerivAt_I1 {x : ℝ} (hx : x ≠ 0) : HasDerivAt (besselI 1) (besselI 0 x - besselI 1 x/x) x :=
  (hasDerivAt_succ 0 hx).congr_deriv (by push_cast; ring)

theorem besselI_pos (n : ℕ) {x : ℝ} (h : 0 < x) : 0 < besselI n x := by
  rw [besselI_eq]; exact mul_pos (by positivity) (F_pos n (by positivity))

theorem besselI_mono (n : ℕ) : MonotoneOn (besselI n) (Ici 0) := fun x hx y hy h => by
  rw [mem_Ici] at hx hy
  rw [besselI_eq, besselI_eq]
  exact mul_le_mul (by gcongr) (F_mono n (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity)) (by gcongr))
    (F_pos n (by positivity)).le (by positivity)

/-! ### Approximate solutions -/

/-- The energy method. `V` is the energy of an error, `G` a clock with the rate `g`, `β` the growth of the
equation and `ρ` a bound for the residual. -/
theorem energy {V V' G g : ℝ → ℝ} {a b β ρ : ℝ} (hV : ∀ x ∈ Icc a b, HasDerivAt V (V' x) x)
    (hG : ∀ x ∈ Icc a b, HasDerivAt G (g x) x) (hg : ∀ x ∈ Icc a b, 0 ≤ g x) (V0 : ∀ x ∈ Icc a b, 0 ≤ V x)
    (β0 : 0 ≤ β) (ρ0 : 0 ≤ ρ) (h : ∀ x ∈ Icc a b, V' x ≤ 2*g x*(β*V x + ρ*√(V x))) {x : ℝ} (hx : x ∈ Icc a b) :
    √(V x) ≤ exp (β*(G x - G a))*(√(V a) + ρ*(G x - G a)) := by
  have ha : a ∈ Icc a b := ⟨le_refl a, hx.1.trans hx.2⟩
  have Gm : MonotoneOn G (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun x hx => (hG x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hG x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(hG x (interior_subset hx)).deriv]; exact hg x (interior_subset hx)
  have key : ∀ δ > 0, √(V x) ≤ exp (β*(G x - G a))*(√(V a) + δ + ρ*(G x - G a)) := fun δ hδ => by
    have pos : ∀ y ∈ Icc a b, 0 < V y + δ^2 := fun y hy => by have := V0 y hy; positivity
    have hW : ∀ y ∈ Icc a b, HasDerivAt (fun y => exp (-(β*(G y - G a)))*√(V y + δ^2) - ρ*(G y - G a))
        (exp (-(β*(G y - G a)))*(-(β*g y))*√(V y + δ^2) + exp (-(β*(G y - G a)))*(V' y/(2*√(V y + δ^2))) - ρ*g y) y :=
      fun y hy => ((((((hG y hy).sub_const (G a)).const_mul β).neg).exp.mul (((hV y hy).add_const (δ^2)).sqrt (pos y hy).ne')).sub
        (((hG y hy).sub_const (G a)).const_mul ρ))
    have anti : AntitoneOn (fun y => exp (-(β*(G y - G a)))*√(V y + δ^2) - ρ*(G y - G a)) (Icc a b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc a b) (fun y hy => (hW y hy).continuousAt.continuousWithinAt)
        (fun y hy => (hW y (interior_subset hy)).differentiableAt.differentiableWithinAt) fun y hy => ?_
      have hy := interior_subset hy
      rw [(hW y hy).deriv]
      have S := sqrt_pos.mpr (pos y hy)
      have S2 := sq_sqrt (pos y hy).le
      have T := sqrt_nonneg (V y)
      have T2 := sq_sqrt (V0 y hy)
      have le : √(V y) ≤ √(V y + δ^2) := sqrt_le_sqrt (by nlinarith)
      have g0 := hg y hy
      have G0 : G a ≤ G y := Gm ha hy hy.1
      have E1 : exp (-(β*(G y - G a))) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [mul_nonneg β0 (sub_nonneg.mpr G0)])
      have E0 := exp_pos (-(β*(G y - G a)))
      have d : V' y/(2*√(V y + δ^2)) ≤ g y*(β*√(V y + δ^2) + ρ) := by
        rw [div_le_iff₀ (by positivity)]
        refine (h y hy).trans ?_
        have h1 : β*V y ≤ β*√(V y + δ^2)^2 := mul_le_mul_of_nonneg_left (by rw [S2]; nlinarith) β0
        have h2 : ρ*√(V y) ≤ ρ*√(V y + δ^2) := mul_le_mul_of_nonneg_left le ρ0
        have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) g0
        nlinarith
      have := mul_le_mul_of_nonneg_left d E0.le
      have r : exp (-(β*(G y - G a)))*(g y*ρ) ≤ g y*ρ := mul_le_of_le_one_left (mul_nonneg g0 ρ0) E1
      nlinarith
    have := anti ha hx hx.1
    simp only [sub_self, mul_zero, neg_zero, exp_zero, one_mul, sub_zero] at this
    have e1 : exp (β*(G x - G a))*exp (-(β*(G x - G a))) = 1 := by rw [← exp_add]; simp
    have s1 : √(V x) ≤ √(V x + δ^2) := sqrt_le_sqrt (by nlinarith)
    have s2 : √(V a + δ^2) ≤ √(V a) + δ := by
      rw [sqrt_le_left (by positivity)]
      nlinarith [sq_sqrt (V0 a ha), sqrt_nonneg (V a)]
    calc √(V x) ≤ √(V x + δ^2) := s1
      _ = exp (β*(G x - G a))*(exp (-(β*(G x - G a)))*√(V x + δ^2)) := by rw [← mul_assoc, e1, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have E := exp_pos (β*(G x - G a))
  have := key (ε/exp (β*(G x - G a))) (by positivity)
  have e : exp (β*(G x - G a))*(√(V a) + ε/exp (β*(G x - G a)) + ρ*(G x - G a)) =
      exp (β*(G x - G a))*(√(V a) + ρ*(G x - G a)) + ε := by field_simp; ring
  linarith

/-- The error `(d, e)` of an approximate solution of a linear system of two equations, from `a` on. The
quadratic form of the system is at most `β`, and `ρ` bounds the residual. -/
theorem system {d e d' e' : ℝ → ℝ} {a b β ρ : ℝ} (hd : ∀ x ∈ Icc a b, HasDerivAt d (d' x) x)
    (he : ∀ x ∈ Icc a b, HasDerivAt e (e' x) x) (β0 : 0 ≤ β) (ρ0 : 0 ≤ ρ)
    (h : ∀ x ∈ Icc a b, d x*d' x + e x*e' x ≤ β*(d x^2+e x^2) + ρ*√(d x^2+e x^2)) {x : ℝ} (hx : x ∈ Icc a b) :
    √(d x^2+e x^2) ≤ exp (β*(x-a))*(√(d a^2+e a^2) + ρ*(x-a)) := by
  refine energy (V := fun x => d x^2+e x^2) (V' := fun x => 2*(d x*d' x + e x*e' x)) (G := id) (g := fun _ => 1)
    (fun y hy => ?_) (fun y _ => hasDerivAt_id y) (fun _ _ => zero_le_one) (fun y _ => by positivity) β0 ρ0
    (fun y hy => ?_) hx
  · exact (((hd y hy).pow 2).add ((he y hy).pow 2)).congr_deriv (by push_cast; ring)
  · have := h y hy; linarith

/-- The same from `b` down. -/
theorem system_down {d e d' e' : ℝ → ℝ} {a b β ρ : ℝ} (hd : ∀ x ∈ Icc a b, HasDerivAt d (d' x) x)
    (he : ∀ x ∈ Icc a b, HasDerivAt e (e' x) x) (β0 : 0 ≤ β) (ρ0 : 0 ≤ ρ)
    (h : ∀ x ∈ Icc a b, -(d x*d' x + e x*e' x) ≤ β*(d x^2+e x^2) + ρ*√(d x^2+e x^2)) {x : ℝ} (hx : x ∈ Icc a b) :
    √(d x^2+e x^2) ≤ exp (β*(b-x))*(√(d b^2+e b^2) + ρ*(b-x)) := by
  have m : ∀ {y}, y ∈ Icc (-b) (-a) → -y ∈ Icc a b := fun hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have := system (d := fun x => d (-x)) (e := fun x => e (-x)) (d' := fun x => -d' (-x)) (e' := fun x => -e' (-x))
    (a := -b) (b := -a) (fun y hy => ((hd _ (m hy)).comp y (hasDerivAt_neg y)).congr_deriv (by ring))
    (fun y hy => ((he _ (m hy)).comp y (hasDerivAt_neg y)).congr_deriv (by ring)) β0 ρ0
    (fun y hy => by have := h _ (m hy); linarith) (x := -x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  simpa [show -x+b = b-x by ring] using this

/-- For `y'' = (1+n²/x²)*y - y'/x`, the function `h = √x*e^(-σx)*y` with `σ = ±1` satisfies
`h'' + 2σh' + (1/4-n²)*h/x² = 0`. -/
theorem liouville {y y' : ℝ → ℝ} {n σ x : ℝ} (hx : 0 < x) (s : σ^2 = 1) (h : HasDerivAt y (y' x) x)
    (h' : HasDerivAt y' ((1+n^2/x^2)*y x - y' x/x) x) :
    HasDerivAt (fun x => √x*exp (-(σ*x))*y x) (√x*exp (-(σ*x))*(y' x + (1/(2*x) - σ)*y x)) x ∧
    HasDerivAt (fun x => √x*exp (-(σ*x))*(y' x + (1/(2*x) - σ)*y x))
      (-(2*σ*(√x*exp (-(σ*x))*(y' x + (1/(2*x) - σ)*y x))) - (1/4-n^2)/x^2*(√x*exp (-(σ*x))*y x)) x := by
  have r := sqrt_pos.mpr hx
  have r2 := sq_sqrt hx.le
  have w : HasDerivAt (fun x => √x*exp (-(σ*x))) (√x*exp (-(σ*x))*(1/(2*x) - σ)) x := by
    have h : HasDerivAt (fun x => √x*exp (-(σ*x))) (1/(2*√x)*exp (-(σ*x)) + √x*(exp (-(σ*x))*(-(σ*1)))) x :=
      (hasDerivAt_sqrt hx.ne').mul ((((hasDerivAt_id x).const_mul σ).neg).exp)
    refine h.congr_deriv ?_
    have : 1/(2*√x) = √x/(2*x) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]; nlinarith
    rw [this]; field_simp; ring
  have c : HasDerivAt (fun x : ℝ => 1/(2*x) - σ) (-(1/(2*x^2))) x := by
    have := ((hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_id x).const_mul 2) (by simp [hx.ne'])).sub_const σ
    refine this.congr_deriv ?_
    simp only [id]; field_simp; ring
  have g : HasDerivAt (fun x => √x*exp (-(σ*x))*(y' x + (1/(2*x) - σ)*y x))
      (√x*exp (-(σ*x))*(1/(2*x) - σ)*(y' x + (1/(2*x) - σ)*y x) + √x*exp (-(σ*x))*((1+n^2/x^2)*y x - y' x/x +
        (-(1/(2*x^2))*y x + (1/(2*x) - σ)*y' x))) x := w.mul (h'.add (c.mul h))
  refine ⟨(w.mul h).congr_deriv (by ring), g.congr_deriv ?_⟩
  generalize √x*exp (-(σ*x)) = q
  field_simp
  linear_combination (-(16*x^2*y x*q)) * s

/-- An approximate solution of `u'' + 2u' + κu/x² = 0`, from `a` on. The residual is at most `ρ/x²`. -/
theorem liouville_near {d d' : ℝ → ℝ} {r : ℝ → ℝ} {a b κ β ρ : ℝ} (ha : 0 < a) (hβ : |κ| ≤ 2*β) (ρ0 : 0 ≤ ρ)
    (hd : ∀ x ∈ Icc a b, HasDerivAt d (d' x) x)
    (hd' : ∀ x ∈ Icc a b, HasDerivAt d' (-(2*d' x) - κ/x^2*d x + r x/x^2) x) (hr : ∀ x ∈ Icc a b, |r x| ≤ ρ)
    {x : ℝ} (hx : x ∈ Icc a b) :
    |d x| ≤ exp (β*(1/a-1/x))*((|2*d a + d' a| + |d' a|) + 2*ρ*(1/a-1/x)) ∧
      |d' x| ≤ exp (β*(1/a-1/x))*((|2*d a + d' a| + |d' a|) + 2*ρ*(1/a-1/x)) := by
  have β0 : 0 ≤ β := by linarith [abs_nonneg κ]
  have e := energy (V := fun x => (2*d x + d' x)^2 + (d' x)^2)
    (V' := fun x => 2*(2*d x + d' x)*(2*d' x + (-(2*d' x) - κ/x^2*d x + r x/x^2)) +
      2*d' x*(-(2*d' x) - κ/x^2*d x + r x/x^2)) (G := fun x => -(1/x)) (g := fun x => 1/x^2) (β := β) (ρ := 2*ρ)
    (fun y hy => ?_) (fun y hy => ?_) (fun y _ => by positivity) (fun y _ => by positivity) β0 (by positivity) (fun y hy => ?_) hx
  · have h2 := abs_le_sqrt (x := d' x) (y := (2*d x + d' x)^2 + (d' x)^2) (by nlinarith [sq_nonneg (2*d x + d' x)])
    have l : |2*d x| ≤ 2*√((2*d x + d' x)^2 + (d' x)^2) := by
      have h1 := abs_le_sqrt (x := 2*d x + d' x) (y := (2*d x + d' x)^2 + (d' x)^2) (by nlinarith [sq_nonneg (d' x)])
      have h3 := abs_sub (2*d x + d' x) (d' x)
      rw [add_sub_cancel_right] at h3
      linarith
    have m : √((2*d a + d' a)^2 + (d' a)^2) ≤ |2*d a + d' a| + |d' a| := by
      rw [sqrt_le_left (by positivity)]
      nlinarith [sq_abs (2*d a + d' a), sq_abs (d' a), mul_nonneg (abs_nonneg (2*d a + d' a)) (abs_nonneg (d' a))]
    rw [abs_mul, abs_of_pos (two_pos : (0:ℝ) < 2)] at l
    rw [show -(1/x) - -(1/a) = 1/a-1/x by ring] at e
    have g := e.trans (mul_le_mul_of_nonneg_left (add_le_add m le_rfl) (exp_pos (β*(1/a-1/x))).le)
    exact ⟨by linarith, h2.trans g⟩
  · have h : HasDerivAt (fun x => (2*d x + d' x)^2 + (d' x)^2) ((2:ℕ)*(2*d y + d' y)^(2-1)*(2*d' y + (-(2*d' y) - κ/y^2*d y + r y/y^2)) +
        (2:ℕ)*(d' y)^(2-1)*(-(2*d' y) - κ/y^2*d y + r y/y^2)) y :=
      (((hd y hy).const_mul 2).add (hd' y hy)).pow 2 |>.add ((hd' y hy).pow 2)
    exact h.congr_deriv (by push_cast; ring)
  · have y0 : 0 < y := lt_of_lt_of_le ha hy.1
    have := ((hasDerivAt_const y (1:ℝ)).div (hasDerivAt_id y) y0.ne').neg
    exact this.congr_deriv (by simp only [id]; field_simp; ring)
  · have y0 : 0 < y := lt_of_lt_of_le ha hy.1
    generalize hs : 2*d y + d' y = s
    generalize ht : d' y = t
    have dy : d y = (s-t)/2 := by rw [← hs, ← ht]; ring
    rw [dy]
    have S := sq_sqrt (show 0 ≤ s^2+t^2 by positivity)
    have S0 := sqrt_nonneg (s^2+t^2)
    have c1 : (s+t)*r y ≤ 2*ρ*√(s^2+t^2) := by
      have h1 : |s+t| ≤ 2*√(s^2+t^2) := by
        have := abs_le_sqrt (x := s) (y := s^2+t^2) (by nlinarith [sq_nonneg t])
        have := abs_le_sqrt (x := t) (y := s^2+t^2) (by nlinarith [sq_nonneg s])
        linarith [abs_add_le s t]
      have := mul_le_mul h1 (hr y hy) (abs_nonneg _) (by positivity)
      rw [← abs_mul] at this
      linarith [le_abs_self ((s+t)*r y)]
    have c2 : -(κ*(s^2-t^2)) ≤ 2*β*(s^2+t^2) := by
      have : |κ*(s^2-t^2)| ≤ 2*β*(s^2+t^2) := by
        rw [abs_mul]
        exact mul_le_mul hβ (abs_le.mpr ⟨by nlinarith [sq_nonneg s], by nlinarith [sq_nonneg t]⟩) (abs_nonneg _) (by positivity)
      linarith [neg_abs_le (κ*(s^2-t^2))]
    have e1 : 2*s*(2*t + (-(2*t) - κ/y^2*((s-t)/2) + r y/y^2)) + 2*t*(-(2*t) - κ/y^2*((s-t)/2) + r y/y^2) =
        (-(κ*(s^2-t^2)) + 2*((s+t)*r y))/y^2 - 4*t^2 := by field_simp; ring
    rw [e1, show 2*(1/y^2)*(β*(s^2+t^2) + 2*ρ*√(s^2+t^2)) = (2*β*(s^2+t^2) + 4*ρ*√(s^2+t^2))/y^2 by field_simp; ring]
    have := div_le_div_of_nonneg_right (show -(κ*(s^2-t^2)) + 2*((s+t)*r y) ≤ 2*β*(s^2+t^2) + 4*ρ*√(s^2+t^2) by linarith)
      (sq_nonneg y)
    nlinarith [sq_nonneg t]

end BesselI
end AsIfReal
