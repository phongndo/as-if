import AsIfReal.BesselK
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
`K_0` and `K_1` near zero: the series with the logarithm, up to one constant that the value at 2 gives. Nothing here depends on the
C code.
-/

namespace AsIfReal.BesselK
open Real Set Filter Topology MeasureTheory

/-! ### Power series with small coefficients -/

noncomputable def ser (a : ℕ → ℝ) (z : ℝ) : ℝ := ∑' k : ℕ, a k*z^k

def Small (a : ℕ → ℝ) (C : ℝ) : Prop := ∀ k, |a k| ≤ C/k.factorial

theorem fact_pos (n : ℕ) : (0:ℝ) < n.factorial := by exact_mod_cast n.factorial_pos

variable {a : ℕ → ℝ} {C : ℝ}

theorem Small.term (h : Small a C) (k : ℕ) (z : ℝ) : ‖a k*z^k‖ ≤ C*(|z|^k/k.factorial) := by
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
  calc _ ≤ C/k.factorial*|z|^k := mul_le_mul_of_nonneg_right (h k) (by positivity)
    _ = _ := by ring

theorem Small.summable (h : Small a C) (z : ℝ) : Summable fun k : ℕ => a k*z^k :=
  .of_norm_bounded ((Real.summable_pow_div_factorial |z|).mul_left C) fun k => h.term k z

theorem Small.next (h : Small a C) : Small (fun k => ((k+1 : ℕ) : ℝ)*a (k+1)) C := fun k => by
  have k1 : (0:ℝ) < ((k+1 : ℕ) : ℝ) := by positivity
  rw [abs_mul, abs_of_pos k1]
  calc _ ≤ ((k+1 : ℕ) : ℝ)*(C/(k+1).factorial) := mul_le_mul_of_nonneg_left (h (k+1)) k1.le
    _ = _ := by rw [Nat.factorial_succ]; push_cast at *; field_simp

theorem hasDerivAt_ser (h : Small a C) (z : ℝ) : HasDerivAt (ser a) (ser (fun k => ((k+1 : ℕ) : ℝ)*a (k+1)) z) z := by
  have hu : Summable fun k : ℕ => C*((k:ℝ)*(|z|+1)^(k-1)/k.factorial) := by
    refine Summable.mul_left C ?_
    rw [← summable_nat_add_iff 1]
    refine (Real.summable_pow_div_factorial (|z|+1)).congr fun k => ?_
    have h1 := (fact_pos k).ne'
    have h3 : ((k:ℝ)+1) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.add_sub_cancel]; push_cast; field_simp
  have d := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0:ℝ) (|z|+1))
    (g := fun (k : ℕ) (y : ℝ) => a k*y^k) (g' := fun (k : ℕ) (y : ℝ) => a k*((k:ℝ)*y^(k-1))) hu Metric.isOpen_ball
    (convex_ball _ _).isPreconnected (fun k y _ => (hasDerivAt_pow k y).const_mul _) (fun k y hy => ?_)
    (y₀ := z) (y := z) (by simp) (h.summable z) (by simp)
  · refine d.congr_deriv ?_
    have e (k : ℕ) : a (k+1)*(((k+1 : ℕ) : ℝ)*z^(k+1-1)) = ((k+1 : ℕ) : ℝ)*a (k+1)*z^k := by rw [Nat.add_sub_cancel]; ring
    have s : Summable fun k : ℕ => a k*((k:ℝ)*z^(k-1)) := by
      rw [← summable_nat_add_iff 1]
      exact (h.next.summable z).congr fun k => (e k).symm
    rw [s.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
    exact tsum_congr fun k => e k
  · have hy' : |y| ≤ |z|+1 := by simpa using (Metric.mem_ball.mp hy).le
    rw [norm_mul, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ (k:ℝ))]
    calc |a k| * ((k:ℝ)*|y|^(k-1)) ≤ C/k.factorial*((k:ℝ)*(|z|+1)^(k-1)) := by
          refine mul_le_mul (h k) (by gcongr) (by positivity) ((abs_nonneg _).trans (h k))
      _ = _ := by ring

theorem ser_shift (h : Small a C) (h0 : a 0 = 0) (z : ℝ) : ser a z = z*ser (fun k => a (k+1)) z := by
  unfold ser
  rw [(h.summable z).tsum_eq_zero_add, h0, zero_mul, zero_add, ← tsum_mul_left]
  exact tsum_congr fun k => by ring

/-- The first `N` terms on `[-1, 1]`. -/
theorem ser_near (h : Small a C) (N : ℕ) {z : ℝ} (hz : |z| ≤ 1) :
    |ser a z - ∑ k ∈ Finset.range N, a k*z^k| ≤ C*(3/N.factorial) := by
  have C0 : 0 ≤ C := by have := (abs_nonneg _).trans (h 0); simpa using this
  unfold ser
  rw [← (h.summable z).sum_add_tsum_nat_add N, add_sub_cancel_left, ← Real.norm_eq_abs]
  have s : HasSum (fun k : ℕ => C/N.factorial*((1:ℝ)^k/k.factorial)) (C/N.factorial*exp 1) := by
    have := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) 1).mul_left (C/N.factorial)
    rwa [← Real.exp_eq_exp_ℝ] at this
  refine (tsum_of_norm_bounded s fun k => ?_).trans ?_
  · refine (h.term (k+N) z).trans ?_
    have p : |z|^(k+N) ≤ 1 := pow_le_one₀ (abs_nonneg _) hz
    have f : (N.factorial:ℝ)*k.factorial ≤ (k+N).factorial := by
      rw [Nat.add_comm k N]
      exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add N k)
    have a1 := fact_pos N
    have a2 := fact_pos k
    rw [one_pow, div_mul_div_comm, mul_one, show C/((N.factorial:ℝ)*k.factorial) = C*(1/((N.factorial:ℝ)*k.factorial)) by ring]
    exact mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_one p (by positivity) f) C0
  · have := Real.exp_one_lt_d9
    have a1 := fact_pos N
    rw [div_mul_eq_mul_div, mul_div_assoc]
    gcongr; linarith

/-- The coefficients of `z*y'`. -/
def θ (a : ℕ → ℝ) (k : ℕ) : ℝ := k*a k

theorem hasDerivAt_sq (h : Small a C) {D : ℝ} (h' : Small (θ a) D) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun x => ser a (x^2/4)) (2*ser (θ a) (x^2/4)/x) x := by
  have d := (hasDerivAt_ser h (x^2/4)).comp x ((hasDerivAt_pow 2 x).div_const 4)
  refine d.congr_deriv ?_
  rw [ser_shift h' (by unfold θ; simp)]
  unfold θ
  push_cast
  field_simp

/-! ### The two series -/

/-- `1 + 1/2 + ... + 1/n` -/
noncomputable def har : ℕ → ℝ
  | 0 => 0
  | n+1 => har n + 1/(n+1)

theorem har_bounds (n : ℕ) : 0 ≤ har n ∧ har n ≤ n := by
  induction n with
  | zero => simp [har]
  | succ n ih =>
    have p : (0:ℝ) < n+1 := by positivity
    have q : 1/((n:ℝ)+1) ≤ 1 := by rw [div_le_one p]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have r : 0 < 1/((n:ℝ)+1) := by positivity
    rw [har]; push_cast
    constructor <;> linarith [ih.1, ih.2]

/-- `I_0 x = Σ z^k/(k!)²` and `Σ (1 + ... + 1/k)*z^k/(k!)²` for `z = x²/4`. -/
noncomputable def ci (k : ℕ) : ℝ := 1/(k.factorial:ℝ)^2
noncomputable def cs (k : ℕ) : ℝ := har k/(k.factorial:ℝ)^2

theorem small_of {a : ℕ → ℝ} {b : ℕ → ℝ} {C : ℝ} (e : ∀ k, a k = b k/(k.factorial:ℝ)^2) (h0 : ∀ k, 0 ≤ b k)
    (h : ∀ k : ℕ, b k ≤ C*k.factorial) : Small a C := fun k => by
  have p := fact_pos k
  rw [e, abs_of_nonneg (div_nonneg (h0 k) (by positivity)), div_le_div_iff₀ (by positivity) p]
  calc b k*k.factorial ≤ C*k.factorial*k.factorial := mul_le_mul_of_nonneg_right (h k) p.le
    _ = _ := by ring

theorem le_fact (k : ℕ) : (k:ℝ) ≤ k.factorial := by exact_mod_cast Nat.self_le_factorial k
theorem one_le_fact (k : ℕ) : (1:ℝ) ≤ k.factorial := by exact_mod_cast k.factorial_pos

theorem ci_small : Small ci 1 := small_of (b := fun _ => 1) (fun _ => rfl) (fun _ => zero_le_one) fun k => by
  rw [one_mul]; exact one_le_fact k
theorem cs_small : Small cs 1 := small_of (b := har) (fun _ => rfl) (fun k => (har_bounds k).1) fun k => by
  rw [one_mul]; exact (har_bounds k).2.trans (le_fact k)
theorem ci_small' : Small (θ ci) 1 := small_of (b := fun k => k) (fun k => by unfold θ ci; ring) (fun k => Nat.cast_nonneg k)
  fun k => by rw [one_mul]; exact le_fact k
theorem cs_small' : Small (θ cs) 2 := small_of (b := fun k => k*har k) (fun k => by unfold θ cs; ring)
  (fun k => mul_nonneg (Nat.cast_nonneg k) (har_bounds k).1) fun k => by
    rcases k with _ | k
    · simp
    have h1 := (har_bounds (k+1)).2
    have h2 := le_fact k
    have h3 := one_le_fact k
    have k1 : (0:ℝ) < ((k+1 : ℕ) : ℝ) := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul]
    calc ((k+1 : ℕ) : ℝ)*har (k+1) ≤ ((k+1 : ℕ) : ℝ)*((k+1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h1 k1.le
      _ ≤ ((k+1 : ℕ) : ℝ)*(2*k.factorial) := mul_le_mul_of_nonneg_left (by push_cast; linarith) k1.le
      _ = _ := by ring

theorem small_θ {a : ℕ → ℝ} {b : ℕ → ℝ} {C : ℝ} (h0 : a 0 = 0) (h : ∀ k : ℕ, |((k+1 : ℕ) : ℝ)*a (k+1)| ≤ C/k.factorial) (z : ℝ)
    (e : ∀ k : ℕ, ((k+1 : ℕ) : ℝ)*a (k+1) = b k) : Summable (fun k => θ a k*z^k) ∧ ser (θ a) z = z*ser b z := by
  have sb : Small b C := fun k => by rw [← e]; exact h k
  have s : Summable (fun k => θ a k*z^k) := by
    rw [← summable_nat_add_iff 1]
    refine ((sb.summable z).mul_left z).congr fun k => ?_
    unfold θ; rw [← e]; ring
  refine ⟨s, ?_⟩
  unfold ser
  rw [s.tsum_eq_zero_add, ← tsum_mul_left]
  unfold θ
  rw [h0, mul_zero, zero_mul, zero_add]
  exact tsum_congr fun k => by rw [← e]; ring

theorem fact_step (k : ℕ) : ((k+1).factorial:ℝ) = (k+1)*k.factorial := by rw [Nat.factorial_succ]; push_cast; ring

theorem ci_twice (z : ℝ) : ser (θ (θ ci)) z = z*ser ci z := by
  have e (k : ℕ) : ((k+1 : ℕ) : ℝ)*θ ci (k+1) = ci k := by
    have := fact_pos k
    unfold θ ci; rw [fact_step]; push_cast; field_simp
  exact (small_θ (C := 1) (by unfold θ; simp) (fun k => by rw [e]; exact ci_small k) z e).2

theorem cs_twice (z : ℝ) : ser (θ (θ cs)) z = z*ser cs z + ser (θ ci) z := by
  have e (k : ℕ) : ((k+1 : ℕ) : ℝ)*θ cs (k+1) = cs k + ((k+1 : ℕ) : ℝ)*ci (k+1) := by
    have := fact_pos k
    unfold θ cs ci; rw [fact_step, har]; push_cast; field_simp
  have b (k : ℕ) : |cs k + ((k+1 : ℕ) : ℝ)*ci (k+1)| ≤ 2/k.factorial := by
    have := abs_add_le (cs k) (((k+1 : ℕ) : ℝ)*ci (k+1))
    have := cs_small k
    have := ci_small.next k
    rw [show (2:ℝ)/k.factorial = 1/k.factorial + 1/k.factorial by ring]; linarith
  rw [(small_θ (C := 2) (by unfold θ; simp) (fun k => by rw [e]; exact b k) z e).2, ser_shift ci_small' (by unfold θ; simp), ← mul_add]
  congr 1
  have s1 := cs_small.summable z
  have s2 := ci_small.next.summable z
  unfold ser θ
  rw [← s1.tsum_add s2]
  exact tsum_congr fun k => by ring

/-! ### The second solution -/

noncomputable def A (x : ℝ) : ℝ := ser ci (x^2/4)
noncomputable def A1 (x : ℝ) : ℝ := 2*ser (θ ci) (x^2/4)
noncomputable def B (x : ℝ) : ℝ := ser cs (x^2/4)
noncomputable def B1 (x : ℝ) : ℝ := 2*ser (θ cs) (x^2/4)

theorem A_eq (x : ℝ) : A x = besselI 0 x := by
  rw [BesselI.besselI_eq, pow_zero, one_mul]
  unfold A ser BesselI.F ci
  exact tsum_congr fun k => by rw [Nat.add_zero]; ring

theorem A1_eq (x : ℝ) : A1 x = x*besselI 1 x := by
  rw [BesselI.besselI_eq, pow_one]
  unfold A1
  rw [ser_shift ci_small' (by unfold θ; simp)]
  have : ser (fun k => θ ci (k+1)) (x^2/4) = BesselI.F 1 (x^2/4) := by
    unfold ser BesselI.F θ ci
    refine tsum_congr fun k => ?_
    have := fact_pos k
    push_cast; simp only [fact_step]; field_simp
  rw [this]; ring

theorem A_pos (x : ℝ) : 0 < A x := by
  rw [A_eq, BesselI.besselI_eq, pow_zero, one_mul]; exact BesselI.F_pos 0 (by positivity)

theorem hasDerivAt_A {x : ℝ} (hx : x ≠ 0) : HasDerivAt A (A1 x/x) x := hasDerivAt_sq ci_small ci_small' hx
theorem hasDerivAt_B {x : ℝ} (hx : x ≠ 0) : HasDerivAt B (B1 x/x) x := hasDerivAt_sq cs_small cs_small' hx

theorem θ_small : Small (θ (θ ci)) 2 := fun k => by
  rcases k with _ | k
  · unfold θ; simp
  have := fact_pos k
  have h2 := le_fact k
  have h3 := one_le_fact k
  rw [show θ (θ ci) (k+1) = 1/(k.factorial:ℝ)^2 by unfold θ ci; rw [fact_step]; push_cast; field_simp,
    abs_of_pos (by positivity), fact_step, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem hasDerivAt_A1 {x : ℝ} (hx : x ≠ 0) : HasDerivAt A1 (x*A x) x := by
  refine ((hasDerivAt_sq ci_small' θ_small hx).const_mul 2).congr_deriv ?_
  rw [ci_twice]; unfold A; field_simp; ring

theorem θ_small' : ∃ D, Small (θ (θ cs)) D := by
  refine ⟨8, fun k => ?_⟩
  rcases k with _ | k
  · unfold θ; simp
  have p := fact_pos k
  have h2 := le_fact k
  have h3 := one_le_fact k
  have h1 := har_bounds (k+1)
  push_cast at h1
  rw [show θ (θ cs) (k+1) = har (k+1)/(k.factorial:ℝ)^2 by unfold θ cs; rw [fact_step]; push_cast; field_simp,
    abs_of_nonneg (div_nonneg h1.1 (by positivity)), fact_step, div_le_div_iff₀ (by positivity) (by positivity)]
  -- `(k+1)² ≤ 8*k!`
  have s : ((k:ℝ)+1)*(k+1) ≤ 8*k.factorial := by
    have : ∀ k : ℕ, (k+1)*(k+1) ≤ 8*k.factorial := fun k => by
      induction k with
      | zero => decide
      | succ k ih =>
        rcases Nat.lt_or_ge k 2 with c | c
        · interval_cases k <;> decide
        rw [Nat.factorial_succ]
        calc (k+1+1)*(k+1+1) ≤ (k+1)*((k+1)*(k+1)) := by nlinarith
          _ ≤ (k+1)*(8*k.factorial) := Nat.mul_le_mul_left _ ih
          _ = _ := by ring
    exact_mod_cast this k
  calc har (k+1)*(((k:ℝ)+1)*k.factorial) ≤ (k+1)*((k+1)*k.factorial) := mul_le_mul_of_nonneg_right h1.2 (by positivity)
    _ = (k+1)*(k+1)*k.factorial := by ring
    _ ≤ 8*k.factorial*k.factorial := mul_le_mul_of_nonneg_right s p.le
    _ = _ := by ring

theorem hasDerivAt_B1 {x : ℝ} (hx : x ≠ 0) : HasDerivAt B1 (x*B x + 2*A1 x/x) x := by
  obtain ⟨D, h⟩ := θ_small'
  refine ((hasDerivAt_sq cs_small' h hx).const_mul 2).congr_deriv ?_
  rw [cs_twice]; unfold B A1; field_simp; ring

theorem ser_zero (a : ℕ → ℝ) : ser a 0 = a 0 := by
  unfold ser
  rw [tsum_eq_single 0 (fun k hk => by rw [zero_pow hk, mul_zero]), pow_zero, mul_one]

theorem tends_ser (h : Small a C) : Tendsto (fun x : ℝ => ser a (x^2/4)) (𝓝[>] 0) (𝓝 (a 0)) := by
  have c : ContinuousAt (fun x : ℝ => ser a (x^2/4)) 0 :=
    ContinuousAt.comp (f := fun x : ℝ => x^2/4) (g := ser a) (by simpa using (hasDerivAt_ser h _).continuousAt) (by fun_prop)
  have := c.tendsto
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, ser_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- `K_0 + log (x/2)*I_0` less the series, and `x` times its derivative. -/
noncomputable def D0 (x : ℝ) : ℝ := besselK 0 x + log (x/2)*A x - B x
noncomputable def D1 (x : ℝ) : ℝ := -(x*besselK 1 x) + A x + log (x/2)*A1 x - B1 x

theorem hasDerivAt_log_half {x : ℝ} (hx : x ≠ 0) : HasDerivAt (fun x => log (x/2)) (1/x) x := by
  have := ((hasDerivAt_id x).div_const 2).log (by simpa using hx)
  exact this.congr_deriv (by simp only [id]; field_simp)

theorem hasDerivAt_D0 {x : ℝ} (hx : 0 < x) : HasDerivAt D0 (D1 x/x) x := by
  have h := ((hasDerivAt_K0 hx).add ((hasDerivAt_log_half hx.ne').mul (hasDerivAt_A hx.ne'))).sub (hasDerivAt_B hx.ne')
  exact h.congr_deriv (by unfold D1; field_simp; ring)

theorem hasDerivAt_D1 {x : ℝ} (hx : 0 < x) : HasDerivAt D1 (x*D0 x) x := by
  have h := ((((hasDerivAt_id x).mul (hasDerivAt_K1 hx)).neg.add (hasDerivAt_A hx.ne')).add
    ((hasDerivAt_log_half hx.ne').mul (hasDerivAt_A1 hx.ne'))).sub (hasDerivAt_B1 hx.ne')
  exact h.congr_deriv (by unfold D0; simp only [id]; field_simp; ring)

noncomputable def wr (x : ℝ) : ℝ := D1 x*A x - D0 x*A1 x

theorem hasDerivAt_wr {x : ℝ} (hx : 0 < x) : HasDerivAt wr 0 x := by
  have h := ((hasDerivAt_D1 hx).mul (hasDerivAt_A hx.ne')).sub ((hasDerivAt_D0 hx).mul (hasDerivAt_A1 hx.ne'))
  exact h.congr_deriv (by field_simp; ring)

theorem const_of {f : ℝ → ℝ} (h : ∀ x, 0 < x → HasDerivAt f 0 x) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : f x = f y :=
  isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi (fun z hz => (h z (mem_Ioi.mp hz)).differentiableAt.differentiableWithinAt)
    (fun z hz => (h z (mem_Ioi.mp hz)).deriv) hx hy

theorem wr_tends : Tendsto wr (𝓝[>] 0) (𝓝 0) := by
  have pos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := eventually_mem_nhdsWithin
  have id0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ex : Tendsto (fun x : ℝ => exp (-x)) (𝓝[>] 0) (𝓝 1) := by
    have := (continuous_exp.comp continuous_neg).tendsto (0:ℝ)
    simp only [Function.comp, neg_zero, exp_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have up : Tendsto (fun x : ℝ => exp (-x) + x) (𝓝[>] 0) (𝓝 1) := by simpa using ex.add id0
  have k1 : Tendsto (fun x : ℝ => x*besselK 1 x) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ex up (pos.mono fun x hx => ?_) (pos.mono fun x hx => ?_)
    · have := (div_le_iff₀ hx).mp (K1_near hx).1; linarith
    · have := mul_le_mul_of_nonneg_left (K1_near hx).2 hx.le
      rwa [mul_add, mul_div_cancel₀ _ hx.ne', mul_one] at this
  have tA : Tendsto A (𝓝[>] 0) (𝓝 1) := by
    change Tendsto (fun x => ser ci (x^2/4)) _ _
    simpa [ci] using tends_ser ci_small
  have tB : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    change Tendsto (fun x => ser cs (x^2/4)) _ _
    simpa [cs, har] using tends_ser cs_small
  have tB1 : Tendsto B1 (𝓝[>] 0) (𝓝 0) := by
    change Tendsto (fun x => 2*ser (θ cs) (x^2/4)) _ _
    simpa [θ] using (tends_ser cs_small').const_mul 2
  have xl : Tendsto (fun x : ℝ => x*log (x/2)) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuous_mul_log.comp (continuous_id.div_const 2)).const_mul 2).tendsto (0:ℝ)
    simp only [Function.comp, id, zero_div, zero_mul, mul_zero] at this
    refine (this.mono_left nhdsWithin_le_nhds).congr fun x => ?_
    ring
  have tG := tends_ser ci_small.next
  have q : Tendsto (fun x : ℝ => x*(x*besselK 0 x)) (𝓝[>] 0) (𝓝 0) := by
    have u := id0.mul up
    rw [zero_mul] at u
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u (pos.mono fun x hx => ?_) (pos.mono fun x hx => ?_)
    · have hx : 0 < x := hx
      have := K0_pos hx
      positivity
    · have hx : 0 < x := hx
      have := mul_le_mul_of_nonneg_left ((K0_le_K1 hx).trans (K1_near hx).2) hx.le
      rw [mul_add, mul_div_cancel₀ _ hx.ne', mul_one] at this
      exact mul_le_mul_of_nonneg_left this hx.le
  have half := (id0.div_const 2).mul tG
  have all := ((((k1.neg.add tA).add (xl.mul half)).sub tB1).mul tA).sub
    ((((q.div_const 2).mul tG).add ((xl.mul tA).mul half)).sub ((id0.mul tB).mul half))
  have z : (-1 + 1 + 0*(0/2*(((0+1 : ℕ) : ℝ)*ci (0+1))) - 0)*1 - (0/2*(((0+1 : ℕ) : ℝ)*ci (0+1)) + 0*1*(0/2*(((0+1 : ℕ) : ℝ)*ci (0+1))) -
      0*0*(0/2*(((0+1 : ℕ) : ℝ)*ci (0+1)))) = (0:ℝ) := by ring
  rw [z] at all
  refine all.congr fun x => ?_
  have s : A1 x = x*(x/2*ser (fun k => ((k+1 : ℕ) : ℝ)*ci (k+1)) (x^2/4)) := by
    unfold A1
    rw [ser_shift ci_small' (by unfold θ; simp)]
    unfold θ; ring
  unfold wr D1 D0
  rw [s]
  ring

/-- **The series.** `K_0 x = -log (x/2)*I_0 x + Σ (1 + ... + 1/k)*(x²/4)^k/(k!)² + c*I_0 x`. The constant is `-γ`, but only
its value from the point 2 is used. -/
noncomputable def cK : ℝ := D0 2/A 2

theorem series {x : ℝ} (hx : 0 < x) : D0 x = cK*A x ∧ D1 x = cK*A1 x := by
  have w0 {y : ℝ} (hy : 0 < y) : wr y = 0 := by
    have : Tendsto wr (𝓝[>] 0) (𝓝 (wr y)) :=
      tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun z hz => (const_of (fun _ h => hasDerivAt_wr h) hy hz))
    exact tendsto_nhds_unique this wr_tends
  have d (y : ℝ) (hy : 0 < y) : HasDerivAt (fun y => D0 y/A y) 0 y := by
    refine ((hasDerivAt_D0 hy).div (hasDerivAt_A hy.ne') (A_pos y).ne').congr_deriv ?_
    have := w0 hy
    unfold wr at this
    have y0 := hy.ne'
    rw [show D1 y/y*A y - D0 y*(A1 y/y) = (D1 y*A y - D0 y*A1 y)/y by ring, this, zero_div, zero_div]
  have e : D0 x/A x = cK := const_of d hx two_pos
  have a := (A_pos x).ne'
  have e : D0 x = cK*A x := (div_eq_iff a).mp e
  refine ⟨e, ?_⟩
  have := w0 hx
  unfold wr at this
  rw [e] at this
  exact mul_right_cancel₀ a (by linarith)

/-- The coefficients of `K_0 + log (x/2)*I_0` in `x²/4`, and of `2*(K_1 - 1/x - log (x/2)*I_1)/x`. -/
noncomputable def cr0 (k : ℕ) : ℝ := (cK + har k)/(k.factorial:ℝ)^2
noncomputable def cr1 (k : ℕ) : ℝ := (1/(k+1) - 2*cK - 2*har (k+1))/((k+1)*(k.factorial:ℝ)^2)

theorem K0_series {x : ℝ} (hx : 0 < x) : besselK 0 x = ser cr0 (x^2/4) - log (x/2)*besselI 0 x := by
  have s := (series hx).1
  have e : ser cr0 (x^2/4) = cK*A x + B x := by
    unfold A B ser
    rw [← tsum_mul_left, ← ((ci_small.summable _).mul_left cK).tsum_add (cs_small.summable _)]
    exact tsum_congr fun k => by unfold cr0 ci cs; ring
  rw [e, ← A_eq]
  unfold D0 at s
  linarith

theorem K1_series {x : ℝ} (hx : 0 < x) : besselK 1 x = 1/x + log (x/2)*besselI 1 x + x/4*ser cr1 (x^2/4) := by
  have s := (series hx).2
  have s0 := ci_small.summable (x^2/4)
  have h0 : ser ci (x^2/4) = 1 + x^2/4*ser (fun k => ci (k+1)) (x^2/4) := by
    unfold ser
    rw [s0.tsum_eq_zero_add, ← tsum_mul_left]
    congr 1
    · unfold ci; simp
    · exact tsum_congr fun k => by ring
  have sh : Small (fun k => ci (k+1)) 1 := fun k => (ci_small (k+1)).trans (by
    have a := fact_pos k
    refine div_le_div_of_nonneg_left zero_le_one a ?_
    rw [fact_step]; nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
  have e : A x - B1 x - cK*A1 x = 1 + x^2/4*ser cr1 (x^2/4) := by
    unfold A B1 A1
    rw [h0, ser_shift ci_small' (by unfold θ; simp), ser_shift cs_small' (by unfold θ; simp)]
    have t1 := sh.summable (x^2/4)
    have t2 := (cs_small.next.summable (x^2/4)).mul_left 2
    have t3 := (ci_small.next.summable (x^2/4)).mul_left (2*cK)
    have k : ser cr1 (x^2/4) = ser (fun k => ci (k+1)) (x^2/4) - 2*ser (fun k => θ cs (k+1)) (x^2/4) -
        2*cK*ser (fun k => θ ci (k+1)) (x^2/4) := by
      unfold ser θ
      rw [← tsum_mul_left, ← tsum_mul_left, ← t1.tsum_sub t2, ← (t1.sub t2).tsum_sub t3]
      refine tsum_congr fun k => ?_
      have := fact_pos k
      unfold cr1 ci cs
      rw [fact_step]; push_cast; field_simp; ring
    rw [k]; ring
  unfold D1 at s
  have key : x*besselK 1 x = 1 + x^2/4*ser cr1 (x^2/4) + log (x/2)*A1 x := by linarith
  have : besselK 1 x = (1 + x^2/4*ser cr1 (x^2/4) + log (x/2)*A1 x)/x := by rw [← key]; field_simp
  rw [this, A1_eq]
  field_simp; ring

end AsIfReal.BesselK
