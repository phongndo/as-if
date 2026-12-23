import AsIfReal.BesselY
import AsIfReal.BesselJNear
import AsIf.MathCore.BesselYCells

/-!
The polynomials of `AsIf/MathCore/BesselYCells.lean` are the Bessel functions `Y_0` and `Y_1` below 8, up to `2^-121`.
-/

namespace AsIfReal.BesselY
open Real Set Finset AsIf AsIf.MathCore AsIf.Erf AsIf.Poly AsIf.BesselI AsIf.BesselJ AsIf.BesselY AsIfReal.Erf AsIfReal.BesselI AsIfReal.BesselJ
open AsIf.Sweep (forceNat_eq)
open AsIf.Cell (forceInts_eq)

set_option maxRecDepth 100000
set_option exponentiation.threshold 20000

/-! ### The series with the logarithm -/

/-- The harmonic weights. -/
noncomputable def wt (n j : ℕ) : ℝ := (H j + H (j+n))/2

theorem wt_bounds (n j : ℕ) : 0 ≤ wt n j ∧ wt n j ≤ j + n := by
  have a := H_bounds j
  have b := H_bounds (j+n)
  have c : (0:ℝ) ≤ n := Nat.cast_nonneg n
  unfold wt; push_cast at b; constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- `Σ (l - h_j)*w^j/(j!*(j+n)!)`. -/
noncomputable def T (n : ℕ) (l w : ℝ) : ℝ := ∑' j : ℕ, (l - wt n j)*w^j/(j.factorial*(j+n).factorial)

theorem T_tail {n I : ℕ} {l w W A : ℝ} (A1 : 1 ≤ A) (hl : |l| + n ≤ A) (hw : |w| ≤ W) (h : 4*W ≤ (I+1)*(I+1+n)) :
    (Summable fun j : ℕ => (l - wt n j)*w^j/(j.factorial*(j+n).factorial)) ∧
    |T n l w - ∑ j ∈ range I, (l - wt n j)*w^j/(j.factorial*(j+n).factorial)| ≤ 2*((A+I)*(W^I/(I.factorial*(I+n).factorial))) := by
  have W0 : 0 ≤ W := (abs_nonneg _).trans hw
  have A0 : 0 < A := by linarith
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have size (j : ℕ) : ‖(l - wt n j)*w^j/(j.factorial*(j+n).factorial)‖ ≤ (A+j)*(W^j/(j.factorial*(j+n).factorial)) := by
    have f1 := fact_pos j
    have f2 := fact_pos (j+n)
    have k : |l - wt n j| ≤ A + j := by
      obtain ⟨a, b⟩ := wt_bounds n j
      rw [abs_le]; constructor <;> linarith [neg_abs_le l, le_abs_self l, (Nat.cast_nonneg j : (0:ℝ) ≤ j)]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos (mul_pos f1 f2), mul_div_assoc]
    exact mul_le_mul k (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hw _) (mul_pos f1 f2).le) (by positivity) (by positivity)
  obtain ⟨u, hu⟩ : ∃ u, u = (A+I)*(W^I/(I.factorial*(I+n).factorial)) := ⟨_, rfl⟩
  rw [← hu]
  have step : ∀ j : ℕ, (A+((j+I : ℕ) : ℝ))*(W^(j+I)/((j+I).factorial*(j+I+n).factorial)) ≤ u*(1/2)^j := fun j => by
    induction j with
    | zero => rw [hu]; simp
    | succ j ih =>
      have h1 := fact_pos (j+I)
      have h2 := fact_pos (j+I+n)
      have j0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
      have I0 : (0:ℝ) ≤ I := Nat.cast_nonneg I
      have e : W^(j+1+I)/((j+1+I).factorial*(j+1+I+n).factorial) =
          W^(j+I)/((j+I).factorial*(j+I+n).factorial)*(W/((j+I+1)*(j+I+n+1))) := by
        rw [show j+1+I = j+I+1 by omega, show j+I+1+n = (j+I+n)+1 by omega, Nat.factorial_succ (j+I),
          Nat.factorial_succ (j+I+n), pow_succ]
        push_cast
        have h3 : ((j:ℝ)+I+1) ≠ 0 := by positivity
        have h4 : ((j:ℝ)+I+n+1) ≠ 0 := by positivity
        field_simp
      have q1 : W/(((j:ℝ)+I+1)*(j+I+n+1)) ≤ 1/4 := by
        rw [div_le_iff₀ (by positivity)]
        have : ((I:ℝ)+1)*(I+1+n) ≤ (j+I+1)*(j+I+n+1) := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        linarith
      have q2 : A+((j+1+I : ℕ) : ℝ) ≤ 2*(A+((j+I : ℕ) : ℝ)) := by push_cast; linarith
      have q : (A+((j+1+I : ℕ) : ℝ))*(W/(((j:ℝ)+I+1)*(j+I+n+1))) ≤ (A+((j+I : ℕ) : ℝ))*(1/2) := by
        have := mul_le_mul q2 q1 (by positivity) (by positivity)
        linarith
      rw [e, pow_succ]
      have X0 : 0 ≤ W^(j+I)/((j+I).factorial*(j+I+n).factorial) := by positivity
      generalize W^(j+I)/((j+I).factorial*(j+I+n).factorial) = X at *
      have k1 := mul_le_mul_of_nonneg_left q X0
      have k2 := mul_le_mul_of_nonneg_right ih (show (0:ℝ) ≤ 1/2 by norm_num)
      calc _ = X*((A+((j+1+I : ℕ) : ℝ))*(W/(((j:ℝ)+I+1)*(j+I+n+1)))) := by ring
        _ ≤ X*((A+((j+I : ℕ) : ℝ))*(1/2)) := k1
        _ = (A+((j+I : ℕ) : ℝ))*X*(1/2) := by ring
        _ ≤ u*(1/2)^j*(1/2) := k2
        _ = _ := by ring
  have g := hasSum_geometric_two.mul_left u
  rw [mul_comm u 2] at g
  have b (j : ℕ) := (size (j+I)).trans (step j)
  have sm : Summable fun j : ℕ => (l - wt n j)*w^j/(j.factorial*(j+n).factorial) :=
    (summable_nat_add_iff I).mp (.of_norm_bounded g.summable b)
  refine ⟨sm, ?_⟩
  unfold T
  rw [← sm.sum_add_tsum_nat_add I, add_sub_cancel_left, ← Real.norm_eq_abs]
  exact tsum_of_norm_bounded g b

theorem Y_series {n : ℕ} (hn : n ≤ 1) {x : ℝ} (hx : 0 < x) : besselY n x =
    2/π*((x/2)^n*T n (log (x/2) + eulerMascheroniConstant) (-(x^2/4)) - cond (Nat.beq n 0) 0 (1/x)) := by
  obtain ⟨l, hl⟩ : ∃ l, l = log (x/2) + eulerMascheroniConstant := ⟨_, rfl⟩
  have s1 := (BesselI.summable n (-(x^2/4))).mul_left l
  have s2 : Summable fun j : ℕ => wt n j*(-(x^2/4))^j/(j.factorial*(j+n).factorial) := by
    obtain ⟨I, hI⟩ := exists_nat_ge (4 * |-(x^2/4)|)
    have I0 : (0:ℝ) ≤ I := Nat.cast_nonneg I
    have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have := (T_tail (n := n) (I := I) (l := 0) (A := 1+n) (by linarith) (by rw [abs_zero]; linarith) (le_refl |-(x^2/4)|)
      (by nlinarith [mul_nonneg I0 n0, mul_nonneg I0 I0])).1.neg
    exact this.congr fun j => by ring
  have t : T n l (-(x^2/4)) = l*BesselI.F n (-(x^2/4)) - ∑' j : ℕ, wt n j*(-(x^2/4))^j/(j.factorial*(j+n).factorial) := by
    unfold T BesselI.F
    rw [← tsum_mul_left, ← s1.tsum_sub s2]
    exact tsum_congr fun j => by ring
  have h : ∑' k : ℕ, (-1)^k*((harmonic k : ℝ) + (harmonic (k+n) : ℝ))*(x/2)^(2*k+n)/(k.factorial*(k+n).factorial) =
      (x/2)^n*(2*∑' j : ℕ, wt n j*(-(x^2/4))^j/(j.factorial*(j+n).factorial)) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    unfold wt H
    rw [show -(x^2/4) = (-1)*(x/2)^2 by ring, mul_pow, ← pow_mul, pow_add]; ring
  unfold besselY
  rw [h, besselJ_eq, ← hl, t]
  generalize BesselI.F n (-(x^2/4)) = f
  generalize ∑' j : ℕ, wt n j*(-(x^2/4))^j/(j.factorial*(j+n).factorial) = g
  interval_cases n
  · rw [Finset.sum_range_zero, show Nat.beq 0 0 = true from rfl, Bool.cond_true]; ring
  · rw [Finset.sum_range_one, show Nat.beq 1 0 = false from rfl, Bool.cond_false]
    simp only [pow_one, pow_zero, Nat.sub_self, Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    field_simp
    ring

/-! ### The coefficients -/

theorem floor_frac {M q : ℕ} (hM : 0 < M) (hq : 0 < q) : |((M/q : ℕ) : ℝ)/M - 1/q| ≤ 1/M := by
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  have q0 : (0:ℝ) < q := by exact_mod_cast hq
  have a : ((M/q : ℕ) : ℝ)*q ≤ M := by exact_mod_cast Nat.div_mul_le_self M q
  have b : (M:ℝ) < ((M/q : ℕ) : ℝ)*q + q := by exact_mod_cast Nat.lt_div_mul_add hq
  generalize ((M/q : ℕ) : ℝ) = c at *
  have k : |c*q - M| ≤ q := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [show c/M - 1/q = (c*q - M)/(M*q) by field_simp, abs_div, abs_of_pos (mul_pos M0 q0), div_le_div_iff₀ (mul_pos M0 q0) M0]
  have := mul_le_mul_of_nonneg_right k M0.le
  linarith

theorem floor150 {q : ℕ} (hq : 0 < q) : |((2^150/q : ℕ) : ℝ)/2^150 - 1/q| ≤ 1/2^150 := by
  have h := floor_frac (M := 2^150) (by positivity) hq
  rw [Nat.cast_pow, Nat.cast_ofNat] at h; exact h

/-- One more term of a list of coefficients `σ*Σ (-v)^i/q_i`. -/
theorem list_step {c q σ v r s N : ℝ} (hc : |c - 1/q| ≤ 1/2^150) (hσ : |σ| ≤ 1) (hv : |v| ≤ 1) (hr : |r - -σ*s| ≤ N/2^150) :
    |σ*c + v*r - σ*(1/q + (-v)*s)| ≤ (N+1)/2^150 := by
  rw [show σ*c + v*r - σ*(1/q + (-v)*s) = σ*(c - 1/q) + v*(r - -σ*s) by ring]
  have a := unit_mul hσ hc
  have b := unit_mul hv hr
  have := abs_add_le (σ*(c - 1/q)) (v*(r - -σ*s))
  rw [add_div]; linarith

theorem logTail_near {t : ℕ} (t0 : 0 < t) {v : ℝ} (hv : |v| ≤ 1) (n : ℕ) : ∀ (j : ℕ) (σ : ℤ), 1 ≤ j → |(σ:ℝ)| ≤ 1 →
    |ev (logTail t n j (t^j) σ) v/2^150 - σ*∑ i ∈ range n, (-v)^i/(((j+i : ℕ) : ℝ)*(t:ℝ)^(j+i))| ≤ (n:ℝ)/2^150 := by
  induction n with
  | zero => intro j σ _ _; simp [logTail, ev]
  | succ n ih =>
    intro j σ hj hσ
    have q0 : 0 < j*t^j := Nat.mul_pos hj (Nat.pow_pos t0)
    have fl := floor150 q0
    have r := ih (j+1) (-σ) (by omega) (by rw [Int.cast_neg, abs_neg]; exact hσ)
    have S : ∑ i ∈ range (n+1), (-v)^i/(((j+i : ℕ) : ℝ)*(t:ℝ)^(j+i)) =
        1/((j*t^j : ℕ) : ℝ) + (-v)*∑ i ∈ range n, (-v)^i/(((j+1+i : ℕ) : ℝ)*(t:ℝ)^(j+1+i)) := by
      rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
      congr 1
      · rw [Nat.add_zero, pow_zero, Nat.cast_mul, Nat.cast_pow]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [show j+1+i = j+(i+1) by omega, pow_succ]; ring
    rw [S, logTail, ← pow_succ, ev]
    generalize 2^150/(j*t^j) = c at fl ⊢
    push_cast at fl r ⊢
    have := list_step fl hσ hv r
    refine le_trans (le_of_eq ?_) this
    congr 1; ring

theorem recTail_near {t : ℕ} (t0 : 0 < t) {v : ℝ} (hv : |v| ≤ 1) (n : ℕ) : ∀ (j : ℕ) (σ : ℤ), |(σ:ℝ)| ≤ 1 →
    |ev (recTail t n (t^j) σ) v/2^150 - σ*∑ i ∈ range n, (-v)^i/(t:ℝ)^(j+i)| ≤ (n:ℝ)/2^150 := by
  induction n with
  | zero => intro j σ _; simp [recTail, ev]
  | succ n ih =>
    intro j σ hσ
    have fl := floor150 (Nat.pow_pos t0 : 0 < t^j)
    have r := ih (j+1) (-σ) (by rw [Int.cast_neg, abs_neg]; exact hσ)
    have S : ∑ i ∈ range (n+1), (-v)^i/(t:ℝ)^(j+i) = 1/((t^j : ℕ) : ℝ) + (-v)*∑ i ∈ range n, (-v)^i/(t:ℝ)^(j+1+i) := by
      rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]
      congr 1
      · rw [Nat.add_zero, pow_zero, Nat.cast_pow]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [show j+1+i = j+(i+1) by omega, pow_succ]; ring
    rw [S, recTail, ← pow_succ, ev]
    generalize 2^150/t^j = c at fl ⊢
    push_cast at fl r ⊢
    have := list_step fl hσ hv r
    refine le_trans (le_of_eq ?_) this
    congr 1; ring

theorem terms_small {t : ℕ} (ht : t = 5 ∨ t = 7) : (1/(t:ℝ))^(BesselY.terms t+1)/(1-1/t) ≤ 1/2^141 ∧ (BesselY.terms t : ℝ) ≤ 60 := by
  rcases ht with rfl | rfl <;> norm_num [BesselY.terms]

/-- `log (1+v/t)`. -/
theorem log_near {t : ℕ} (ht : t = 5 ∨ t = 7) {v : ℝ} (hv : |v| ≤ 1) :
    |v*(ev (logTail t (BesselY.terms t) 1 t 1) v/2^150) - log (1+v/t)| ≤ 60/2^150 + 1/2^141 := by
  have t5 : (5:ℝ) ≤ t := by rcases ht with rfl | rfl <;> norm_num
  have t0 : (0:ℝ) < t := by linarith
  obtain ⟨s1, s2⟩ := terms_small ht
  have a := logTail_near (t := t) (by omega) hv (BesselY.terms t) 1 1 le_rfl (by simp)
  rw [pow_one, Int.cast_one, one_mul] at a
  have x1 : |-(v/t)| ≤ 1/t := by rw [abs_neg, abs_div, abs_of_pos t0]; exact div_le_div_of_nonneg_right hv t0.le
  have t1 : (1:ℝ)/t ≤ 1/5 := one_div_le_one_div_of_le (by norm_num) t5
  have h := abs_log_sub_add_sum_range_le (show |-(v/t)| < 1 by linarith) (BesselY.terms t)
  have h2 : |-(v/t)|^(BesselY.terms t+1)/(1 - |-(v/t)|) ≤ 1/2^141 := by
    refine le_trans ?_ s1
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) x1 _) (by linarith) (by linarith)
  have e : ∑ i ∈ range (BesselY.terms t), (-(v/t))^(i+1)/((i:ℝ)+1) = -(v*∑ i ∈ range (BesselY.terms t), (-v)^i/(((1+i : ℕ) : ℝ)*(t:ℝ)^(1+i))) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ((i:ℝ)+1) ≠ 0 := by positivity
    rw [show -(v/t) = -v/t by ring, div_pow, Nat.add_comm 1 i, pow_succ (-v)]
    push_cast; field_simp
  rw [e, show 1 - -(v/(t:ℝ)) = 1+v/t by ring] at h
  have h := h.trans h2
  have b := unit_mul hv a
  generalize ∑ i ∈ range (BesselY.terms t), (-v)^i/(((1+i : ℕ) : ℝ)*(t:ℝ)^(1+i)) = S at *
  generalize ev (logTail t (BesselY.terms t) 1 t 1) v/2^150 = L at *
  have c : (BesselY.terms t : ℝ)/2^150 ≤ 60/2^150 := by gcongr
  have t3 := abs_add_le (v*(L-S)) (-(-(v*S) + log (1+v/t)))
  rw [abs_neg, show v*(L-S) + -(-(v*S) + log (1+v/t)) = v*L - log (1+v/t) + 2*(v*S) - 2*(v*S) by ring] at t3
  rw [add_sub_cancel_right] at t3
  linarith

/-- `1/(t+v)`. -/
theorem rec_near {t : ℕ} (ht : t = 5 ∨ t = 7) {v : ℝ} (hv : |v| ≤ 1) :
    |ev (recTail t (BesselY.terms t) t 1) v/2^150 - 1/(t+v)| ≤ 60/2^150 + 1/2^141 := by
  have t5 : (5:ℝ) ≤ t := by rcases ht with rfl | rfl <;> norm_num
  have t0 : (0:ℝ) < t := by linarith
  obtain ⟨s1, s2⟩ := terms_small ht
  have v1 := abs_le.mp hv
  have a := recTail_near (t := t) (by omega) hv (BesselY.terms t) 1 1 (by simp)
  rw [pow_one, Int.cast_one, one_mul] at a
  have t1 : (1:ℝ)/t ≤ 1/5 := one_div_le_one_div_of_le (by norm_num) t5
  have x1 : |-v/t| ≤ 1/t := by rw [abs_div, abs_neg, abs_of_pos t0]; exact div_le_div_of_nonneg_right hv t0.le
  have e : ∑ i ∈ range (BesselY.terms t), (-v)^i/(t:ℝ)^(1+i) - 1/(t+v) = -((-v/t)^(BesselY.terms t)/(t+v)) := by
    have g : ∀ n : ℕ, ∑ i ∈ range n, (-v)^i/(t:ℝ)^(1+i) - 1/(t+v) = -((-v/t)^n/(t+v)) := fun n => by
      have : (t:ℝ)+v ≠ 0 := by linarith
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, show ∑ i ∈ range n, (-v)^i/(t:ℝ)^(1+i) + (-v)^n/(t:ℝ)^(1+n) - 1/(t+v) =
          (∑ i ∈ range n, (-v)^i/(t:ℝ)^(1+i) - 1/(t+v)) + (-v)^n/(t:ℝ)^(1+n) by ring, ih, div_pow, div_pow, pow_succ (-v), Nat.add_comm 1 n,
          pow_succ (t:ℝ)]
        field_simp; ring
    exact g _
  have h : |∑ i ∈ range (BesselY.terms t), (-v)^i/(t:ℝ)^(1+i) - 1/(t+v)| ≤ 1/2^141 := by
    rw [e, abs_neg, abs_div, abs_pow, abs_of_pos (show 0 < (t:ℝ)+v by linarith)]
    refine le_trans ?_ s1
    rw [pow_succ, mul_div_assoc]
    have p : |-v/t|^BesselY.terms t ≤ (1/(t:ℝ))^BesselY.terms t := pow_le_pow_left₀ (abs_nonneg _) x1 _
    have q : 1/((t:ℝ)+v) ≤ 1/t/(1-1/t) := by
      rw [div_div, mul_sub, mul_one, mul_one_div_cancel t0.ne']
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    rw [div_eq_mul_one_div]
    exact mul_le_mul p q (by have : 0 < (t:ℝ)+v := by linarith
                             positivity) (by positivity)
  have c : (BesselY.terms t : ℝ)/2^150 ≤ 60/2^150 := by gcongr
  exact (abs_sub_le _ (∑ i ∈ range (BesselY.terms t), (-v)^i/(t:ℝ)^(1+i)) _).trans (by linarith)

theorem consts_eq : LN2 = ln2N ∧ EULER = eulerN ∧ RATIO = ratioN := ⟨rfl, rfl, rfl⟩

theorem lnC_near {t : ℕ} (ht : t = 5 ∨ t = 7) : |(lnC t : ℝ)/2^150 - log (t/4)| ≤ 2/2^140 := by
  have q : |(∑ i ∈ Finset.range 60, (1/5:ℚ)^(i+1)/(i+1)) - ((lnC 5 : ℤ) : ℚ)/2^150| ≤ 1/2^141 ∧
      |(LN2 : ℚ)/2^140 - (∑ i ∈ Finset.range 60, (1/8:ℚ)^(i+1)/(i+1)) - ((lnC 7 : ℤ) : ℚ)/2^150| ≤ 1/2^141 := by decide +kernel
  have q1 := (Rat.cast_le (K := ℝ)).mpr q.1
  have q2 := (Rat.cast_le (K := ℝ)).mpr q.2
  simp only [Rat.cast_abs, Rat.cast_sub, Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_add, Rat.cast_natCast, Rat.cast_intCast,
    Rat.cast_one, Rat.cast_ofNat] at q1 q2
  rcases ht with rfl | rfl
  · have h := abs_log_sub_add_sum_range_le (show |(1/5:ℝ)| < 1 by rw [abs_of_pos] <;> norm_num) 60
    rw [show (1:ℝ) - 1/5 = (((5:ℕ):ℝ)/4)⁻¹ by norm_num, log_inv, abs_of_pos (show (0:ℝ) < 1/5 by norm_num)] at h
    have e : ((1:ℝ)/5)^(60+1)/(1/5*4) ≤ 1/2^141 := by norm_num
    generalize ∑ i ∈ Finset.range 60, (1/5:ℝ)^(i+1)/((i:ℝ)+1) = s at *
    generalize log (((5:ℕ):ℝ)/4) = g at *
    have h := h.trans (show ((1:ℝ)/5)^(60+1)/(1-1/5) ≤ 1/2^141 by norm_num)
    rw [abs_le] at *
    constructor <;> linarith [h.1, h.2, q1.1, q1.2]
  · have h := abs_log_sub_add_sum_range_le (show |(1/8:ℝ)| < 1 by rw [abs_of_pos] <;> norm_num) 60
    rw [show (1:ℝ) - 1/8 = ((7:ℕ):ℝ)/4/2 by norm_num, log_div (by norm_num) (by norm_num), abs_of_pos (show (0:ℝ) < 1/8 by norm_num)] at h
    have l2 := ln2_fine
    rw [← consts_eq.1] at l2
    generalize ∑ i ∈ Finset.range 60, (1/8:ℝ)^(i+1)/((i:ℝ)+1) = s at *
    generalize log (((7:ℕ):ℝ)/4) = g at *
    have h := h.trans (show ((1:ℝ)/8)^(60+1)/(1-1/8) ≤ 1/2^141 by norm_num)
    rw [abs_le] at *
    constructor <;> linarith [h.1, h.2, q2.1, q2.2, l2.1, l2.2]

/-- The input of the cell `(s, t)`. -/
noncomputable def arg (s t : ℕ) (v : ℝ) : ℝ := (t+v)/2^s

theorem arg_pos {t : ℕ} (ht : t = 5 ∨ t = 7) {v : ℝ} (hv : |v| ≤ 1) : 4 ≤ (t:ℝ)+v ∧ (t:ℝ)+v ≤ 8 := by
  have := abs_le.mp hv
  rcases ht with rfl | rfl <;> push_cast <;> constructor <;> linarith

theorem log_arg {s t : ℕ} (ht : t = 5 ∨ t = 7) {v : ℝ} (hv : |v| ≤ 1) :
    log (arg s t v/2) = log (t/4) + log (1+v/t) - (s-1)*log 2 := by
  have t0 : (0:ℝ) < t := by rcases ht with rfl | rfl <;> norm_num
  obtain ⟨p1, -⟩ := arg_pos ht hv
  have p : 0 < 1+v/(t:ℝ) := by rw [show 1+v/(t:ℝ) = (t+v)/t by field_simp]; exact div_pos (by linarith) t0
  rw [show arg s t v/2 = (t/4)*(1+v/t)*2/2^s by unfold arg; field_simp; ring, log_div (by positivity) (by positivity),
    log_mul (by positivity) (by norm_num), log_mul (by positivity) p.ne', log_pow]
  ring

theorem logL_near {s t : ℕ} (ht : t = 5 ∨ t = 7) {v : ℝ} (hv : |v| ≤ 1) :
    |ev (logL t s) v/2^150 - (log (arg s t v/2) + eulerMascheroniConstant)| ≤ ((s:ℝ)+20)/2^140 := by
  have a := log_near ht hv
  have b := lnC_near ht
  have c := euler_near
  have d := ln2_fine
  rw [← consts_eq.1] at d
  rw [← consts_eq.2.1] at c
  have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have m : |((s:ℝ)-1)*(log 2 - (LN2:ℝ)/2^140)| ≤ ((s:ℝ)+1)*(1/2^140) := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩) d (abs_nonneg _) (by linarith)
  rw [log_arg ht hv, logL, ev]
  push_cast
  generalize ev (logTail t (BesselY.terms t) 1 t 1) v = L at *
  generalize log (1+v/(t:ℝ)) = g1 at *
  generalize log ((t:ℝ)/4) = g2 at *
  generalize log 2 = g3 at *
  generalize (lnC t : ℝ) = l1 at *
  generalize (LN2 : ℝ) = l2 at *
  generalize (EULER : ℝ) = l3 at *
  generalize eulerMascheroniConstant = g4 at *
  rw [show (l1 + 1024*(l3 - ((s:ℝ)-1)*l2) + v*L)/2^150 - (g2 + g1 - ((s:ℝ)-1)*g3 + g4) =
    (v*(L/2^150) - g1) + (l1/2^150 - g2) - (g4 - l3/2^140) + ((s:ℝ)-1)*(g3 - l2/2^140) by ring]
  have t1 := abs_add_le ((v*(L/2^150) - g1) + (l1/2^150 - g2) - (g4 - l3/2^140)) (((s:ℝ)-1)*(g3 - l2/2^140))
  have t2 := abs_sub ((v*(L/2^150) - g1) + (l1/2^150 - g2)) (g4 - l3/2^140)
  have t3 := abs_add_le (v*(L/2^150) - g1) (l1/2^150 - g2)
  have k : (60:ℝ)/2^150 + 1/2^141 ≤ 1/2^140 := by norm_num
  have k2 : (1:ℝ)/2^136 = 16/2^140 := by norm_num
  have k3 : ((s:ℝ)+20)/2^140 = 1/2^140 + 2/2^140 + 16/2^140 + (s+1)*(1/2^140) := by ring
  rw [k3]; linarith

theorem hN_near (k : ℕ) : |(hN k : ℝ)/2^150 - H k| ≤ (k:ℝ)/2^150 := by
  induction k with
  | zero => simp [hN, H_zero]
  | succ k ih =>
    have fl := floor_frac (M := 2^150) (q := k+1) (by positivity) (by omega)
    rw [hN, H_succ]
    push_cast at fl ⊢
    generalize (((2^150/(k+1) : ℕ)) : ℝ) = a at *
    have t := abs_add_le ((hN k : ℝ)/2^150 - H k) (a/2^150 - 1/((k:ℝ)+1))
    rw [show ((hN k : ℝ) + a)/2^150 - (H k + 1/((k:ℝ)+1)) = ((hN k : ℝ)/2^150 - H k) + (a/2^150 - 1/((k:ℝ)+1)) by ring, add_div]
    linarith

theorem wt_near (n i : ℕ) : |(((hN i + hN (i+n))/2 : ℕ) : ℝ)/2^150 - wt n i| ≤ ((i:ℝ)+n+1)/2^150 := by
  have a := hN_near i
  have b := hN_near (i+n)
  have d1 : 2*(((hN i + hN (i+n))/2 : ℕ) : ℝ) ≤ hN i + hN (i+n) := by exact_mod_cast Nat.mul_div_le _ 2
  have d2 : (hN i : ℝ) + hN (i+n) ≤ 2*(((hN i + hN (i+n))/2 : ℕ) : ℝ) + 1 := by
    have : hN i + hN (i+n) ≤ 2*((hN i + hN (i+n))/2) + 1 := by omega
    exact_mod_cast this
  unfold wt
  generalize (((hN i + hN (i+n))/2 : ℕ) : ℝ) = c at *
  generalize (hN i : ℝ) = x at *
  generalize (hN (i+n) : ℝ) = y at *
  push_cast at b
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have k1 : c/2^150 ≤ x/2^150/2 + y/2^150/2 := by
    rw [show x/2^150/2 + y/2^150/2 = (x+y)/2/2^150 by ring]; gcongr; linarith
  have k2 : x/2^150/2 + y/2^150/2 ≤ c/2^150 + 1/2/2^150 := by
    rw [show x/2^150/2 + y/2^150/2 = (x+y)/2/2^150 by ring, ← add_div]; gcongr; linarith
  have k3 : ((i:ℝ)+n)/2^150 = i/2^150 + n/2^150 := add_div _ _ _
  have k4 : (0:ℝ) ≤ (n:ℝ)/2^150 := by positivity
  rw [k3] at b
  rw [show ((i:ℝ)+n+1)/2^150 = i/2^150 + n/2^150 + 1/2^150 by ring]
  generalize (n:ℝ)/2^150 = n' at *
  rw [abs_le] at *
  norm_num at *
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-! ### Horner's scheme -/

theorem ev_square (t a b : ℤ) (l : List ℤ) (v : ℝ) : ev (square t a b l) v = (t+v)^2*ev l v + (2*t+v)*a + b := by
  induction l generalizing a b with
  | nil => simp only [square, ev]; push_cast; ring
  | cons c l ih => simp only [square, ev, ih]; push_cast; ring

theorem square_length (t a b : ℤ) (l : List ℤ) : (square t a b l).length = l.length + 2 := by
  induction l generalizing a b with
  | nil => rfl
  | cons c l ih => simp only [square, List.length_cons, ih]

theorem add_length (a b : List ℤ) : (add a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [add]
  | cons x a ih => cases b with
    | nil => simp [add]
    | cons y b => simp only [add, List.length_cons, ih]; omega

theorem floorAll_length (M : ℕ) (l : List ℤ) : (floorAll M l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [floorAll, ih]

theorem step_length (A : List ℤ) (t M n i : ℕ) (r : List ℤ) : (step A t M n i r).length = max 1 (max A.length (r.length+2)) := by
  rw [step, add_length, add_length, BesselJ.scale_length, floorAll_length, square_length]; rfl

theorem step_near {A r : List ℤ} {t M n i : ℕ} (hM : 0 < M) {v : ℝ} (hv : |v| ≤ 1) (len : r.length + 2 + (i+n+1) ≤ 2^8) :
    |ev (step A t M n i r) v/2^150 - (ev A v/2^150 - wt n i + -((t+v)^2/M)/(((i:ℝ)+1)*(i+1+n))*(ev r v/2^150))| ≤ 2^8/2^150 := by
  have a := ev_floor (M := M*((i+1)*(i+1+n))) (by positivity) (square t 0 0 r) hv
  rw [ev_square, square_length] at a
  have b := wt_near n i
  rw [step, BesselI.ev_add, BesselI.ev_add, BesselI.ev_scale]
  simp only [ev]
  generalize (hN i + hN (i+n))/2 = h0 at *
  push_cast at a ⊢
  generalize ev (floorAll (M*((i+1)*(i+1+n))) (square t 0 0 r)) v = f at *
  generalize (h0 : ℝ) = h at *
  have M0 : (0:ℝ) < M := by exact_mod_cast hM
  have len : (r.length:ℝ) + 2 + (i+n+1) ≤ 2^8 := by exact_mod_cast len
  rw [show (-h + v*0 + (ev A v + -1*f))/2^150 - (ev A v/2^150 - wt n i + -(((t:ℝ)+v)^2/M)/(((i:ℝ)+1)*(i+1+n))*(ev r v/2^150)) =
    -(h/2^150 - wt n i) - (f - ((t+v)^2*ev r v + (2*t+v)*0 + 0)/(M*(((i:ℝ)+1)*(i+1+n))))/2^150 by field_simp; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_div, abs_of_pos (show (0:ℝ) < 2^150 by positivity)]
  have k : |f - ((t+v)^2*ev r v + (2*t+v)*0 + 0)/(M*(((i:ℝ)+1)*(i+1+n)))|/2^150 ≤ ((r.length:ℝ)+2)/2^150 := by gcongr
  refine (add_le_add b k).trans ?_
  rw [← add_div]; gcongr; linarith

/-- The first `i` terms. -/
noncomputable def part (n : ℕ) (a w : ℝ) (i : ℕ) : ℝ := ∑ j ∈ range i, (a - wt n j)*w^j/(j.factorial*(j+n).factorial)
noncomputable def mass (n : ℕ) (W : ℝ) (i : ℕ) : ℝ := ∑ j ∈ range i, W^j/(j.factorial*(j+n).factorial)

theorem mass_nonneg {n : ℕ} {W : ℝ} (hW : 0 ≤ W) (i : ℕ) : 0 ≤ mass n W i := Finset.sum_nonneg fun j _ => by positivity

theorem horner_near {A : List ℤ} {t M n : ℕ} (hn : n ≤ 1) (hM : 0 < M) {v W : ℝ} (hv : |v| ≤ 1) (hW : ((t:ℝ)+v)^2/M ≤ W)
    (i : ℕ) : ∀ r : List ℤ, i ≤ 40 → A.length + 2*i ≤ 200 → r.length + 2*i ≤ 200 →
    |ev (BesselY.horner A t M n i r) v/2^150 - (part n (ev A v/2^150) (-((t+v)^2/M)) i +
      (-((t+v)^2/M))^i/(i.factorial*(i+n).factorial)*(ev r v/2^150))| ≤ 2^8/2^150*mass n W i := by
  have w0 : 0 ≤ ((t:ℝ)+v)^2/M := by positivity
  have W0 : 0 ≤ W := w0.trans hW
  induction i with
  | zero =>
    intro r _ _ _
    have : ((0+n).factorial : ℝ) = 1 := by interval_cases n <;> simp
    rw [BesselY.horner, part, mass, Finset.sum_range_zero, Finset.sum_range_zero, this]; simp
  | succ i ih =>
    intro r hi ha hr
    have q := step_near (A := A) (r := r) (t := t) (M := M) (n := n) (i := i) hM hv (by omega)
    have p := ih (step A t M n i r) (by omega) (by omega) (by rw [step_length]; omega)
    rw [BesselY.horner]
    generalize ev (BesselY.horner A t M n i (step A t M n i r)) v/2^150 = h at *
    generalize ev (step A t M n i r) v/2^150 = s at *
    generalize ev A v/2^150 = a at *
    generalize ev r v/2^150 = ρ at *
    obtain ⟨w, hw⟩ : ∃ w, w = -(((t:ℝ)+v)^2/M) := ⟨_, rfl⟩
    rw [← hw] at p q ⊢
    have ww : |w| ≤ W := by rw [hw, abs_neg, abs_of_nonneg w0]; exact hW
    have f1 := fact_pos i
    have f2 := fact_pos (i+n)
    have e : part n a w (i+1) + w^(i+1)/((i+1).factorial*(i+1+n).factorial)*ρ =
        part n a w i + w^i/(i.factorial*(i+n).factorial)*(a - wt n i + w/(((i:ℝ)+1)*(i+1+n))*ρ) := by
      rw [part, Finset.sum_range_succ, ← part, show i+1+n = (i+n)+1 by omega, Nat.factorial_succ i, Nat.factorial_succ (i+n), pow_succ]
      push_cast
      have h3 : ((i:ℝ)+1) ≠ 0 := by positivity
      have h4 : ((i:ℝ)+n+1) ≠ 0 := by positivity
      have h5 : ((i:ℝ)+1+n) ≠ 0 := by positivity
      field_simp; ring
    have m : mass n W (i+1) = mass n W i + W^i/(i.factorial*(i+n).factorial) := by rw [mass, Finset.sum_range_succ, ← mass]
    rw [e, m]
    have g : |w^i/(i.factorial*(i+n).factorial)| ≤ W^i/(i.factorial*(i+n).factorial) := by
      rw [abs_div, abs_pow, abs_of_pos (mul_pos f1 f2)]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ww _) (mul_pos f1 f2).le
    have k := mul_le_mul g q (abs_nonneg _) (by positivity)
    rw [← abs_mul] at k
    generalize w^i/(i.factorial*(i+n).factorial) = c at *
    generalize W^i/(i.factorial*(i+n).factorial) = C at *
    generalize a - wt n i + w/(((i:ℝ)+1)*(i+1+n))*ρ = y at *
    have t := abs_add_le (h - (part n a w i + c*s)) (c*(s-y))
    rw [show h - (part n a w i + c*s) + c*(s-y) = h - (part n a w i + c*y) by ring] at t
    linarith

/-! ### The sums of the check -/

theorem weight_eq (W : ℚ) (n : ℕ) : ∀ (k j : ℕ) (u a : ℚ), (u:ℝ) = (W:ℝ)^j/(j.factorial*(j+n).factorial) →
    ((weight W n k j u a : ℚ) : ℝ) = a + ∑ i ∈ range k, (W:ℝ)^(j+i)/((j+i).factorial*(j+i+n).factorial) := by
  intro k
  induction k with
  | zero => intro j u a _; simp [weight]
  | succ k ih =>
    intro j u a hu
    have f1 := fact_pos j
    have f2 := fact_pos (j+n)
    rw [weight, ih, Finset.sum_range_succ', Rat.cast_add, hu, Nat.add_zero]
    · have : ∀ i, j+1+i = j+(i+1) := fun i => by omega
      simp only [this]; ring_nf
    · push_cast
      rw [hu, show j+1+n = (j+n)+1 by omega, Nat.factorial_succ j, Nat.factorial_succ (j+n), pow_succ]
      push_cast
      have h3 : ((j:ℝ)+1) ≠ 0 := by positivity
      have h4 : ((j:ℝ)+n+1) ≠ 0 := by positivity
      have h5 : ((j:ℝ)+1+n) ≠ 0 := by positivity
      field_simp; ring

theorem weight_mass {n : ℕ} (hn : n ≤ 1) (W : ℚ) (I : ℕ) : ((weight W n I 0 1 0 : ℚ) : ℝ) = mass n W I := by
  rw [weight_eq W n I 0 1 0 (by interval_cases n <;> simp), mass]
  simp

theorem nextTerm_eq {n : ℕ} (hn : n ≤ 1) (W : ℚ) (I : ℕ) : ((nextTerm W n I : ℚ) : ℝ) = (W:ℝ)^I/(I.factorial*(I+n).factorial) := by
  induction I with
  | zero => interval_cases n <;> simp [nextTerm]
  | succ I ih =>
    have f1 := fact_pos I
    have f2 := fact_pos (I+n)
    rw [nextTerm]
    push_cast
    rw [ih, show I+1+n = (I+n)+1 by omega, Nat.factorial_succ I, Nat.factorial_succ (I+n), pow_succ]
    push_cast
    have h3 : ((I:ℝ)+1) ≠ 0 := by positivity
    have h4 : ((I:ℝ)+n+1) ≠ 0 := by positivity
    have h5 : ((I:ℝ)+1+n) ≠ 0 := by positivity
    field_simp; ring

theorem part_shift (n : ℕ) (a l w : ℝ) {W : ℝ} (hw : |w| ≤ W) (i : ℕ) : |part n a w i - part n l w i| ≤ |a-l| *mass n W i := by
  rw [part, part, mass, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have f1 := fact_pos j
  have f2 := fact_pos (j+n)
  rw [show (a - wt n j)*w^j/(j.factorial*(j+n).factorial) - (l - wt n j)*w^j/(j.factorial*(j+n).factorial) =
    (a-l)*(w^j/(j.factorial*(j+n).factorial)) by ring, abs_mul, abs_div, abs_pow, abs_of_pos (mul_pos f1 f2)]
  have : 0 ≤ W := (abs_nonneg _).trans hw
  gcongr

theorem part_size {n : ℕ} {l w W A : ℝ} (hl : |l| + n ≤ A) (hw : |w| ≤ W) (i : ℕ) : |part n l w i| ≤ (A+i)*mass n W i := by
  rw [part, mass, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  have f1 := fact_pos j
  have f2 := fact_pos (j+n)
  have W0 : 0 ≤ W := (abs_nonneg _).trans hw
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have ji : (j:ℝ) ≤ i := by exact_mod_cast (Finset.mem_range.mp hj).le
  have k : |l - wt n j| ≤ A + i := by
    obtain ⟨a, b⟩ := wt_bounds n j
    rw [abs_le]; constructor <;> linarith [neg_abs_le l, le_abs_self l, (Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  rw [abs_div, abs_mul, abs_pow, abs_of_pos (mul_pos f1 f2), mul_div_assoc]
  exact mul_le_mul k (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hw _) (mul_pos f1 f2).le) (by positivity)
    ((abs_nonneg _).trans k)

/-! ### The cells -/

theorem log_size {s t : ℕ} (ht : t = 5 ∨ t = 7) {v : ℝ} (hv : |v| ≤ 1) :
    |log (arg s t v/2) + eulerMascheroniConstant| ≤ s + 3 := by
  obtain ⟨p1, p2⟩ := arg_pos ht hv
  have g1 := Real.one_half_lt_eulerMascheroniConstant
  have g2 := Real.eulerMascheroniConstant_lt_two_thirds
  have l0 : 0 ≤ log 2 := log_nonneg (by norm_num)
  have l1 : log 2 ≤ 1 := by have := log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num); linarith
  have s0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have e : log (arg s t v/2) = log ((t+v)/2) - s*log 2 := by
    rw [show arg s t v/2 = (t+v)/2/2^s by unfold arg; ring, log_div (by positivity) (by positivity), log_pow]
  have a : 0 ≤ log (((t:ℝ)+v)/2) := log_nonneg (by linarith)
  have b : log (((t:ℝ)+v)/2) ≤ 2 := by
    refine (log_le_log (by linarith) (show ((t:ℝ)+v)/2 ≤ 2^2 by linarith)).trans ?_
    rw [log_pow]; push_cast; linarith
  have c : s*log 2 ≤ s := mul_le_of_le_one_right s0 l1
  have c0 : 0 ≤ s*log 2 := mul_nonneg s0 l0
  rw [e, abs_le]; constructor <;> linarith

theorem logL_length {t : ℕ} (ht : t = 5 ∨ t = 7) (s : ℕ) : (logL t s).length ≤ 61 := by
  have g : ∀ (n j p : ℕ) (σ : ℤ), (logTail t n j p σ).length = n := fun n => by
    induction n with
    | zero => intros; rfl
    | succ n ih => intro j p σ; rw [logTail, List.length_cons, ih]
  rw [logL, List.length_cons, g]
  rcases ht with rfl | rfl <;> decide

/-- **The cells.** -/
theorem cell_near {C : AsIf.BesselY.Cell} (ok : C.ok = true) : Near C.loc (besselY C.n) := by
  have el : C.loc = ⟨C.whole.take C.m, 130, 0, C.t, C.s, C.E⟩ := by unfold Cell.loc; rw [Cell.wholeF_eq]
  rw [el]
  simp only [Cell.ok, Cell.wholeF_eq, totalN_eq, Nat.add_zero, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn, ht⟩, hs⟩, hE⟩, I1⟩, I40⟩, sE⟩, hm⟩, cW⟩, c1, c2⟩, c3⟩ := ok
  refine ⟨by norm_num, hE, (List.length_take_le _ _).trans (by omega), fun x hx => ?_⟩
  change |(2:ℝ)^C.s*x - C.t| ≤ 2^0 at hx
  change |ev (C.whole.take C.m) (((2:ℝ)^C.s*x - C.t)/2^0)/2^130 - besselY C.n x/2^C.E| ≤ _
  rw [pow_zero] at hx
  rw [pow_zero, div_one]
  obtain ⟨v, hv'⟩ : ∃ v, v = (2:ℝ)^C.s*x - C.t := ⟨_, rfl⟩
  rw [← hv'] at hx ⊢
  have S0 : (0:ℝ) < 2^C.s := by positivity
  have E0 : (0:ℝ) < 2^C.E := by positivity
  have xe : x = arg C.s C.t v := by unfold arg; rw [hv']; field_simp; ring
  obtain ⟨p1, p2⟩ := arg_pos ht hx
  have x0 : 0 < x := by rw [xe]; unfold arg; exact div_pos (by linarith) S0
  have Ys := Y_series hn x0
  -- The series.
  obtain ⟨l, hl⟩ : ∃ l, l = log (x/2) + eulerMascheroniConstant := ⟨_, rfl⟩
  rw [← hl] at Ys
  obtain ⟨W, hW⟩ : ∃ W : ℚ, W = 16/4^C.s := ⟨_, rfl⟩
  have Wr : (W:ℝ) = 16/4^C.s := by rw [hW]; push_cast; rfl
  rw [← hW] at cW c1 c2
  have we : -(x^2/4) = -(((C.t:ℝ)+v)^2/((4^(C.s+1) : ℕ) : ℝ)) := by
    rw [xe]; unfold arg; push_cast
    rw [div_pow, ← pow_mul, Nat.mul_comm C.s 2, pow_mul, pow_succ]; norm_num; field_simp; exact pow_succ _ _
  have w1 : ((C.t:ℝ)+v)^2/((4^(C.s+1) : ℕ) : ℝ) ≤ W := by
    rw [Wr]; push_cast; rw [pow_succ (4:ℝ) C.s, div_le_div_iff₀ (by positivity) (by positivity)]
    have : ((C.t:ℝ)+v)^2 ≤ 64 := by nlinarith
    have F0 : (0:ℝ) < 4^C.s := by positivity
    nlinarith
  have w2 : |-(x^2/4)| ≤ (W:ℝ) := by rw [we, abs_neg, abs_of_nonneg (by positivity)]; exact w1
  have W0 : (0:ℝ) ≤ W := (abs_nonneg _).trans w2
  have ls : |l| + (C.n:ℝ) ≤ C.s + 4 := by
    have := log_size (s := C.s) ht hx
    rw [← xe, ← hl] at this
    have : (C.n:ℝ) ≤ 1 := by exact_mod_cast hn
    linarith
  have s0 : (0:ℝ) ≤ C.s := Nat.cast_nonneg _
  have cW : 4*(W:ℝ) ≤ ((C.I:ℝ)+1)*(C.I+1+C.n) := by
    have := (Rat.cast_le (K := ℝ)).mpr cW
    push_cast at this; exact this
  obtain ⟨-, tail⟩ := T_tail (n := C.n) (I := C.I) (by linarith) ls w2 cW
  rw [← nextTerm_eq hn] at tail
  change |T C.n l _ - part C.n l _ C.I| ≤ _ at tail
  have B0 := mass_nonneg (n := C.n) W0 C.I
  have size := part_size (n := C.n) ls w2 C.I
  -- Horner's scheme.
  have lA := logL_length ht C.s
  have h := horner_near (A := logL C.t C.s) hn (by positivity : 0 < 4^(C.s+1)) hx w1 C.I [] I40 (by omega) (by simp; omega)
  rw [← we] at h
  simp only [ev, zero_div, mul_zero, add_zero] at h
  have a := logL_near (s := C.s) ht hx
  rw [← xe, ← hl] at a
  have sh := part_shift C.n (ev (logL C.t C.s) v/2^150) l (-(x^2/4)) w2 C.I
  have sh := sh.trans (mul_le_mul_of_nonneg_right a B0)
  obtain ⟨r, hr⟩ : ∃ r, r = BesselY.horner (logL C.t C.s) C.t (4^(C.s+1)) C.n C.I [] := ⟨_, rfl⟩
  rw [← hr] at h
  obtain ⟨half, hh⟩ : ∃ q : ℝ, q = (C.half : ℝ) := ⟨_, rfl⟩
  have c1 : half*(((C.s:ℝ)+22)/2^140*mass C.n W C.I + 2*(C.s+4+C.I)*(nextTerm W C.n C.I : ℝ)) ≤ 1/2^125 := by
    have := (Rat.cast_le (K := ℝ)).mpr c1
    push_cast at this
    rw [weight_mass hn, ← hh] at this
    exact this
  have c2 : half*(((C.s:ℝ)+4+C.I)*(mass C.n W C.I + 1)) ≤ 2^15 := by
    have := (Rat.cast_le (K := ℝ)).mpr c2
    push_cast at this
    rw [weight_mass hn, ← hh] at this
    exact this
  have hx2 : |(x/2)^C.n| ≤ half ∧ half ≤ 4 ∧ 0 < half := by
    rw [hh, Cell.half]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with e | e
    · rw [e, show Nat.beq 0 0 = true from rfl, Bool.cond_true]; norm_num
    · rw [e, show Nat.beq 1 0 = false from rfl, Bool.cond_false, pow_one, abs_of_pos (by positivity), xe]
      unfold arg
      push_cast
      refine ⟨?_, ?_, by positivity⟩
      · rw [div_div, mul_comm, ← div_div]; gcongr; linarith
      · rw [div_le_iff₀ S0]; have : (1:ℝ) ≤ 2^C.s := one_le_pow₀ (by norm_num); linarith
  obtain ⟨hx2, h4, half0⟩ := hx2
  generalize T C.n l (-(x^2/4)) = Tn at *
  generalize part C.n l (-(x^2/4)) C.I = P1 at *
  generalize part C.n (ev (logL C.t C.s) v/2^150) (-(x^2/4)) C.I = P2 at *
  generalize mass C.n W C.I = B at *
  have N0 : (0:ℝ) ≤ (nextTerm W C.n C.I : ℝ) := by rw [nextTerm_eq hn]; positivity
  generalize (nextTerm W C.n C.I : ℝ) = N at *
  have I0 : (0:ℝ) ≤ C.I := Nat.cast_nonneg _
  -- The sum for the function.
  have near : |ev r v/2^150 - Tn| ≤ ((C.s:ℝ)+22)/2^140*B + 2*(C.s+4+C.I)*N := by
    have t1 := abs_sub_le (ev r v/2^150) P2 Tn
    have t2 := abs_sub_le P2 P1 Tn
    rw [abs_sub_comm P1] at t2
    have k : (2:ℝ)^8/2^150*B + (C.s+20)/2^140*B ≤ (C.s+22)/2^140*B := by
      rw [← add_mul]; refine mul_le_mul_of_nonneg_right ?_ B0
      rw [show ((C.s:ℝ)+22)/2^140 = 2/2^140 + (C.s+20)/2^140 by ring]
      norm_num
    linarith
  have near2 : |(x/2)^C.n*(ev r v/2^150 - Tn)| ≤ 1/2^125 := by
    rw [abs_mul]
    refine le_trans (mul_le_mul hx2 near (abs_nonneg _) half0.le) c1
  have big : |(x/2)^C.n*Tn| ≤ 2^15 + 1/2^125 := by
    have t := abs_add_le P1 (Tn - P1)
    rw [add_sub_cancel] at t
    rw [abs_mul]
    refine (mul_le_mul hx2 (t.trans (add_le_add size tail)) (abs_nonneg _) half0.le).trans ?_
    have n1 : half*(2*((C.s+4+C.I)*N)) ≤ 1/2^125 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ half0.le) c1
      have : 0 ≤ ((C.s:ℝ)+22)/2^140*B := by positivity
      linarith
    have n2 : half*((C.s+4+C.I)*B) ≤ 2^15 := by
      refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) half0.le) c2
      linarith
    rw [mul_add]; linarith
  -- The function in units of `2^E`.
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = (x/2)^C.n*Tn - cond (Nat.beq C.n 0) 0 (1/x) := ⟨_, rfl⟩
  rw [← hZ] at Ys
  have mid : ∃ Q h : ℝ, h ≤ 16*2^C.E ∧ |Q - Z| ≤ 1/2^125 + h/2^138 ∧ |Q| ≤ 2^15 + 1 + h ∧
      ev (scale (RATIO : ℕ) (C.sum r)) v/((2^(cond (Nat.beq C.n 0) (160+C.E) (161+C.s+C.E)) : ℕ) : ℝ) = 2^130*(RATIO/2^140*Q/2^C.E) := by
    rw [BesselI.ev_scale]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with e | e
    · rw [e, show Nat.beq 0 0 = true from rfl, Bool.cond_true] at hZ ⊢
      rw [pow_zero, one_mul, sub_zero] at hZ
      rw [e, pow_zero, one_mul] at near2 big
      refine ⟨ev r v/2^150, 0, by positivity, by rw [hZ]; simpa using near2, ?_, ?_⟩
      · have t := abs_add_le Tn (ev r v/2^150 - Tn)
        rw [add_sub_cancel] at t
        linarith [show (1:ℝ)/2^125 + 1/2^125 ≤ 1 by norm_num]
      · rw [Cell.sum, e, show Nat.beq 0 0 = true from rfl, Bool.cond_true]
        push_cast; rw [pow_add]; field_simp
    · have sE : C.s ≤ C.E + 4 := by omega
      rw [e, show Nat.beq 1 0 = false from rfl, Bool.cond_false] at hZ ⊢
      rw [pow_one] at hZ
      rw [e, pow_one] at near2 big
      have rc := rec_near ht hx
      have ix : 1/x = 2^C.s*(1/(C.t+v)) := by rw [xe]; unfold arg; field_simp
      have i4 : 1/((C.t:ℝ)+v) ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) p1
      have i0 : 0 < 1/((C.t:ℝ)+v) := by have : 0 < (C.t:ℝ)+v := by linarith
                                        positivity
      have S1 : (2:ℝ)^C.s ≤ 16*2^C.E := by
        calc (2:ℝ)^C.s ≤ 2^(C.E+4) := pow_le_pow_right₀ (by norm_num) sE
          _ = _ := by rw [pow_add]; ring
      obtain ⟨R1, hR⟩ : ∃ R1, R1 = ev (recTail C.t (terms C.t) C.t 1) v/2^150 := ⟨_, rfl⟩
      rw [← hR] at rc
      have d : |x/2*(ev r v/2^150) - 2^C.s*R1 - Z| ≤ 1/2^125 + 2^C.s/2^138 := by
        rw [hZ, ix, show x/2*(ev r v/2^150) - 2^C.s*R1 - (x/2*Tn - 2^C.s*(1/(C.t+v))) =
          x/2*(ev r v/2^150 - Tn) - 2^C.s*(R1 - 1/(C.t+v)) by ring]
        refine (abs_sub _ _).trans (add_le_add near2 ?_)
        rw [abs_mul, abs_of_pos S0, div_eq_mul_one_div ((2:ℝ)^C.s) (2^138)]
        exact mul_le_mul_of_nonneg_left (rc.trans (by norm_num)) S0.le
      refine ⟨x/2*(ev r v/2^150) - 2^C.s*R1, 2^C.s, S1, d, ?_, ?_⟩
      · have zb : |Z| ≤ 2^15 + 1/2^125 + 2^C.s*(1/4) := by
          rw [hZ, ix]
          refine (abs_sub _ _).trans (add_le_add big ?_)
          rw [abs_mul, abs_of_pos S0, abs_of_pos i0]
          exact mul_le_mul_of_nonneg_left i4 S0.le
        have t := abs_add_le Z (x/2*(ev r v/2^150) - 2^C.s*R1 - Z)
        rw [add_sub_cancel] at t
        have k1 : (2:ℝ)^C.s/2^138 ≤ 2^C.s*(1/4) := by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (by norm_num) S0.le
        linarith [show (1:ℝ)/2^125 + 1/2^125 ≤ 1 by norm_num]
      · rw [Cell.sum, e, show Nat.beq 1 0 = false from rfl, Bool.cond_false, BesselI.ev_add, BesselI.ev_scale, BesselI.ev_times, hR, xe]
        unfold arg
        push_cast
        rw [show 161+C.s+C.E = 161+(C.s+C.E) by omega, pow_add (2:ℝ) 161, pow_add (2:ℝ) C.s, pow_succ, pow_mul']
        field_simp; ring
  obtain ⟨Q, q, q1, q2, q3, q4⟩ := mid
  have G1 : (1:ℝ) ≤ 2^C.E := one_le_pow₀ (by norm_num)
  have fl := ev_floor (M := 2^(cond (Nat.beq C.n 0) (160+C.E) (161+C.s+C.E))) (by positivity) (scale (RATIO : ℕ) (C.sum r)) hx
  rw [q4] at fl
  have wh : C.whole = floorAll (2^(cond (Nat.beq C.n 0) (160+C.E) (161+C.s+C.E))) (scale (RATIO : ℕ) (C.sum r)) := by
    unfold Cell.whole; rw [hr]
  rw [← wh, ← floorAll_length (2^(cond (Nat.beq C.n 0) (160+C.E) (161+C.s+C.E))), ← wh] at fl
  have tk := ev_take C.m C.whole hx
  have c3 : ((C.whole.length : ℕ) : ℝ) + (total (C.whole.drop C.m) : ℕ) ≤ 256 := by exact_mod_cast c3
  have rt := ratio_fine
  rw [← consts_eq.2.2] at rt
  have D2 : |(RATIO:ℝ)/2^140*Q/2^C.E - besselY C.n x/2^C.E| ≤ 161/2^130 := by
    have p1 : 0 < 2/π := by positivity
    have p2 : 2/π ≤ 1 := by rw [div_le_one pi_pos]; exact Real.two_le_pi
    rw [Ys, show (RATIO:ℝ)/2^140*Q/2^C.E - 2/π*Z/2^C.E = (2/π*(Q - Z) - (2/π - RATIO/2^140)*Q)/2^C.E by ring, abs_div, abs_of_pos E0,
      div_le_iff₀ E0]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos p1]
    have k1 : 2/π*|Q - Z| ≤ 1*(1/2^125 + q/2^138) := mul_le_mul p2 q2 (abs_nonneg _) (by norm_num)
    have k2 : |2/π - (RATIO:ℝ)/2^140| * |Q| ≤ 1/2^138*(2^15 + 1 + q) := mul_le_mul rt q3 (abs_nonneg _) (by positivity)
    generalize 2/π*|Q - Z| = u1 at *
    generalize |2/π - (RATIO:ℝ)/2^140| * |Q| = u2 at *
    generalize (2:ℝ)^C.E = G at *
    clear * - k1 k2 q1 G1
    norm_num [-abs_nonneg] at *; linarith
  obtain ⟨A1, hA1⟩ : ∃ A1, A1 = ev (C.whole.take C.m) v := ⟨_, rfl⟩
  rw [← hA1] at tk ⊢
  generalize ev C.whole v = A2 at *
  generalize (RATIO:ℝ)/2^140*Q/2^C.E = A3 at *
  generalize besselY C.n x/2^C.E = A4 at *
  have e : A1/2^130 - A4 = (-(A2 - A1) + (A2 - 2^130*A3))/2^130 + (A3 - A4) := by field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_of_pos (show (0:ℝ) < 2^130 by positivity)]
  have t := abs_add_le (-(A2 - A1)) (A2 - 2^130*A3)
  rw [abs_neg] at t
  have t2 : |-(A2 - A1) + (A2 - 2^130*A3)|/2^130 ≤ 256/2^130 := by gcongr; linarith
  refine (add_le_add t2 D2).trans (by norm_num)

end AsIfReal.BesselY
