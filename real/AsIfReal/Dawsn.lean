import AsIfReal.Erfcx
import AsIfReal.Erff
import AsIfReal.Expm1
import AsIf.MathCore.DawsnAll
import AsIf.MathCore.DawsnFit

/-!
Dawson's function and `dawsnf`. The kernel solves the differential equation `y' = 1 - 2xy` around the points `i/32` up
to 10, and takes the asymptotic series from there on.
-/

set_option autoImplicit false

namespace AsIfReal
open Real MeasureTheory Set Filter Topology

/-- Dawson's function. -/
noncomputable def dawson (x : ℝ) : ℝ := exp (-x^2) * ∫ t in (0:ℝ)..x, exp (t^2)

namespace Dawsn
set_option maxRecDepth 10000
set_option exponentiation.threshold 20000

/-! ### The function -/

theorem growth_continuous : Continuous fun t : ℝ => exp (t^2) := by fun_prop

/-- The differential equation. -/
theorem hasDerivAt_dawson (x : ℝ) : HasDerivAt dawson (-2*x*dawson x + 1) x := by
  refine ((Erf.hasDerivAt_gauss x).mul (growth_continuous.integral_hasStrictDerivAt 0 x).hasDerivAt).congr_deriv ?_
  have e : exp (-x^2)*exp (x^2) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  unfold dawson
  linear_combination e

theorem dawson_zero : dawson 0 = 0 := by simp [dawson]

theorem dawson_neg (x : ℝ) : dawson (-x) = -dawson x := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x) fun t : ℝ => exp (t^2)
  simp only [neg_sq, neg_zero] at h
  have s := intervalIntegral.integral_symm (f := fun t : ℝ => exp (t^2)) (μ := volume) 0 (-x)
  unfold dawson
  rw [h, s, neg_sq]; ring

theorem dawson_pos {x : ℝ} (h : 0 < x) : 0 < dawson x :=
  mul_pos (exp_pos _) (intervalIntegral.intervalIntegral_pos_of_pos (growth_continuous.intervalIntegrable _ _)
    (fun _ => exp_pos _) h)

theorem dawson_le {x : ℝ} (h : 0 ≤ x) : dawson x ≤ x := by
  have b := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x) (C := exp (x^2))
    (f := fun t : ℝ => exp (t^2)) (fun t ht => by
      rw [uIoc_of_le h, mem_Ioc] at ht
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr (pow_le_pow_left₀ ht.1.le ht.2 2))
  rw [Real.norm_eq_abs, _root_.sub_zero, abs_of_nonneg h] at b
  have e : exp (-x^2)*exp (x^2) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have m := mul_le_mul_of_nonneg_left ((le_abs_self _).trans b) (exp_pos (-x^2)).le
  unfold dawson
  linear_combination m + x*e

theorem dawson_side (x : ℝ) : 0 ≤ x*(x - dawson x) := by
  rcases le_total 0 x with h | h
  · exact mul_nonneg h (by linarith [dawson_le h])
  · have := dawson_le (neg_nonneg.mpr h)
    rw [dawson_neg] at this
    exact mul_nonneg_of_nonpos_of_nonpos h (by linarith)

/-- The first two terms of the Maclaurin series. -/
theorem dawson_low {x : ℝ} (h : 0 ≤ x) : x - 2/3*x^3 ≤ dawson x := by
  have d (t : ℝ) : HasDerivAt (fun t => dawson t - t + 2/3*t^3) (-2*t*dawson t + 1 - 1 + 2/3*(3*t^2)) t := by
    have c := (hasDerivAt_pow 3 t).const_mul (2/3:ℝ)
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one] at c
    exact ((hasDerivAt_dawson t).sub (hasDerivAt_id t)).add c
  have m : Monotone fun t => dawson t - t + 2/3*t^3 := monotone_of_deriv_nonneg (fun t => (d t).differentiableAt)
    fun t => by rw [(d t).deriv]; linarith [dawson_side t]
  have := m h
  simp only [dawson_zero] at this
  norm_num at this
  linarith

/-! ### One maximum -/

/-- It has the sign of the derivative, and falls. -/
noncomputable def lead (x : ℝ) : ℝ := exp (x^2)/x - 2*∫ t in (0:ℝ)..x, exp (t^2)

theorem lead_slope {x : ℝ} (h : 0 < x) : -2*x*dawson x + 1 = x*exp (-x^2)*lead x := by
  have e : exp (-x^2)*exp (x^2) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  unfold lead dawson
  field_simp
  linear_combination -e

theorem hasDerivAt_lead {x : ℝ} (h : 0 < x) : HasDerivAt lead (-(exp (x^2)/x^2)) x := by
  have g : HasDerivAt (fun x : ℝ => exp (x^2)) (exp (x^2)*(2*x)) x := by
    have h := hasDerivAt_pow 2 x
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
    exact h.exp
  refine ((g.div (hasDerivAt_id x) h.ne').sub
    ((growth_continuous.integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul 2)).congr_deriv ?_
  simp only [id]
  field_simp
  ring

theorem lead_anti : AntitoneOn lead (Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) (fun x hx => (hasDerivAt_lead hx).continuousAt.continuousWithinAt)
    (fun x hx => ?_) fun x hx => ?_ <;> rw [interior_Ioi] at hx
  · exact (hasDerivAt_lead hx).differentiableAt.differentiableWithinAt
  · rw [(hasDerivAt_lead hx).deriv]
    exact neg_nonpos.mpr (div_pos (exp_pos _) (pow_pos hx 2)).le

theorem dawson_continuous : Continuous dawson :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_dawson x).continuousAt

/-- Dawson's function increases up to every point where its derivative is not negative. -/
theorem rising {m : ℝ} (m0 : 0 < m) (h : 0 ≤ -2*m*dawson m + 1) : MonotoneOn dawson (Icc 0 m) := by
  rw [lead_slope m0] at h
  have k := nonneg_of_mul_nonneg_right h (mul_pos m0 (exp_pos _))
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 m) dawson_continuous.continuousOn
    (fun x _ => (hasDerivAt_dawson x).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_dawson x).deriv, lead_slope hx.1]
  exact mul_nonneg (mul_pos hx.1 (exp_pos _)).le (k.trans (lead_anti hx.1 m0 hx.2.le))

/-- And it decreases from every point where its derivative is not positive. -/
theorem falling {m : ℝ} (m0 : 0 < m) (h : -2*m*dawson m + 1 ≤ 0) : AntitoneOn dawson (Ici m) := by
  rw [lead_slope m0] at h
  have k := nonpos_of_mul_nonpos_right h (mul_pos m0 (exp_pos _))
  refine antitoneOn_of_deriv_nonpos (convex_Ici m) dawson_continuous.continuousOn
    (fun x _ => (hasDerivAt_dawson x).differentiableAt.differentiableWithinAt) fun x hx => ?_
  rw [interior_Ici] at hx
  have x0 : 0 < x := m0.trans hx
  rw [(hasDerivAt_dawson x).deriv, lead_slope x0]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_pos x0 (exp_pos _)).le ((lead_anti m0 x0 (le_of_lt hx)).trans k)

/-- The least value on an interval is at one of its ends. -/
theorem humped {a m b : ℝ} (a0 : 0 ≤ a) (am : a ≤ m) (mb : m ≤ b) : dawson a ≤ dawson m ∨ dawson b ≤ dawson m := by
  rcases (a0.trans am).eq_or_lt with z | m0
  · exact .inl (by rw [show a = m by linarith])
  rcases le_total 0 (-2*m*dawson m + 1) with h | h
  · exact .inl (rising m0 h ⟨a0, am⟩ ⟨m0.le, le_rfl⟩ am)
  · exact .inr (falling m0 h self_mem_Ici mb mb)

/-! ### The asymptotic series -/

open AsIf.Erfcx (oddFact)

/-- `Σ (2n-1)!!/(2^(n+1)*x^(2n+1))` over `n < N`. -/
noncomputable def series : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, x => series n x + oddFact n/2^(n+1)/x^(2*n+1)

theorem hasDerivAt_series (n : ℕ) {x : ℝ} (h : 0 < x) :
    HasDerivAt (series n) (-2*x*series n x + 1 - oddFact n/2^n/x^(2*n)) x := by
  induction n with
  | zero =>
    refine (hasDerivAt_const x (0:ℝ)).congr_deriv ?_
    simp [series, oddFact]
  | succ n ih =>
    have p : HasDerivAt (fun x : ℝ => (oddFact n:ℝ)/2^(n+1)/x^(2*n+1)) (-((oddFact n:ℝ)/2^(n+1)*((2*n+1)*x^(2*n)))/(x^(2*n+1))^2) x := by
      have q := (hasDerivAt_pow (2*n+1) x)
      have r := (hasDerivAt_const x ((oddFact n:ℝ)/2^(n+1))).div q (pow_ne_zero _ h.ne')
      refine r.congr_deriv ?_
      rw [Nat.add_sub_cancel]; push_cast; ring
    refine (ih.add p).congr_deriv ?_
    have o : (oddFact (n+1) : ℝ) = oddFact n*(2*n+1) := by simp only [oddFact]; push_cast; ring
    rw [series, o]
    have x0 := h.ne'
    rw [show 2*(n+1) = 2*n+2 from rfl, pow_add x (2*n) 1, pow_add x (2*n) 2, pow_succ (2:ℝ) n]
    have y0 : x^(2*n) ≠ 0 := pow_ne_zero _ x0
    generalize x^(2*n) = y at *
    have t0 : (2:ℝ)^n ≠ 0 := by positivity
    generalize (2:ℝ)^n = t at *
    field_simp
    ring

/-- The first omitted term bounds the error up to a factor 2, from a point on where it does. -/
theorem series_near {n : ℕ} {a x : ℝ} (a0 : 0 < a) (big : 2*n+1 ≤ a^2) (start : |dawson a - series n a| ≤ oddFact n/2^n/a^(2*n+1))
    (h : a ≤ x) : |dawson x - series n x| ≤ oddFact n/2^n/x^(2*n+1) := by
  have g (x : ℝ) : HasDerivAt (fun x : ℝ => exp (x^2)) (exp (x^2)*(2*x)) x := by
    have h := hasDerivAt_pow 2 x
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one] at h
    exact h.exp
  have S := fun (t : ℝ) (ht : 0 < t) => hasDerivAt_series n ht
  have c0 : (0:ℝ) ≤ oddFact n/2^n := by positivity
  generalize (oddFact n:ℝ)/2^n = c at c0 start S ⊢
  have df {t : ℝ} (ht : 0 < t) : HasDerivAt (fun x => (dawson x - series n x)*exp (x^2)) (c/t^(2*n)*exp (t^2)) t := by
    refine (((hasDerivAt_dawson t).sub (S t ht)).mul (g t)).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  have dB {t : ℝ} (ht : 0 < t) : HasDerivAt (fun x => c/x^(2*n+1)*exp (x^2)) (c/t^(2*n)*exp (t^2)*(2-(2*n+1)/t^2)) t := by
    have r := ((hasDerivAt_const t c).div (hasDerivAt_pow (2*n+1) t) (pow_ne_zero _ ht.ne')).mul (g t)
    refine r.congr_deriv ?_
    rw [Nat.add_sub_cancel]
    simp only [Pi.div_apply]
    push_cast
    have t0 := ht.ne'
    rw [pow_add t (2*n) 1]
    have y0 : t^(2*n) ≠ 0 := pow_ne_zero _ t0
    generalize t^(2*n) = y at *
    field_simp
    ring
  have m := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := a) (b := x)
    (f := fun x => (dawson x - series n x)*exp (x^2)) (B := fun x => c/x^(2*n+1)*exp (x^2))
    (fun t ht => (df (a0.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => (df (a0.trans_le ht.1)).hasDerivWithinAt)
    (by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_mul_of_nonneg_right start (exp_pos _).le)
    (fun t ht => (dB (a0.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => (dB (a0.trans_le ht.1)).hasDerivWithinAt)
    (fun t ht => by
      have t0 := a0.trans_le ht.1
      have p : 0 ≤ c/t^(2*n)*exp (t^2) := by positivity
      have q : (2*n+1:ℝ)/t^2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact big.trans (pow_le_pow_left₀ a0.le ht.1 2)
      rw [Real.norm_eq_abs, abs_of_nonneg p]
      exact le_mul_of_one_le_right p (by linarith)) ⟨h, le_rfl⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)] at m
  exact le_of_mul_le_mul_right m (exp_pos _)



open AsIf AsIf.Dawsn AsIf.Mills AsIf.MathCore AsIf.EFT.Lane AsIf.Grid AsIf.Alg AsIf.Poly Softsign AsIfReal.Erf
open AsIfReal.Erff (code_real wordOf_eq sum_nearest)
open AsIf.Erf (Many Band Piece chain chain_spec total inside wordOf)
open AsIf.Erfcx (bigWord termsOf)
open AsIf.Arc (lineFrom)
/-! ### Up to 10 -/

/-- A true statement about rational numbers holds for the real ones. -/
local macro "ratcast " h:term : tactic => `(tactic| (have h' := (Rat.cast_le (K := ℝ)).mpr $h; push_cast at h'; exact h'))

theorem steps {i : ℕ} (h : i ≤ 320) : AsIf.Dawsn.stepOk i = true :=
  List.all_eq_true.mp steps_ok i (List.mem_range.mpr (by omega))

/-- The polynomial of a cell solves the equation nearly. -/
theorem cell_ode {i : ℕ} (hi : i ≤ 320) {t : ℝ} (ht : |t| ≤ 1) :
    |ev (dCell i) t/2^110 - dawson (i/32+t/32)| ≤
      exp (-((i/32+t/32)^2-(i/32:ℝ)^2)) * |(pointAt i:ℝ)/2^110 - dawson (i/32)| + 3/2^102 := by
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have i5 : (i:ℝ) ≤ 320 := by exact_mod_cast hi
  have h := cell_near (f := dawson) (b := 1) (t := t) (u := 0) (E := 1) (K := 3) (stepOk_spec (steps hi)).1 (by linarith [exp_one_lt_d9])
    (by push_cast; norm_num) (fun x => by have := hasDerivAt_dawson x; push_cast; exact this) ht (by simp) (fun w hw => by
      push_cast
      have h0 := abs_le.mp ht
      have sq : (w - t)*(2*i+w+t) ≤ 2*(i+1) := by
        rw [Set.mem_uIcc] at hw
        rcases hw with ⟨a, b⟩ | ⟨a, b⟩ <;> nlinarith
      have e : -(2:ℝ)*(((i:ℝ)/2^5+t/2^5)^2-(i/2^5+w/2^5)^2)/2 = ((w - t)*(2*i+w+t))/1024 := by ring
      rw [e]; linarith)
  have c0 : ev (dCell i) 0 = pointAt i := by
    rw [ev_head, dCell, show grow (-2) i 5 5 24 0 0 (pointAt i) (2^120) = (pointAt i : ℤ) :: _ from rfl]
    simp
  rw [c0] at h
  push_cast at h
  norm_num only [zero_div, add_zero, _root_.sub_zero] at h
  rw [show -2*(((i:ℝ)/32+t/32)^2-(i/32)^2)/2 = -((i/32+t/32)^2-(i/32:ℝ)^2) by ring] at h
  have m : 3*8388608/2^125 * |t| ≤ 3*8388608/2^125*1 := mul_le_mul_of_nonneg_left ht (by positivity)
  norm_num [-abs_nonneg] at *
  linarith

/-- The table. -/
theorem table_near : ∀ i ≤ 321, |(pointAt i:ℝ)/2^110 - dawson ((i:ℝ)/32)| ≤ (i:ℝ)/2^96
  | 0, _ => by simp [table_start, dawson_zero]
  | i+1, hi => by
    have ih := table_near i (by omega)
    have hi : i ≤ 320 := by omega
    have h := cell_ode hi (t := 1) (by simp)
    have s := (stepOk_spec (steps hi)).2
    have s : |ev (dCell i) 1 - pointAt (i+1)| ≤ 16 := by
      have : ((eval (dCell i) 1 - pointAt (i+1) : ℤ).natAbs : ℝ) ≤ (2^4 : ℕ) := by exact_mod_cast s
      rw [Nat.cast_natAbs, Int.cast_abs] at this
      push_cast at this
      rw [← ev_int, Int.cast_one] at this
      exact this.trans (by norm_num)
    have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
    have X : exp (-(((i:ℝ)/32+1/32)^2-(i/32:ℝ)^2)) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
    have m := mul_le_mul X ih (abs_nonneg _) zero_le_one
    have e : (((i+1 : ℕ)) : ℝ)/32 = i/32+1/32 := by push_cast; ring
    rw [e]
    have s' : |(pointAt (i+1):ℝ)/2^110 - ev (dCell i) 1/2^110| ≤ 16/2^110 := by
      rw [← sub_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^110), abs_sub_comm]
      exact div_le_div_of_nonneg_right s (by positivity)
    have t := abs_sub_le ((pointAt (i+1):ℝ)/2^110) (ev (dCell i) 1/2^110) (dawson (i/32+1/32))
    push_cast
    rw [add_div]
    norm_num [-abs_nonneg] at *
    linarith

theorem cell_dawson {i : ℕ} (hi : i ≤ 320) {t : ℝ} (ht : |t| ≤ 1) :
    |ev (dCell i) t/2^110 - dawson (i/32+t/32)| ≤ 1/2^86 := by
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have i5 : (i:ℝ) ≤ 320 := by exact_mod_cast hi
  have h := cell_ode hi ht
  have P := table_near i (by omega)
  have X : exp (-(((i:ℝ)/32+t/32)^2-(i/32)^2)) ≤ 3 := by
    refine (exp_le_exp.mpr (?_ : _ ≤ (1:ℝ))).trans (by linarith [exp_one_lt_d9])
    have h0 := abs_le.mp ht
    nlinarith
  have m := mul_le_mul X P (abs_nonneg _) (by norm_num)
  have b : 3*((i:ℝ)/2^96) ≤ 3*(320/2^96) := by gcongr
  norm_num [-abs_nonneg] at *
  linarith

/-- The derivative is positive at 7/8 and negative at 1. -/
theorem peak : 0 ≤ -2*(7/8)*dawson (7/8) + 1 ∧ -2*1*dawson 1 + 1 ≤ 0 := by
  have a := table_near 28 (by decide)
  have b := table_near 32 (by decide)
  rw [show ((28 : ℕ) : ℝ)/32 = 7/8 by norm_num] at a
  rw [show ((32 : ℕ) : ℝ)/32 = 1 by norm_num] at b
  obtain ⟨p, q⟩ := table_peak
  have p : 2*28*(pointAt 28:ℝ) + 2^80 ≤ 32*2^110 := by exact_mod_cast p
  have q : 32*(2:ℝ)^110 + 2^80 ≤ 2*32*(pointAt 32:ℝ) := by exact_mod_cast q
  obtain ⟨a1, a2⟩ := abs_le.mp a
  obtain ⟨b1, b2⟩ := abs_le.mp b
  clear a b
  generalize (pointAt 28:ℝ) = P at *
  generalize (pointAt 32:ℝ) = Q at *
  norm_num at *
  constructor <;> linarith

theorem dawson_half {x : ℝ} (h : 0 ≤ x) : dawson x ≤ 1 := by
  rcases le_total x 1 with h1 | h1
  · exact (dawson_le h).trans h1
  · exact (falling one_pos peak.2 self_mem_Ici h1 h1).trans (dawson_le zero_le_one)

theorem line_dawson {i g m : ℕ} (hi : i ≤ 320) (hg : 5 ≤ g) (m1 : i*2^(g-5) ≤ m+2^(g-5)) (m2 : m ≤ (i+1)*2^(g-5)) :
    |ev (dLine i g) (((m:ℤ)-((i*2^(g-5) : ℕ) : ℤ) : ℤ) : ℝ)/2^(dScale g) - dawson ((m:ℝ)/2^g)| ≤ 1/2^86 := by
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
  have C := cell_dawson hi t1
  rw [x] at C
  have len : (dCell i).length ≤ 24+1 := by rw [dCell, grow_length]
  have e : ev (dLine i g) (((m:ℤ)-((i*2^(g-5) : ℕ) : ℤ) : ℤ) : ℝ)/2^(dScale g) = ev (dCell i) t/2^110 := by
    rw [dLine, ev_line _ _ _ _ len, ← ht, dScale, mul_comm 24, pow_add]
    field_simp
  rw [e]; exact C

/-- A listed input or an entry of the table. -/
theorem at_nearest {i g m : ℕ} {y : W} (h : dAt i g m y = true) (hg : 5 ≤ g) : Nearest (dawson ((m:ℝ)/2^g)) y := by
  obtain ⟨m1, m2, hi, h⟩ := dAt_spec h
  refine inside_nearest h ?_
  have L := line_dawson hi hg m1 m2
  rw [abs_sub_comm, ← ev_int]
  refine L.trans (le_of_eq ?_)
  have : 86 ≤ dScale g := by unfold dScale; omega
  rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_two, div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
  congr 1; omega

/-- The error that the sweep of a branch allows for the argument `x`. -/
noncomputable def allow (b : ℕ) (x : ℝ) : ℝ := epsOf b*(cond (Nat.ble b 2) x 1)/2^48

theorem near_patch {b g : ℕ} {p : Patch} (g1 : 20 ≤ g) (g2 : g ≤ 36) {tk : Many} (ts : tk.Sound)
    (C : dClear tk b g p = true)
    {hard : List W} {code : W → (W → Bool) → Bool} (R : dRuns g hard code p = true) {m : ℕ}
    (m1 : p.first ≤ m) (m2 : m < p.last) (soft : wordOf g m ∉ hard) {y : W}
    (sound : ∀ k : W → Bool, code (wordOf g m) k = true → k y = true) {V : ℝ} (N : Nearest V y)
    (hV : |V - dawson ((m:ℝ)/2^g)| ≤ allow b ((m:ℝ)/2^g)) : Nearest (dawson ((m:ℝ)/2^g)) y := by
  obtain ⟨i1, i2, hi, cover, -, ok⟩ := dClear_spec ts C
  obtain ⟨u, hu, ul, uh⟩ := chain_spec cover m1 m2
  obtain ⟨ug, shape, ok⟩ := ok u hu
  obtain ⟨u1, u2⟩ := (chain_inner cover).2 u hu
  have half : p.i*2^(g-4) = 2*(p.i*2^(g-5)) := by
    rw [show g-4 = (g-5)+1 by omega, pow_succ]; ring
  have i1' : p.i*2^(g-5) ≤ p.first+2^(g-5) := by have := Nat.two_pow_pos (g-5); omega
  have G : (0:ℝ) < 2^g := by positivity
  have near (k : ℕ) (k1 : u.band.lo ≤ k) (k2 : k < u.band.lo+u.band.n) :=
    line_dawson (m := k) hi (by omega : 5 ≤ g) (by omega) (by omega)
  by_cases skip : m ∈ u.band.skip
  · have h := sound _ (dRuns_spec R hu skip uh soft)
    refine inside_nearest h ?_
    have L := near m ul uh
    rw [abs_sub_comm, ← ev_int]
    refine L.trans (le_of_eq ?_)
    have : 86 ≤ dScale g := by unfold dScale; omega
    rw [Int.cast_natCast, Nat.cast_pow, Nat.cast_two, div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add]
    congr 1; omega
  have order {i j : ℕ} (ij : i ≤ j) : (0:ℝ) ≤ (i:ℝ)/2^g ∧ (i:ℝ)/2^g ≤ (j:ℝ)/2^g := by
    have : (i:ℝ) ≤ j := by exact_mod_cast ij
    exact ⟨by positivity, by gcongr⟩
  have le_last : m ≤ u.band.last := by unfold Band.last; omega
  have a := order ul
  have c := order le_last
  have least := humped a.1 a.2 c.2
  have most : dawson ((m:ℝ)/2^g) ≤ dawson ((u.band.lo:ℝ)/2^g) ∨ dawson ((m:ℝ)/2^g) ≤ dawson ((u.band.last:ℝ)/2^g) ∨
      dawson ((m:ℝ)/2^g)*2^u.j ≤ 2 := by
    unfold shapeOk at shape
    simp only [Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at shape
    rcases shape with (j | s) | s
    · right; right
      rw [j]; linarith [dawson_half c.1]
    · right; left
      have s : (u.band.last:ℝ)/2^g ≤ 7/8 := by
        rw [div_le_iff₀ G]
        have : 8*(u.band.last:ℝ) ≤ 7*2^g := by exact_mod_cast s
        linarith
      exact rising (by norm_num) peak.1 ⟨c.1, c.2.trans s⟩ ⟨c.1.trans c.2, s⟩ c.2
    · left
      have s : (1:ℝ) ≤ (u.band.lo:ℝ)/2^g := by
        rw [le_div_iff₀ G, one_mul]; exact_mod_cast s
      exact falling one_pos peak.2 s (s.trans a.2) a.2
  have one (v : ℝ) : (2:ℝ)^(0:ℤ)*v = v := by rw [zpow_zero, one_mul]
  rw [← one V] at N
  rw [← one (dawson _)]
  refine fine_between ok (f := fun k => dawson ((k:ℝ)/2^g)) (e1 := 1/2^86) (e2 := allow b (((u.band.lo+u.band.n : ℕ) : ℝ)/2^g))
    near ?_ ul uh skip least most ?_ N
  · rw [ug, nearNeed, allow]
    have slack : 1/2^86 ≤ ((2^16 : ℕ) : ℝ)/2^(60+g) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc 1*(2:ℝ)^(60+g) ≤ 1*2^(60+36) := by gcongr; norm_num
        _ ≤ ((2^16 : ℕ) : ℝ)*2^86 := by norm_num
    have e : (epsOf b:ℝ)*(cond (Nat.ble b 2) (((u.band.lo+u.band.n : ℕ) : ℝ)/2^g) 1)/2^48 =
        ((epsOf b*(cond (Nat.ble b 2) (u.band.lo+u.band.n) (2^g))*2^12 : ℕ) : ℝ)/2^(60+g) := by
      rw [pow_add, show (2:ℝ)^60 = 2^48*2^12 by norm_num]
      cases Nat.ble b 2 <;> simp only [Bool.cond_true, Bool.cond_false] <;> push_cast <;> field_simp <;> norm_num
    rw [e, Nat.cast_add, add_div]
    linarith
  · refine hV.trans ?_
    unfold allow
    have : (m:ℝ) ≤ ((u.band.lo+u.band.n : ℕ) : ℝ) := by exact_mod_cast uh.le
    cases Nat.ble b 2 <;> simp only [Bool.cond_true, Bool.cond_false] <;> gcongr



/-! ### The arithmetic of the polynomials -/

theorem zero_word : finite 0x00000000#32 ∧ real 0x00000000#32 = 0 :=
  ⟨by unfold finite; decide +kernel, by unfold real; rw [show val 0x00000000#32 = 0 by decide +kernel]; simp⟩

theorem dv_word (c : W) : dv ⟨c, 0x00000000#32⟩ = real c := by
  change real c + real _ = _; rw [zero_word.2, add_zero]

theorem size_cast (c : W) : ((size c : ℚ) : ℝ) = |real c| := by
  unfold AsIf.Dawsn.size real
  rw [abs_div, abs_int, abs_of_pos (by positivity : (0:ℝ) < 2^149)]; push_cast; rfl

theorem word_fit {c : DF} (h : AsIf.Erf.wordsOk c = true) : Fit ((size c.hi : ℚ) : ℝ) c := by
  simp only [AsIf.Erf.wordsOk, Bool.and_eq_true, decide_eq_true_eq] at h
  have n : |real c.lo| ≤ 1/2^24 * |real c.hi| := natAbs_real h.2
  rw [size_cast]
  exact ⟨h.1.1, h.1.2, le_rfl, n.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))⟩

theorem fma_step {s t c y x P A E C Q δ : ℝ} (hS : |s| ≤ A) (eS : |s - P| ≤ E) (ht : |t| ≤ Q) (hx : |x| ≤ Q*(1+1/2^20))
    (d : |t - x| ≤ δ) (hc : |c| ≤ C) (r : |y - (s*t + c)| ≤ 8388609/2^47 * |s*t + c| + 1/2^149) :
    |y| ≤ (C + A*Q)*(1+1/2^23) + 1/2^148 ∧
    |y - (c + x*P)| ≤ E*(Q*(1+1/2^20)) + A*δ + (C + A*Q)*(1+1/2^20)/2^24 + 1/2^148 := by
  have m1 : |s*t| ≤ A*Q := mul_le_abs hS ht
  have m2 : |s*t + c| ≤ C + A*Q := (abs_add_le _ _).trans (by linarith)
  have m3 : |(s - P)*x| ≤ E*(Q*(1+1/2^20)) := mul_le_abs eS hx
  have m4 : |s*(t - x)| ≤ A*δ := mul_le_abs hS d
  have m5 := abs_nonneg (s*t + c)
  have m6 := mul_le_mul_of_nonneg_left m2 (by norm_num : (0:ℝ) ≤ 8388609/2^47)
  have X : 0 ≤ C + A*Q := m5.trans m2
  have t1 := abs_add_le (y - (s*t + c)) (s*t + c)
  rw [sub_add_cancel] at t1
  have t2 := abs_add_le (y - (s*t + c)) ((s - P)*x)
  have t3 := abs_add_le (y - (s*t + c) + (s - P)*x) (s*(t - x))
  rw [show y - (s*t + c) + (s - P)*x + s*(t - x) = y - (c + x*P) by ring] at t3
  generalize s*t + c = z at *
  generalize C + A*Q = X at *
  generalize E*(Q*(1+1/2^20)) = U at *
  generalize A*δ = V at *
  constructor
  · linarith
  · linarith

/-- The steps on words. -/
theorem sumW_near {t : W} {x : ℝ} {Q δ : ℚ} (ft : finite t) (ht : |real t| ≤ Q) (hx : |x| ≤ Q*(1+1/2^20))
    (d : |real t - x| ≤ δ) {l : List W} (ne : l ≠ []) (ok : (reachW Q δ l).1 = true) :
    finite (sumW t l) ∧ |real (sumW t l)| ≤ ((reachW Q δ l).2.1 : ℝ) ∧
      |real (sumW t l) - Erf.poly (l.map fun w => ⟨w, 0x00000000#32⟩) x| ≤ ((reachW Q δ l).2.2 : ℝ) := by
  induction l with
  | nil => exact absurd rfl ne
  | cons c l ih =>
    cases l with
    | nil =>
      simp only [reachW, decide_eq_true_eq] at ok
      refine ⟨ok, ?_, ?_⟩
      · simp only [reachW, sumW]; rw [size_cast]
      · simp only [reachW, sumW, List.map_cons, List.map_nil, Erf.poly]; rw [dv_word]; simp
    | cons e l =>
      have ih := ih (by simp)
      simp only [reachW, Bool.and_eq_true, decide_eq_true_eq] at ok ih ⊢
      generalize reachW Q δ (e::l) = R at *
      obtain ⟨⟨ok, fc⟩, big⟩ := ok
      obtain ⟨fS, hS, eS⟩ := ih ok
      have big : (size c : ℝ) + R.2.1*Q ≤ 2^60 := by exact_mod_cast big
      have hh : sumW t (c::e::l) = fmaf (sumW t (e::l)) t c := rfl
      have hp : Erf.poly ((c::e::l).map fun w => ⟨w, 0x00000000#32⟩) x =
          real c + x*Erf.poly ((e::l).map fun w => ⟨w, 0x00000000#32⟩) x := by rw [List.map_cons, Erf.poly, dv_word]
      rw [hh, hp]
      generalize sumW t (e::l) = s at *
      generalize Erf.poly ((e::l).map fun w => ⟨w, 0x00000000#32⟩) x = P at *
      have hc := (size_cast c).ge
      push_cast
      have m : |real s*real t + real c| ≤ 2^127 := by
        refine ((abs_add_le _ _).trans (add_le_add (mul_le_abs hS ht) hc)).trans ?_
        rw [add_comm]; exact big.trans (by norm_num)
      obtain ⟨f, r⟩ := fma_real fS ft fc m
      exact ⟨f, fma_step hS eS ht hx d hc r⟩

/-- The polynomial with the value `P` of its upper part. -/
noncomputable def polyD (P : ℝ) : List DF → ℝ → ℝ
  | [], _ => P
  | c::l, x => dv c + x*polyD P l x

theorem poly_append (l r : List DF) (x : ℝ) : Erf.poly (l ++ r) x = polyD (Erf.poly r x) l x := by
  induction l with
  | nil => rfl
  | cons c l ih => rw [List.cons_append, Erf.poly, polyD, ih]

theorem pair_step {y m s c t x P A E C Q : ℝ} (e1 : |m - s*t| ≤ (6+1/2^4)/2^48*(A*Q))
    (e2 : |y - (m + c)| ≤ (3+1/2^6)/2^48*(A*Q*(1+1/2^19) + C)) (eS : |s - P| ≤ E) (hs : |s| ≤ (1+1/2^23)*A)
    (hx : |x| ≤ Q*(1+1/2^20)) (d : |t - x| ≤ 1/2^150) :
    |y - (c + x*P)| ≤ E*(Q*(1+1/2^20)) + ((6+1/2^4)*(A*Q) + (3+1/2^6)*(C + A*Q*(1+1/2^19)))/2^48 + A/2^149 := by
  have m3 : |(s - P)*x| ≤ E*(Q*(1+1/2^20)) := mul_le_abs eS hx
  have m4 : |s*(t - x)| ≤ (1+1/2^23)*A*(1/2^150) := mul_le_abs hs d
  have A0 : 0 ≤ A := by have := (abs_nonneg s).trans hs; linarith
  have t1 := abs_add_le (y - (m + c)) (m - s*t)
  have t2 := abs_add_le (y - (m + c) + (m - s*t)) ((s - P)*x)
  have t3 := abs_add_le (y - (m + c) + (m - s*t) + (s - P)*x) (s*(t - x))
  rw [show y - (m + c) + (m - s*t) + (s - P)*x + s*(t - x) = y - (c + x*P) by ring] at t3
  have a : (1+1/2^23)*A*(1/2^150) ≤ A/2^149 := by
    rw [show (1+1/2^23)*A*(1/2^150) = A/2^149*((1+1/2^23)/2) by ring]
    exact mul_le_of_le_one_right (by positivity) (by norm_num)
  generalize E*(Q*(1+1/2^20)) = U at *
  generalize A*Q = V at *
  linarith

/-- The steps on pairs. -/
theorem sumD_near {t p : DF} {x P : ℝ} {Q : ℚ} {r0 : Bool × ℚ × ℚ} (T : Fit Q t) (hx : |x| ≤ Q*(1+1/2^20))
    (d : |dv t - x| ≤ 1/2^150) (F0 : r0.1 = true → Fit (r0.2.1 : ℝ) p ∧ |dv p - P| ≤ (r0.2.2 : ℝ)) {l : List DF}
    (ok : (reachD Q r0 l).1 = true) :
    Fit ((reachD Q r0 l).2.1 : ℝ) (sumD t p l) ∧ |dv (sumD t p l) - polyD P l x| ≤ ((reachD Q r0 l).2.2 : ℝ) := by
  induction l with
  | nil => exact F0 ok
  | cons c l ih =>
    simp only [reachD, Bool.and_eq_true, decide_eq_true_eq] at ok ⊢
    generalize reachD Q r0 l = R at *
    obtain ⟨⟨⟨⟨ok, w⟩, x0⟩, x1⟩, c1⟩ := ok
    obtain ⟨F, e⟩ := ih ok
    have w := word_fit w
    obtain ⟨s0, x0, x1, c1⟩ := cast_facts x0 x1 c1
    obtain ⟨G, g⟩ := mul_fit F T x0 x1
    have hs : (((val c.hi).natAbs : ℚ)/2^149 : ℚ) = size c.hi := rfl
    rw [hs] at s0 c1
    have pos : (0:ℝ) ≤ R.2.1*Q*(1/2^19) := mul_nonneg (le_trans (by positivity) x0) (by positivity)
    obtain ⟨H, h⟩ := add_fit G w (by linarith) (by linarith)
    have hh : sumD t p (c::l) = asif_df_add (asif_df_mul (sumD t p l) t) c := rfl
    have hp : polyD P (c::l) x = dv c + x*polyD P l x := rfl
    rw [hh, hp]
    push_cast
    exact ⟨by rw [add_comm]; exact H, pair_step g h e F.size.1 hx d⟩

theorem lowT_ne (c : List (List W)) : topT c 20 ≠ [] ∧ topT c 18 ≠ [] := by
  constructor <;> simp [topT, List.range_succ]

/-- **A polynomial of the code.** -/
theorem evalP_near {c : List (List W)} {deg : ℕ} {t : DF} {x : ℝ} {Q δ : ℚ} (ne : topT c deg ≠ []) (T : Fit Q t)
    (hx : |x| ≤ Q*(1+1/2^20)) (d : |dv t - x| ≤ 1/2^150) (e : |real t.hi - x| ≤ δ) (ok : (reachP c deg Q δ).1 = true) :
    Fit ((reachP c deg Q δ).2.1 : ℝ) (evalP c deg t) ∧
      |dv (evalP c deg t) - Erf.poly (lowT c ++ (topT c deg).map fun w => ⟨w, 0x00000000#32⟩) x| ≤ ((reachP c deg Q δ).2.2 : ℝ) := by
  rw [poly_append]
  refine sumD_near T hx d (fun ok => ?_) ok
  obtain ⟨f, a, b⟩ := sumW_near T.hi T.big hx e ne ok
  refine ⟨⟨f, zero_word.1, a, ?_⟩, by rw [dv_word]; exact b⟩
  change |real 0x00000000#32| ≤ _
  rw [zero_word.2, abs_zero]
  exact mul_nonneg (by positivity) ((abs_nonneg _).trans a)

/-- The bounds of the kernel for the branches. -/
theorem branch_bounds {b : ℕ} (hb : b < 7) : boundOk b = true := List.all_eq_true.mp bounds_ok b (List.mem_range.mpr hb)


/-! ### The polynomials of the code against the function -/

theorem length_ok : ∀ b < 7, (codeInts b).length ≤ codeDeg b + 1 := by decide +kernel
/-- The first polynomial is exact at 0. -/
theorem head_zero : (fitDiff 0 0).headD 0 = 0 ∧ total (fitDiff 0 0) ≤ 2^(89+5*codeDeg 0) := by decide +kernel

theorem fit_ev {b i : ℕ} (hb : b < 7) (t : ℝ) : ev (fitDiff b i) t/2^(149+5*codeDeg b) =
    ev (codeInts b) ((i+t-codeMid b)/32)/2^149 - ev (dCell i) t/2^110 := by
  rw [fitDiff, ev_sub, ev_move, ev_line _ _ _ _ (length_ok b hb), ev_scaled]
  push_cast
  rw [show (39+5*codeDeg b) = 39 + 5*codeDeg b from rfl, pow_add 2 149, pow_add 2 39,
    show t + ((i:ℝ) - codeMid b) = i + t - codeMid b by ring, show (2:ℝ)^5 = 32 by norm_num]
  field_simp

/-- **The polynomial of a branch in a cell.** -/
theorem code_fit {b i : ℕ} (hb : b < 7) (h : AsIf.Dawsn.fitOk b i = true) (hi : i ≤ 320) {t : ℝ} (ht : |t| ≤ 1) :
    |ev (codeInts b) ((i+t-codeMid b)/32)/2^149 - dawson (i/32+t/32)| ≤ (fitOf b i:ℝ)/2^60 + 1/2^86 := by
  have a : |ev (fitDiff b i) t| ≤ (fitOf b i:ℝ)*2^(89+5*codeDeg b) :=
    (ev_total _ ht).trans (by exact_mod_cast fitOk_spec h)
  have e := fit_ev (i := i) hb t
  have c := cell_dawson hi ht
  have a : |ev (fitDiff b i) t/2^(149+5*codeDeg b)| ≤ (fitOf b i:ℝ)/2^60 := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^(149+5*codeDeg b)), div_le_div_iff₀ (by positivity) (by positivity)]
    refine (mul_le_mul_of_nonneg_right a (by positivity)).trans (le_of_eq ?_)
    rw [mul_assoc, ← pow_add]; congr 2; ring
  rw [e] at a
  exact (abs_sub_le _ _ _).trans (add_le_add a c)

/-- Next to 0 the error is relative. -/
theorem code_first {t : ℝ} (t0 : 0 ≤ t) (ht : t ≤ 1) :
    |ev (codeInts 0) (t/32)/2^149 - dawson (t/32)| ≤ t/2^60 + 1/2^86 := by
  have ta : |t| ≤ 1 := by rw [abs_of_nonneg t0]; exact ht
  obtain ⟨z, T⟩ := head_zero
  have e := fit_ev (b := 0) (i := 0) (by decide) t
  have c := cell_dawson (i := 0) (by decide) ta
  rw [ev_head, z] at e
  have tail : total (fitDiff 0 0).tail ≤ total (fitDiff 0 0) := by
    cases fitDiff 0 0 with
    | nil => exact le_rfl
    | cons a l => simp only [List.tail_cons, total]; omega
  have a : |ev (fitDiff 0 0).tail t| ≤ 2^(89+5*codeDeg 0) :=
    (ev_total _ ta).trans (by exact_mod_cast tail.trans T)
  have a : |((0:ℤ):ℝ) + t*ev (fitDiff 0 0).tail t| /2^(149+5*codeDeg 0) ≤ t/2^60 := by
    rw [Int.cast_zero, zero_add, abs_mul, abs_of_nonneg t0, div_le_div_iff₀ (by positivity) (by positivity)]
    calc t*|ev (fitDiff 0 0).tail t| * 2^60 ≤ t*2^(89+5*codeDeg 0)*2^60 := by gcongr
      _ = _ := by rw [mul_assoc, ← pow_add]; congr 2
  rw [← abs_of_pos (by positivity : (0:ℝ) < 2^(149+5*codeDeg 0)), ← abs_div, e] at a
  have m : ((codeMid 0 : ℤ) : ℝ) = 0 := by simp [codeMid]
  simp only [m, Nat.cast_zero, zero_add, _root_.sub_zero, zero_div] at a c
  exact (abs_sub_le _ _ _).trans (add_le_add a c)

theorem ev_small {b : ℕ} (hb : b ≤ 2) (x : ℝ) :
    ev (codeInts b) x/2^149 = x*Erf.poly (lowT ASIF_DAWSN_M0 ++ (topT ASIF_DAWSN_M0 20).map fun w => ⟨w, 0x00000000#32⟩) (x^2) := by
  have c : Nat.ble b 2 = true := Nat.ble_eq.mpr hb
  rw [codeInts, codeT, c, Bool.cond_true, Bool.cond_true, ev_odd, ev_ints]
  field_simp
theorem ev_seg {s : ℕ} (x : ℝ) :
    ev (codeInts (s+3)) x/2^149 = Erf.poly (lowT (segC s) ++ (topT (segC s) 18).map fun w => ⟨w, 0x00000000#32⟩) x := by
  have c : Nat.ble (s+3) 2 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
  rw [codeInts, codeT, c, Bool.cond_false, Bool.cond_false, ev_ints, Nat.add_sub_cancel]
  field_simp

/-! ### The code up to 8 -/

theorem dawson_big {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 10) : 1/32 ≤ dawson x := by
  have a := table_near 320 (by decide)
  have p : 2^110 + 32*2^30 ≤ 32*pointAt 320 := by decide +kernel
  have p : (2:ℝ)^110 + 32*2^30 ≤ 32*(pointAt 320:ℝ) := by exact_mod_cast p
  rw [show ((320 : ℕ) : ℝ)/32 = 10 by norm_num] at a
  refine le_trans ?_ (falling one_pos peak.2 h1 (h1.trans h2) h2)
  have a := (abs_le.mp a).2
  generalize (pointAt 320:ℝ) = P at *
  norm_num at *
  linarith

/-- The values are not small. -/
theorem dawson_ge {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 10) : x/320 ≤ dawson x := by
  rcases le_total x 1 with h | h
  · have := dawson_low h0
    have : x^3 ≤ x := by calc x^3 = x*x^2 := by ring
      _ ≤ x*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ h0 h) h0
      _ = x := mul_one x
    linarith
  · have := dawson_big h h1; linarith

/-- What the code has to satisfy: it rounds a value within the allowed distance. -/
def Admits (b : ℕ) (x : ℝ) (y : W) : Prop := ∃ V, Nearest V y ∧ |V - dawson x| ≤ allow b x

theorem eps_small : ∀ b < 8, epsOf b ≤ 285 := by decide

theorem pos_of_near {b : ℕ} (hb : b < 8) {x V : ℝ} (x0 : 0 < x) (x1 : x ≤ 10) (big : 2 < b → 1 ≤ x)
    (h : |V - dawson x| ≤ allow b x) : 0 < V := by
  have g := dawson_ge x0.le x1
  have e : (epsOf b:ℝ) ≤ 285 := by exact_mod_cast eps_small b hb
  have a : allow b x ≤ 285*x/2^48 := by
    unfold allow
    by_cases c : b ≤ 2
    · rw [Nat.ble_eq.mpr c, Bool.cond_true]; gcongr
    · rw [show Nat.ble b 2 = false by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; exact c, Bool.cond_false]
      have := big (by omega)
      gcongr
  have := (abs_le.mp (h.trans a)).1
  norm_num at *
  linarith

theorem admits_out {b : ℕ} (hb : b < 8) {r : DF} {x : ℝ} (f1 : finite r.hi) (f2 : finite r.lo) (x0 : 0 < x) (x1 : x ≤ 10)
    (big : 2 < b → 1 ≤ x) (h : |dv r - dawson x| ≤ allow b x) : Admits b x (out r) :=
  ⟨dv r, sum_nearest f1 f2 (pos_of_near hb x0 x1 big h), h⟩

/-- The bounds of the first three branches as real numbers. -/
theorem small_bounds : ∀ b < 3, ∃ Q δ A e : ℚ, boundsT.getD b (0, 0, 0, 0) = (Q, δ, A, e) ∧ topT ASIF_DAWSN_M0 20 ≠ [] ∧
    (reachP ASIF_DAWSN_M0 20 Q δ).1 = true ∧ (reachP ASIF_DAWSN_M0 20 Q δ).2.1 ≤ A ∧ (reachP ASIF_DAWSN_M0 20 Q δ).2.2 ≤ e := by
  intro b hb
  have h := branch_bounds (b := b) (by omega)
  have c : Nat.ble b 2 = true := Nat.ble_eq.mpr (by omega)
  unfold boundOk at h
  simp only [c, Bool.cond_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨_, _, _, _, rfl, (lowT_ne _).1, h.1.1, h.1.2, h.2⟩
theorem seg_bounds : ∀ s < 4, ∃ Q δ A e : ℚ, boundsT.getD (s+3) (0, 0, 0, 0) = (Q, δ, A, e) ∧ topT (segC s) 18 ≠ [] ∧
    (reachP (segC s) 18 Q δ).1 = true ∧ (reachP (segC s) 18 Q δ).2.1 ≤ A ∧ (reachP (segC s) 18 Q δ).2.2 ≤ e := by
  intro s hs
  have h := branch_bounds (b := s+3) (by omega)
  have c : Nat.ble (s+3) 2 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
  unfold boundOk at h
  simp only [c, Bool.cond_false, Bool.and_eq_true, decide_eq_true_eq, Nat.add_sub_cancel] at h
  exact ⟨_, _, _, _, rfl, (lowT_ne _).2, h.1.1, h.1.2, h.2⟩

/-- The ranges and the constants of the first three branches. -/
theorem small_table : ∀ b < 3, ∀ Q δ A e : ℚ, boundsT.getD b (0, 0, 0, 0) = (Q, δ, A, e) →
    1/2^20 ≤ A ∧ A ≤ 4 ∧ (∀ x : ℚ, x = [1/2, 1, 5/4].getD b 0 → x^2*(1+1/2^23) + 1/2^100 ≤ Q ∧ (x^2/2^24)*(1+1/2^20) + 1/2^140 ≤ δ) ∧
    (e + (2+1/2^6)/2^48*A)*2^60 + cond (Nat.beq b 0) 600 (cond (Nat.beq b 1) 4100 270100) ≤ epsOf b*2^12 := by
  intro b hb Q δ A e h
  match b, hb with
  | 0, _ | 1, _ | 2, _ =>
    simp only [boundsT, List.getD_cons_zero, List.getD_cons_succ, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    refine ⟨by norm_num, by norm_num, fun x hx => ?_, by norm_num [epsOf]⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ] at hx
    subst hx
    constructor <;> norm_num

/-- The square of the argument in the bounds. -/
theorem arg_room {z Y Q δ : ℝ} (z0 : 0 ≤ z) (h : z ≤ Y) (hQ : Y*(1+1/2^23) + 1/2^100 ≤ Q) (hδ : Y/2^24*(1+1/2^20) + 1/2^140 ≤ δ) :
    |z| ≤ Q*(1+1/2^20) ∧ 8388609/2^47*z + 1/2^149 ≤ δ ∧ (∀ h, |h - z| ≤ 8388609/2^47*z + 1/2^149 → |h| ≤ Q) ∧
      8388609/2^47*z + 1/2^148 ≤ (1+1/2^9)/2^24*Q := by
  rw [abs_of_nonneg z0]
  refine ⟨?_, ?_, fun h e => ?_, ?_⟩
  · norm_num at *; linarith
  · norm_num at *; linarith
  · have e := abs_le.mp e
    rw [abs_le]
    constructor <;> norm_num at * <;> linarith
  · norm_num at *; linarith

theorem small_value {b : ℕ} (hb : b < 3) {a : W} (fa : finite a) (x0 : 1/2^13 ≤ real a)
    (x1 : real a ≤ (([1/2, 1, 5/4].getD b 0 : ℚ) : ℝ)) :
    finite (smallPair a).hi ∧ finite (smallPair a).lo ∧
      |dv (smallPair a) - ev (codeInts b) (real a)/2^149| ≤
        real a*((epsOf b*2^12 - (cond (Nat.beq b 0) 600 (cond (Nat.beq b 1) 4100 270100) : ℚ) : ℚ) : ℝ)/2^60 := by
  obtain ⟨Q, δ, A, e, hT, ne, ok, hA, he⟩ := small_bounds b hb
  obtain ⟨A0, A4, hx, room⟩ := small_table b hb Q δ A e hT
  obtain ⟨hQ, hδ⟩ := hx _ rfl
  have x2 : (([1/2, 1, 5/4].getD b 0 : ℚ) : ℝ) ≤ 5/4 := by
    match b, hb with
    | 0, _ | 1, _ | 2, _ => simp only [List.getD_cons_zero, List.getD_cons_succ]; norm_num
  have xp : 0 < real a := lt_of_lt_of_le (by positivity) x0
  generalize ([1/2, 1, 5/4].getD b 0 : ℚ) = X at *
  have hQ : (X:ℝ)^2*(1+1/2^23) + 1/2^100 ≤ Q := by ratcast hQ
  have hδ : (X:ℝ)^2/2^24*(1+1/2^20) + 1/2^140 ≤ δ := by ratcast hδ
  have sqx : real a*real a ≤ (X:ℝ)^2 := by rw [sq]; exact mul_le_mul x1 x1 xp.le (xp.le.trans x1)
  have sq0 : 0 ≤ real a*real a := by positivity
  have sq1 : (X:ℝ)^2 ≤ 2 := by nlinarith
  obtain ⟨f1, f2, d, r1, r2⟩ := prod_real fa fa (by rw [abs_of_nonneg sq0]; exact (sqx.trans sq1).trans (by norm_num))
  rw [abs_of_nonneg sq0] at r1 r2
  obtain ⟨hz, hd, hh, hl⟩ := arg_room sq0 sqx hQ hδ
  have T : Fit (Q:ℝ) (asif_df_2prod a a) := ⟨f1, f2, hh _ r1, r2.trans hl⟩
  obtain ⟨F, E⟩ := evalP_near (x := real a*real a) ne T hz d (r1.trans hd) ok
  have hA : ((reachP ASIF_DAWSN_M0 20 Q δ).2.1 : ℝ) ≤ A := by exact_mod_cast hA
  have he : ((reachP ASIF_DAWSN_M0 20 Q δ).2.2 : ℝ) ≤ e := by exact_mod_cast he
  have F := F.mono hA
  have E := E.trans he
  have A0 : (1:ℝ)/2^20 ≤ A := by ratcast A0
  have A4 : (A:ℝ) ≤ 4 := by exact_mod_cast A4
  obtain ⟨G, g⟩ := mulf_fit F fa (by rw [abs_of_pos xp]) (by
    calc (1:ℝ)/2^60 ≤ 1/2^20*(1/2^13) := by norm_num
      _ ≤ A*real a := mul_le_mul A0 x0 (by positivity) (le_trans (by positivity) A0)) (by
    calc A*real a ≤ 4*(5/4) := mul_le_mul A4 (x1.trans x2) xp.le (by norm_num)
      _ ≤ 2^60 := by norm_num)
  refine ⟨G.hi, G.lo, ?_⟩
  rw [ev_small (by omega), sq]
  change |dv (asif_df_mul_f (evalP ASIF_DAWSN_M0 20 (asif_df_2prod a a)) a) - _| ≤ _
  generalize Erf.poly _ (real a*real a) = P at *
  generalize evalP ASIF_DAWSN_M0 20 (asif_df_2prod a a) = p at *
  have m : |(dv p - P)*real a| ≤ e*real a := by rw [abs_mul, abs_of_pos xp]; exact mul_le_mul_of_nonneg_right E xp.le
  have t := abs_add_le (dv (asif_df_mul_f p a) - dv p*real a) ((dv p - P)*real a)
  rw [show dv (asif_df_mul_f p a) - dv p*real a + (dv p - P)*real a = dv (asif_df_mul_f p a) - real a*P by ring] at t
  refine t.trans ((add_le_add g m).trans ?_)
  have room : ((e:ℝ) + (2+1/2^6)/2^48*A)*2^60 ≤ ((epsOf b*2^12 - (cond (Nat.beq b 0) 600 (cond (Nat.beq b 1) 4100 270100) : ℚ) : ℚ) : ℝ) := by
    refine le_trans (le_of_eq ?_) ((Rat.cast_le (K := ℝ)).mpr (le_sub_iff_add_le.mpr room))
    push_cast; ring
  generalize ((epsOf b*2^12 - (cond (Nat.beq b 0) 600 (cond (Nat.beq b 1) 4100 270100) : ℚ) : ℚ) : ℝ) = R at *
  rw [le_div_iff₀ (by positivity)]
  calc ((2+1/2^6)/2^48*(A*real a) + e*real a)*2^60 = real a*((e + (2+1/2^6)/2^48*A)*2^60) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left room xp.le


/-- The arguments and the constants of the segments. -/
theorem seg_table : ∀ s < 4, ∀ Q δ A e : ℚ, boundsT.getD (s+3) (0, 0, 0, 0) = (Q, δ, A, e) →
    0 ≤ δ ∧ 0 ≤ Q ∧ e*2^60 + [91100, 28600, 9600, 1900].getD s 0 ≤ epsOf (s+3)*2^12 ∧
    Q = [1/2, 5/8, 7/8, 11/8].getD s 0 := by
  intro s hs Q δ A e h
  match s, hs with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    simp only [boundsT, List.getD_cons_zero, List.getD_cons_succ, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    refine ⟨by norm_num, by norm_num, by norm_num [epsOf], ?_⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]

theorem mid_words : ∀ s < 4, finite (segM s) ∧ val (segM s) = codeMid (s+3)*2^144 := by
  unfold finite; decide +kernel

theorem seg_value {s g m : ℕ} (hs : s < 4) {a : W} (fa : finite a) (g1 : 5 ≤ g) (g2 : g ≤ 149) (ra : real a = (m:ℝ)/2^g)
    (small : ((m:ℤ) - codeMid (s+3)*2^(g-5)).natAbs ≤ 2^24)
    (near : |(m:ℝ)/2^g - codeMid (s+3)/32| ≤ (([1/2, 5/8, 7/8, 11/8].getD s 0 : ℚ) : ℝ)) :
    finite (segPair s a).hi ∧ finite (segPair s a).lo ∧
      |dv (segPair s a) - ev (codeInts (s+3)) ((m:ℝ)/2^g - codeMid (s+3)/32)/2^149| ≤
        ((epsOf (s+3)*2^12 - ([91100, 28600, 9600, 1900].getD s 0 : ℚ) : ℚ) : ℝ)/2^60 := by
  obtain ⟨Q, δ, A, e, hT, ne, ok, hA, he⟩ := seg_bounds s hs
  obtain ⟨d0, Q0, room, hQ⟩ := seg_table s hs Q δ A e hT
  rw [← hQ] at near
  obtain ⟨fc, vc⟩ := mid_words s hs
  have P : (0:ℝ) < 2^g := by positivity
  have va : val a = (m:ℤ)*2^(149-g) := by
    have h : (val a : ℝ) = (m:ℝ)/2^g*2^149 := by rw [← ra]; unfold real; field_simp
    have p : (2:ℝ)^149 = 2^(149-g)*2^g := by rw [← pow_add]; congr 1; omega
    have h : (val a : ℝ) = (m:ℝ)*2^(149-g) := by rw [h, p]; field_simp
    exact_mod_cast h
  have diff : val a - val (segM s) = ((m:ℤ) - codeMid (s+3)*2^(g-5))*2^(149-g) := by
    rw [va, vc, sub_mul, mul_assoc, ← pow_add, show g-5+(149-g) = 144 by omega]
  obtain ⟨fu, vu⟩ := Alg.fsub_exact fa fc (fits_of (((m:ℤ) - codeMid (s+3)*2^(g-5)).natAbs) (149-g) (by
    rw [diff, Int.natAbs_mul, Int.natAbs_pow]; rfl) small (by omega))
  have ru : real (fsub a (segM s)) = (m:ℝ)/2^g - codeMid (s+3)/32 := by
    have rc : real (segM s) = codeMid (s+3)/32 := by
      unfold real; rw [vc]; push_cast; rw [show (2:ℝ)^149 = 2^144*32 by norm_num]; field_simp; norm_num
    rw [← ra, ← rc]; unfold real; rw [vu]; push_cast; ring
  have T : Fit (Q:ℝ) ⟨fsub a (segM s), 0x00000000#32⟩ := by
    refine ⟨fu, zero_word.1, by rw [ru]; exact near, ?_⟩
    change |real 0x00000000#32| ≤ _
    rw [zero_word.2, abs_zero]
    have : (0:ℝ) ≤ Q := by exact_mod_cast Q0
    positivity
  have Q0' : (0:ℝ) ≤ Q := by exact_mod_cast Q0
  obtain ⟨F, E⟩ := evalP_near (x := (m:ℝ)/2^g - codeMid (s+3)/32) ne T (near.trans (by nlinarith))
    (by rw [dv_word, ru, _root_.sub_self, abs_zero]; positivity)
    (by dsimp only; rw [ru, _root_.sub_self, abs_zero]; exact_mod_cast d0) ok
  refine ⟨F.hi, F.lo, ?_⟩
  rw [ev_seg]
  change |dv (evalP (segC s) 18 ⟨fsub a (segM s), 0x00000000#32⟩) - _| ≤ _
  refine E.trans ?_
  rw [le_div_iff₀ (by positivity)]
  have he : ((reachP (segC s) 18 Q δ).2.2 : ℝ) ≤ e := by exact_mod_cast he
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans ?_
  refine le_trans (le_of_eq ?_) ((Rat.cast_le (K := ℝ)).mpr (le_sub_iff_add_le.mpr room))
  push_cast; ring

/-- The constants of the segments as real numbers. -/
theorem seg_consts : ∀ s < 4, (([91100, 28600, 9600, 1900].getD s 0 : ℚ) : ℝ) = (([91100, 28600, 9600, 1900].getD s 0 : ℕ) : ℝ) := by
  intro s hs
  interval_cases s <;> simp only [List.getD_cons_zero, List.getD_cons_succ] <;> norm_num

/-- The fit of the first seven branches leaves room for the arithmetic. -/
theorem fit_room : ∀ s < 4, fitOf (s+3) 0 + 1 ≤ [91100, 28600, 9600, 1900].getD s 0 ∧ ∀ i, fitOf (s+3) i = fitOf (s+3) 0 := by
  intro s hs
  match s, hs with
  | 0, _ | 1, _ | 2, _ | 3, _ => exact ⟨by decide, fun _ => rfl⟩

theorem seg_admits {s i g m : ℕ} (hs : s < 4) (hi : i ≤ 320) (ok : AsIf.Dawsn.fitOk (s+3) i = true) {a : W} (fa : finite a) (g1 : 5 ≤ g)
    (g2 : g ≤ 149) (ra : real a = (m:ℝ)/2^g) (small : ((m:ℤ) - codeMid (s+3)*2^(g-5)).natAbs ≤ 2^24)
    (near : |(m:ℝ)/2^g - codeMid (s+3)/32| ≤ (([1/2, 5/8, 7/8, 11/8].getD s 0 : ℚ) : ℝ))
    {t : ℝ} (ht : |t| ≤ 1) (x : (i:ℝ)/32 + t/32 = (m:ℝ)/2^g) (x0 : 1 ≤ (m:ℝ)/2^g) (x1 : (m:ℝ)/2^g ≤ 10) :
    Admits (s+3) ((m:ℝ)/2^g) (out (segPair s a)) := by
  obtain ⟨f1, f2, h⟩ := seg_value hs fa g1 g2 ra small near
  have c := code_fit (b := s+3) (by omega) ok hi ht
  rw [show ((i:ℝ)+t-codeMid (s+3))/32 = (i:ℝ)/32 + t/32 - codeMid (s+3)/32 by ring, x] at c
  obtain ⟨r1, r2⟩ := fit_room s hs
  rw [r2 i] at c
  refine admits_out (by omega) f1 f2 (by linarith) x1 (fun _ => x0) ((abs_sub_le _ _ _).trans ((add_le_add h c).trans ?_))
  have k : Nat.ble (s+3) 2 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
  have r1 : (fitOf (s+3) 0:ℝ) + 1 ≤ (([91100, 28600, 9600, 1900].getD s 0 : ℕ) : ℝ) := by exact_mod_cast r1
  unfold allow
  rw [k, Bool.cond_false, Rat.cast_sub, seg_consts s hs, Rat.cast_mul, Rat.cast_natCast, show ((2^12 : ℚ) : ℝ) = 4096 by norm_num]
  generalize (([91100, 28600, 9600, 1900].getD s 0 : ℕ) : ℝ) = K at *
  generalize (epsOf (s+3) : ℝ) = E at *
  generalize (fitOf (s+3) 0 : ℝ) = G at *
  norm_num at *
  linarith

theorem small_admits {b i : ℕ} (hb : b < 3) (hi : i ≤ 320) (ok : AsIf.Dawsn.fitOk b i = true) {a : W} (fa : finite a) {x : ℝ} (ra : real a = x)
    (x0 : 1/2^13 ≤ x) (x1 : x ≤ (([1/2, 1, 5/4].getD b 0 : ℚ) : ℝ)) (big : b ≠ 0 → 1/2 ≤ x) (big2 : b = 2 → 1 ≤ x)
    {t : ℝ} (ht : |t| ≤ 1) (hx : (i:ℝ)/32 + t/32 = x) (low : (i:ℝ) - 1/2 ≤ i + t) : Admits b x (out (smallPair a)) := by
  obtain ⟨f1, f2, h⟩ := small_value hb fa (by rw [ra]; exact x0) (by rw [ra]; exact x1)
  rw [ra] at h
  have x2 : x ≤ 5/4 := x1.trans (by
    match b, hb with
    | 0, _ | 1, _ | 2, _ => simp only [List.getD_cons_zero, List.getD_cons_succ]; norm_num)
  have xp : 0 < x := lt_of_lt_of_le (by positivity) x0
  have c : |ev (codeInts b) x/2^149 - dawson x| ≤
      x*((cond (Nat.beq b 0) 600 (cond (Nat.beq b 1) 4100 270100) : ℚ) : ℝ)/2^60 := by
    have mid : codeMid b = 0 := by
      match b, hb with
      | 0, _ | 1, _ | 2, _ => rfl
    have g := code_fit (b := b) (by omega) ok hi ht
    rw [mid, Int.cast_zero, _root_.sub_zero, show ((i:ℝ)+t)/32 = (i:ℝ)/32 + t/32 by ring, hx] at g
    match b, hb with
    | 0, _ =>
      simp only [show Nat.beq 0 0 = true from rfl, Bool.cond_true]
      rcases Nat.eq_zero_or_pos i with z | z
      · subst z
        have t0 : 0 ≤ t := by rw [Nat.cast_zero] at hx; linarith
        have f := code_first t0 (abs_le.mp ht).2
        have e : t/32 = x := by rw [← hx]; simp
        rw [e] at f
        refine f.trans ?_
        have e : t = 32*x := by linarith
        rw [e]; norm_num at *; linarith
      · have F : fitOf 0 i = 8*i+1 := rfl
        have z : (1:ℝ) ≤ i := by exact_mod_cast z
        have x3 : ((i:ℝ) - 1/2)/32 ≤ x := by rw [← hx]; linarith
        rw [F] at g
        refine g.trans ?_
        push_cast
        norm_num at x3 ⊢
        linarith
    | 1, _ =>
      have F : fitOf 1 i = 2000 := rfl
      have := big (by decide)
      rw [F] at g
      refine g.trans ?_
      simp only [show Nat.beq 1 0 = false from rfl, show Nat.beq 1 1 = true from rfl, Bool.cond_true, Bool.cond_false]
      push_cast; norm_num at *; linarith
    | 2, _ =>
      have F : fitOf 2 i = 270000 := rfl
      have := big2 rfl
      rw [F] at g
      refine g.trans ?_
      simp only [show Nat.beq 2 0 = false from rfl, show Nat.beq 2 1 = false from rfl, Bool.cond_false]
      push_cast; norm_num at *; linarith
  refine admits_out (by omega) f1 f2 xp (x2.trans (by norm_num)) (fun h => absurd h (by omega)) ((abs_sub_le _ _ _).trans ((add_le_add h c).trans (le_of_eq ?_)))
  have k : Nat.ble b 2 = true := Nat.ble_eq.mpr (by omega)
  unfold allow
  rw [k, Bool.cond_true]
  push_cast
  generalize ((cond (Nat.beq b 0) 600 (cond (Nat.beq b 1) 4100 270100) : ℚ) : ℝ) = K at *
  rw [show (2:ℝ)^60 = 2^48*2^12 by norm_num]
  field_simp
  ring


/-! ### The code from 8 on: the series -/

/-- The series in `W = 1/(2x^2)`, without its factor. -/
noncomputable def asym (W : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => asym W n + oddFact (n+1)*W^(n+1)

theorem asym_series (n : ℕ) {x : ℝ} (hx : 0 < x) : asym (1/2/x^2) n = 2*x*series (n+1) x := by
  induction n with
  | zero => simp [asym, series, oddFact]; field_simp
  | succ n ih =>
    have e : series (n+1+1) x = series (n+1) x + oddFact (n+1)/2^(n+1+1)/x^(2*(n+1)+1) := rfl
    rw [asym, ih, e, mul_add, div_pow, ← pow_mul, pow_succ x, pow_succ (2:ℝ) (n+1), one_div_pow]
    congr 1
    have a : x^(2*(n+1)) ≠ 0 := by positivity
    have b : (2:ℝ)^(n+1) ≠ 0 := by positivity
    generalize x^(2*(n+1)) = y at *
    generalize (2:ℝ)^(n+1) = z at *
    field_simp

theorem odd_reals : ∀ n < 15, finite (ofInt ((2#32 * (1#32 + BitVec.ofNat 32 n)) - 1#32)) ∧
    val (ofInt ((2#32 * (1#32 + BitVec.ofNat 32 n)) - 1#32)) = (2*n+1)*2^149 := by
  unfold finite; decide +kernel

theorem term_step {y m t c w T W A E Q δ : ℝ} (e1 : |m - t*w| ≤ (6+1/2^4)/2^48*(A*Q))
    (e2 : |y - m*c| ≤ (2+1/2^6)/2^48*(A*Q*(1+1/2^19)*c)) (eT : |t - T| ≤ E) (ht : |t| ≤ (1+1/2^23)*A)
    (hW : |W| ≤ Q) (d : |w - W| ≤ δ) (c0 : 0 ≤ c) :
    |y - T*c*W| ≤ (E*Q + A*(1+1/2^19)*δ + (6+1/2^4)/2^48*(A*Q))*c + (2+1/2^6)/2^48*(A*Q*(1+1/2^19)*c) := by
  have m1 : |(t - T)*W| ≤ E*Q := mul_le_abs eT hW
  have A0 : 0 ≤ A := by have := (abs_nonneg t).trans ht; linarith
  have m2 : |t*(w - W)| ≤ A*(1+1/2^19)*δ :=
    (mul_le_abs ht d).trans (mul_le_mul_of_nonneg_right (by linarith) ((abs_nonneg _).trans d))
  have m3 : |m - T*W| ≤ E*Q + A*(1+1/2^19)*δ + (6+1/2^4)/2^48*(A*Q) := by
    have t1 := abs_add_le (m - t*w) ((t - T)*W)
    have t2 := abs_add_le (m - t*w + (t - T)*W) (t*(w - W))
    rw [show m - t*w + (t - T)*W + t*(w - W) = m - T*W by ring] at t2
    linarith
  have m4 : |(m - T*W)*c| ≤ (E*Q + A*(1+1/2^19)*δ + (6+1/2^4)/2^48*(A*Q))*c := by
    rw [abs_mul, abs_of_nonneg c0]; exact mul_le_mul_of_nonneg_right m3 c0
  have t := abs_add_le (y - m*c) ((m - T*W)*c)
  rw [show y - m*c + (m - T*W)*c = y - T*c*W by ring] at t
  linarith

theorem one_word : finite 0x3f800000#32 := by unfold finite; decide +kernel
theorem one_fit : Fit 1 one ∧ dv one = 1 := by
  have r : real 0x3f800000#32 = 1 := real_one
  refine ⟨⟨one_word, zero_word.1, by change |real 0x3f800000#32| ≤ _; rw [r, abs_one], ?_⟩, ?_⟩
  · change |real 0x00000000#32| ≤ _; rw [zero_word.2, abs_zero]; positivity
  · rw [one, dv_word, r]

section
variable {w : DF} {W : ℝ} {Q δ : ℚ}

theorem farTerm_near (F : Fit (Q:ℝ) w) (hW : |W| ≤ Q) (d : |dv w - W| ≤ δ) : ∀ n ≤ 15, (reachT Q δ n).1 = true →
    Fit ((reachT Q δ n).2.1 : ℝ) (farTerm w n) ∧ |dv (farTerm w n) - oddFact n*W^n| ≤ ((reachT Q δ n).2.2 : ℝ)
  | 0, _, _ => by
    obtain ⟨a, b⟩ := one_fit
    simp only [reachT, farTerm, oddFact]
    refine ⟨by exact_mod_cast a, by rw [b]; simp⟩
  | n+1, hn, ok => by
    simp only [reachT, Bool.and_eq_true, decide_eq_true_eq] at ok ⊢
    have ih := farTerm_near F hW d n (by omega)
    generalize reachT Q δ n = R at *
    obtain ⟨⟨ok, x0⟩, x1⟩ := ok
    obtain ⟨T, e⟩ := ih ok
    have x0 : (1:ℝ)/2^60 ≤ R.2.1*Q := by ratcast x0
    have x1 : (R.2.1:ℝ)*Q ≤ 2^20 := by exact_mod_cast x1
    obtain ⟨G, g⟩ := mul_fit T F x0 (x1.trans (by norm_num))
    obtain ⟨fc, vc⟩ := odd_reals n (by omega)
    have rc : real (ofInt ((2#32 * (1#32 + BitVec.ofNat 32 n)) - 1#32)) = 2*n+1 := by
      unfold real; rw [vc]; push_cast; field_simp; norm_num
    have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have n1 : (n:ℝ) ≤ 14 := by exact_mod_cast (by omega : n ≤ 14)
    have c1 : (1:ℝ) ≤ 2*n+1 := by linarith
    have p0 : (0:ℝ) ≤ R.2.1*Q := le_trans (by positivity) x0
    obtain ⟨H, h⟩ := mulf_fit (Q := 2*n+1) G fc (by rw [rc, abs_of_nonneg (by linarith)]) (by
      calc (1:ℝ)/2^60 ≤ R.2.1*Q := x0
        _ = R.2.1*Q*1*1 := by ring
        _ ≤ R.2.1*Q*(1+1/2^19)*(2*n+1) := by gcongr; norm_num) (by
      calc (R.2.1:ℝ)*Q*(1+1/2^19)*(2*n+1) ≤ 2^20*(1+1/2^19)*(2*14+1) := by gcongr
        _ ≤ 2^60 := by norm_num)
    rw [rc] at h
    have o : (oddFact (n+1) : ℝ)*W^(n+1) = oddFact n*W^n*(2*n+1)*W := by simp only [oddFact]; push_cast; ring
    have hh : farTerm w (n+1) = asif_df_mul_f (asif_df_mul (farTerm w n) w) (ofInt ((2#32 * (1#32 + BitVec.ofNat 32 n)) - 1#32)) := rfl
    rw [hh, o]
    push_cast
    exact ⟨H, term_step g h e T.size.1 hW d (by linarith)⟩

theorem farSum_near (F : Fit (Q:ℝ) w) (hW : |W| ≤ Q) (d : |dv w - W| ≤ δ) : ∀ n ≤ 15, (reachS Q δ n).1 = true →
    Fit ((reachS Q δ n).2.1 : ℝ) (farSum w n) ∧ |dv (farSum w n) - asym W n| ≤ ((reachS Q δ n).2.2 : ℝ) ∧
      1 ≤ ((reachS Q δ n).2.1 : ℝ)
  | 0, _, _ => by
    obtain ⟨a, b⟩ := one_fit
    simp only [reachS, farSum, asym]
    refine ⟨by exact_mod_cast a, by rw [b]; simp, by simp⟩
  | n+1, hn, ok => by
    simp only [reachS, Bool.and_eq_true, decide_eq_true_eq] at ok ⊢
    have ih := farSum_near F hW d n (by omega)
    have t := farTerm_near F hW d (n+1) hn
    generalize reachS Q δ n = R at *
    generalize reachT Q δ (n+1) = S at *
    obtain ⟨⟨ok, ok'⟩, x1⟩ := ok
    obtain ⟨T, e, l⟩ := ih ok
    obtain ⟨U, u⟩ := t ok'
    have s0 : (0:ℝ) ≤ S.2.1 := (abs_nonneg _).trans U.big
    have x1 : (R.2.1:ℝ) + S.2.1 ≤ 2^20 := by exact_mod_cast x1
    obtain ⟨G, g⟩ := add_fit T U (le_trans (by norm_num) (l.trans (le_add_of_nonneg_right s0))) (x1.trans (by norm_num))
    have hh : farSum w (n+1) = asif_df_add (farSum w n) (farTerm w (n+1)) := rfl
    rw [hh, asym]
    push_cast
    refine ⟨G, ?_, by nlinarith⟩
    generalize asif_df_add (farSum w n) (farTerm w (n+1)) = y at *
    generalize (oddFact (n+1) : ℝ)*W^(n+1) = O at *
    have t1 := abs_add_le (dv y - (dv (farSum w n) + dv (farTerm w (n+1)))) (dv (farSum w n) - asym W n)
    have t2 := abs_add_le (dv y - (dv (farSum w n) + dv (farTerm w (n+1))) + (dv (farSum w n) - asym W n)) (dv (farTerm w (n+1)) - O)
    rw [show dv y - (dv (farSum w n) + dv (farTerm w (n+1))) + (dv (farSum w n) - asym W n) + (dv (farTerm w (n+1)) - O) =
      dv y - (asym W n + O) by ring] at t2
    linarith

end

/-- Whether the series with `n` terms is near enough at `i/32`, in rational numbers. -/
def seriesQ : ℕ → ℚ → ℚ
  | 0, _ => 0
  | n+1, x => seriesQ n x + oddFact n/2^(n+1)/x^(2*n+1)
def startOk (n i : ℕ) : Bool :=
  decide (|(pointAt i:ℚ)/2^110 - seriesQ n ((i:ℚ)/32)| + (i:ℚ)/2^96 ≤ (oddFact n:ℚ)/2^n/((i:ℚ)/32)^(2*n+1)) &&
  decide (((2*n+1 : ℕ) : ℚ) ≤ ((i:ℚ)/32)^2)
theorem seriesQ_cast (n : ℕ) (x : ℚ) : ((seriesQ n x : ℚ) : ℝ) = series n x := by
  induction n with
  | zero => simp [seriesQ, series]
  | succ n ih => rw [seriesQ, series]; push_cast; rw [ih]
theorem starts_ok : startOk 16 256 = true ∧ ∀ k < 26, 3 ≤ k → startOk (AsIf.Erfcx.termsOf k) 320 = true := by decide +kernel

/-- **The partial sums of the series.** -/
theorem series_from {n i : ℕ} (ok : startOk n i = true) (i0 : 0 < i) (hi : i ≤ 321) {x : ℝ} (h : (i:ℝ)/32 ≤ x) :
    |dawson x - series n x| ≤ oddFact n/2^n/x^(2*n+1) := by
  rw [startOk, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at ok
  obtain ⟨a, b⟩ := ok
  have a : |(pointAt i:ℝ)/2^110 - series n ((i:ℝ)/32)| + (i:ℝ)/2^96 ≤ (oddFact n:ℝ)/2^n/((i:ℝ)/32)^(2*n+1) := by
    have a := (Rat.cast_le (K := ℝ)).mpr a
    push_cast at a
    rw [seriesQ_cast] at a
    push_cast at a
    exact a
  have b : 2*(n:ℝ)+1 ≤ ((i:ℝ)/32)^2 := by
    have b := (Rat.cast_le (K := ℝ)).mpr b
    push_cast at b; exact b
  have i1 : (0:ℝ) < i/32 := by have : (0:ℝ) < i := by exact_mod_cast i0
                               positivity
  refine series_near i1 b (le_trans ?_ a) h
  have t := table_near i hi
  rw [abs_sub_comm] at t
  have := abs_sub_le (dawson (i/32)) ((pointAt i:ℝ)/2^110) (series n (i/32))
  linarith

theorem near_side {y z e : ℝ} (h : |y - z| ≤ e) : z - e ≤ y ∧ y ≤ z + e := by
  have := abs_le.mp h; constructor <;> linarith

/-- `1/(2a^2)` in the code. -/
theorem far_arg {a : W} (fa : finite a) (x0 : 8 ≤ real a) (x1 : real a ≤ 2^20) :
    Fit (((1/128+1/2^20 : ℚ) : ℚ) : ℝ) (farArg a) ∧ |dv (farArg a) - 1/2/real a^2| ≤ ((15/2^55 : ℚ) : ℝ) := by
  have h : finite 0x3f000000#32 ∧ real 0x3f000000#32 = 1/2 := by
    refine ⟨by unfold finite; decide +kernel, ?_⟩
    unfold real; rw [show val 0x3f000000#32 = 2^148 by decide +kernel]; push_cast; norm_num
  have ok : Ok ⟨0x3f000000#32, 0x00000000#32⟩ := ⟨h.1, zero_word.1, by
    change |real 0x00000000#32| ≤ _; rw [zero_word.2, abs_zero]; positivity⟩
  have z0 : 64 ≤ real a*real a := by nlinarith
  have z1 : real a*real a ≤ 2^40 := by nlinarith
  obtain ⟨fp, ep⟩ := mul_real fa fa (by rw [abs_of_pos (by linarith)]; exact z1.trans (by norm_num))
  have big : 1/2^40 ≤ real a := le_trans (by norm_num) x0
  obtain ⟨oq, dq⟩ := Asin.prod_ok fa fa fp big big
  have hh : (asif_df_2prod a a).hi = fmul a a := rfl
  rw [abs_of_pos (by linarith : 0 < real a*real a), ← hh] at ep
  rw [sq]
  have e2 : farArg a = asif_df_div ⟨0x3f000000#32, 0x00000000#32⟩ (asif_df_2prod a a) := rfl
  rw [e2]
  generalize asif_df_2prod a a = q at *
  generalize real a*real a = z at *
  have ep := near_side ep
  obtain ⟨o, -, d⟩ := df_div_pair ok oq (by norm_num at *; linarith) (by norm_num at *; linarith)
    (by change 1/2^4 ≤ |real 0x3f000000#32|; rw [h.2]; norm_num [abs_of_pos]) (by change |real 0x3f000000#32| ≤ 4; rw [h.2]; norm_num [abs_of_pos])
  change |dv q*dv _ - _| ≤ _*|real 0x3f000000#32| at d
  rw [dv_word, h.2, dq, abs_of_pos (by norm_num : (0:ℝ) < 1/2)] at d
  generalize asif_df_div ⟨0x3f000000#32, 0x00000000#32⟩ q = w at *
  have zp : 0 < z := by linarith
  have e : |dv w - 1/2/z| ≤ ((15/2^55 : ℚ) : ℝ) := by
    rw [show dv w - 1/2/z = (z*dv w - 1/2)/z by field_simp, abs_div, abs_of_pos zp, div_le_iff₀ zp]
    refine d.trans ?_
    push_cast
    calc (7/2^48 + 1/2^53)*(1/2) ≤ 15/2^55*(64:ℝ) := by norm_num
      _ ≤ _ := by gcongr
  refine ⟨Fit.of_ok o (B := 1/128+1/2^40) ?_ (by push_cast; norm_num) (by norm_num), e⟩
  have a1 : 1/2/z ≤ 1/128 := by rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have a0 : 0 ≤ 1/2/z := by positivity
  have e := abs_le.mp e
  push_cast at e
  rw [abs_le]
  constructor <;> norm_num at * <;> linarith

/-- **The series of the code.** -/
theorem far_pair {a : W} (fa : finite a) (x0 : 8 ≤ real a) (x1 : real a ≤ 2^20) :
    finite (farPair a).hi ∧ finite (farPair a).lo ∧ |dv (farPair a) - series 16 (real a)| ≤ 532/10/2^48/(2*real a) := by
  obtain ⟨F, d⟩ := far_arg fa x0 x1
  have xp : 0 < real a := by linarith
  have W1 : |1/2/real a^2| ≤ (((1/128+1/2^20 : ℚ) : ℚ) : ℝ) := by
    rw [abs_of_pos (by positivity), div_div, div_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  obtain ⟨ok, h1, h2⟩ := series_ok
  obtain ⟨S, e, -⟩ := farSum_near F W1 d 15 le_rfl ok
  have h1 : ((reachS (1/128+1/2^20) (15/2^55) 15).2.1 : ℝ) ≤ 101/100 := ((Rat.cast_le (K := ℝ)).mpr h1).trans_eq (by norm_num)
  have h2 : ((reachS (1/128+1/2^20) (15/2^55) 15).2.2 : ℝ) ≤ 46/2^48 := ((Rat.cast_le (K := ℝ)).mpr h2).trans_eq (by norm_num)
  have S := S.mono h1
  have e := e.trans h2
  rw [asym_series 15 xp] at e
  -- The sum is at least 1.
  have s0 : 1 ≤ 2*real a*series 16 (real a) := by
    rw [← asym_series 15 xp]
    have : ∀ n, 1 ≤ asym (1/2/real a^2) n := by
      intro n
      induction n with
      | zero => exact le_rfl
      | succ n ih => exact ih.trans (le_add_of_nonneg_right (by positivity))
    exact this 15
  have s1 : 1 - 46/2^48 ≤ dv (farSum (farArg a) 15) := by have := (abs_le.mp e).1; linarith
  have os : Ok (farSum (farArg a) 15) := by
    have eq : farSum (farArg a) 15 = asif_df_add (farSum (farArg a) 14) (farTerm (farArg a) 15) := rfl
    have ok14 : (reachS (1/128+1/2^20) (15/2^55) 14).1 = true ∧ (reachT (1/128+1/2^20) (15/2^55) 15).1 = true ∧
        (reachS (1/128+1/2^20) (15/2^55) 14).2.1 ≤ 2 ∧ (reachT (1/128+1/2^20) (15/2^55) 15).2.1 ≤ 2 := by decide +kernel
    obtain ⟨k1, k2, k3, k4⟩ := ok14
    obtain ⟨A, -, -⟩ := farSum_near F W1 d 14 (by decide) k1
    obtain ⟨B, -⟩ := farTerm_near F W1 d 15 le_rfl k2
    have A := A.mono (B := 2) (by exact_mod_cast k3)
    have B := B.mono (B := 2) (by exact_mod_cast k4)
    obtain ⟨-, y⟩ := add_fit A B (by norm_num) (by norm_num)
    rw [← eq] at y
    have y := (abs_le.mp y).2
    have big : (2:ℝ) + 2 ≤ 2^10 * |dv (farSum (farArg a) 14) + dv (farTerm (farArg a) 15)| := by
      have := le_abs_self (dv (farSum (farArg a) 14) + dv (farTerm (farArg a) 15))
      norm_num at *; linarith
    obtain ⟨x, p⟩ := add_pair A B (by norm_num) big
    rw [eq]; exact (ok_of_pair p).1
  obtain ⟨f2, r2⟩ := Asin.twice_real fa (by rw [abs_of_pos xp]; exact x1.trans (by norm_num))
  have od : Ok ⟨fmul 0x40000000#32 a, 0x00000000#32⟩ := ⟨f2, zero_word.1, by
    change |real 0x00000000#32| ≤ _; rw [zero_word.2, abs_zero]; positivity⟩
  have lo := (abs_le.mp S.small).2
  have hi : 1/2^4 ≤ |real (farSum (farArg a) 15).hi| := by
    refine le_trans ?_ (le_abs_self _)
    unfold dv at s1
    norm_num at *; linarith
  obtain ⟨o, -, q⟩ := df_div_pair os od (by change 1/2^4 ≤ real (fmul _ _); rw [r2]; norm_num at *; linarith)
    (by change real (fmul _ _) ≤ _; rw [r2]; norm_num at *; linarith) hi (S.big.trans (by norm_num))
  rw [dv_word, r2] at q
  have e3 : farPair a = asif_df_div (farSum (farArg a) 15) ⟨fmul 0x40000000#32 a, 0x00000000#32⟩ := rfl
  rw [e3]
  refine ⟨o.hi, o.lo, ?_⟩
  have q := q.trans (mul_le_mul_of_nonneg_left S.big (by positivity))
  generalize asif_df_div (farSum (farArg a) 15) ⟨fmul 0x40000000#32 a, 0x00000000#32⟩ = r at *
  generalize dv (farSum (farArg a) 15) = s at *
  generalize series 16 (real a) = V at *
  have t := abs_add_le (2*real a*dv r - s) (s - 2*real a*V)
  rw [show 2*real a*dv r - s + (s - 2*real a*V) = (dv r - V)*(2*real a) by ring, abs_mul, abs_of_pos (by linarith : 0 < 2*real a)] at t
  rw [le_div_iff₀ (by linarith)]
  refine t.trans ((add_le_add q e).trans (by norm_num))

/-- `D` is above the first term of its series. -/
theorem dawson_above {n i : ℕ} (ok : startOk (n+1) i = true) (i0 : 0 < i) (hi : i ≤ 321) {x : ℝ} (h : (i:ℝ)/32 ≤ x)
    (small : (oddFact (n+1):ℝ)/2^(n+1)/x^(2*(n+1)) ≤ 1/2^50) : 1/(2*x)*(1 - 1/2^49) ≤ dawson x ∧
    |dawson x - series (n+1) x| ≤ 1/2^50/x := by
  have i1 : (0:ℝ) < i := by exact_mod_cast i0
  have xp : 0 < x := lt_of_lt_of_le (by positivity) h
  have s := series_from ok i0 hi h
  have s : |dawson x - series (n+1) x| ≤ 1/2^50/x := by
    refine s.trans ?_
    rw [pow_succ x, ← div_div]
    gcongr
  have a := asym_series n xp
  have one : 1 ≤ asym (1/2/x^2) n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have : ∀ n, 1 ≤ asym (1/2/x^2) n := by
        intro n
        induction n with
        | zero => exact le_rfl
        | succ n ih => exact ih.trans (le_add_of_nonneg_right (by positivity))
      exact this _
  rw [a] at one
  have v : 1/(2*x) ≤ series (n+1) x := by rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨?_, s⟩
  have b := (abs_le.mp s).1
  have e : 1/(2*x)*(1 - 1/2^49) = 1/(2*x) - 1/2^50/x := by field_simp
  rw [e]; linarith

/-- **From 8 on the error is relative.** -/
theorem far_series {a : W} (fa : finite a) (x0 : 8 ≤ real a) (x1 : real a ≤ 2^20) :
    ∃ V, Nearest V (out (farPair a)) ∧ |V - dawson (real a)| ≤ 54/2^48*dawson (real a) ∧ |V - dawson (real a)| ≤ 537/10/2^48/(2*real a) := by
  have xp : 0 < real a := by linarith
  obtain ⟨f1, f2, h⟩ := far_pair fa x0 x1
  have e : ((256:ℕ):ℝ)/32 = 8 := by norm_num
  obtain ⟨g, s⟩ := dawson_above (n := 15) starts_ok.1 (by decide) (by decide) (x := real a) (by rw [e]; exact x0) (by
    have n : (oddFact 16:ℝ)/2^16 ≤ 1/2^50*8^(2*16) := by
      have : (oddFact 16*2^50 : ℕ) ≤ 2^16*8^32 := by decide +kernel
      have : (oddFact 16:ℝ)*2^50 ≤ 2^16*8^32 := by exact_mod_cast this
      rw [div_le_iff₀ (by positivity)]
      norm_num at *; linarith
    rw [div_le_iff₀ (by positivity)]
    refine n.trans ?_
    gcongr)
  have t := (abs_sub_le (dv (farPair a)) (series 16 (real a)) (dawson (real a))).trans (add_le_add h ((abs_sub_comm _ _).trans_le s))
  have t : |dv (farPair a) - dawson (real a)| ≤ 537/10/2^48*(1/(2*real a)) := by
    refine t.trans (le_of_eq_of_le (b := (532/10/2^48 + 2/2^50)*(1/(2*real a))) (by field_simp) ?_)
    gcongr; norm_num
  have p : 0 < 1/(2*real a) := by positivity
  refine ⟨_, sum_nearest f1 f2 ?_, t.trans ?_, t.trans (le_of_eq (by ring))⟩
  · have := (abs_le.mp t).1
    generalize 1/(2*real a) = u at *
    norm_num at *; linarith
  · generalize 1/(2*real a) = u at *
    norm_num at *; linarith


/-! ### From `2^14` on: the rounded reciprocal and an integer test -/

/-- The rounding function of the proofs gives the word nearest to `N/d` units. -/
theorem nearest_quotient {d : ℕ} (hd : 0 < d) (N : ℕ) {w : W} (hw : w.toNat = round F d N) :
    Nearest ((N:ℝ)/d/2^149) w := by
  have c := round_correct F hd N
  rw [F_inf, ← hw] at c
  refine ⟨c.1, fun i hi => ?_⟩
  rw [c.2 i hi]
  have D : (0:ℝ) < d := by exact_mod_cast hd
  have two : (2:ℝ)^150 = 2*2^149 := by norm_num
  have key : cut i = ((mid i : ℕ) : ℝ)/2/2^149 := by unfold cut; rw [two]; field_simp
  have m : mid i*d = d*value F.n i + d*value F.n (i+1) := by unfold mid; ring
  have p : (2:ℝ)^149 ≠ 0 := by positivity
  rw [key, div_lt_div_iff_of_pos_right (by positivity), div_left_inj₀ p, div_lt_div_iff₀ two_pos D,
    div_eq_div_iff two_ne_zero D.ne']
  have a : ((mid i : ℕ) : ℝ)*d < N*2 ↔ mid i*d < 2*N := by rw [mul_comm (2:ℕ)]; exact_mod_cast Iff.rfl
  have b : ((mid i : ℕ) : ℝ)*d = N*2 ↔ mid i*d = 2*N := by rw [mul_comm (2:ℕ)]; exact_mod_cast Iff.rfl
  rw [a, b, m]
  exact Iff.rfl

/-- The reciprocal of a word is not a midpoint. -/
theorem cut_ne {m k : ℕ} (hm : (m:ℝ)*2^k < 2^173) (i : ℕ) : cut i*(m*2^k/2^23) ≠ 1 := by
  obtain ⟨M, e, eq, ub, -, lb⟩ := mid_spec i
  intro h
  have form : cut i*(m*2^k/2^23) = (((2*M+1)*(m*2^(e+k)) : ℕ) : ℝ)/2^173 := by
    unfold cut; rw [eq]; push_cast; rw [pow_add, show (2:ℝ)^173 = 2^150*2^23 by norm_num]; field_simp
  rw [form, div_eq_one_iff_eq (by positivity)] at h
  have h : (2*M+1)*(m*2^(e+k)) = 2^173 := by exact_mod_cast h
  have c : Nat.Coprime (2*M+1) (2^173) := (Nat.coprime_two_right.mpr ⟨M, rfl⟩).pow_right 173
  have one := Nat.Coprime.eq_one_of_dvd c ⟨_, h.symm⟩
  obtain rfl : M = 0 := by omega
  obtain rfl : e = 0 := by omega
  have h : m*2^k = 2^173 := by simpa only [Nat.mul_zero, Nat.zero_add, Nat.one_mul] using h
  have : (m:ℝ)*2^k = 2^173 := by exact_mod_cast h
  exact absurd hm (not_lt.mpr this.symm.le)

theorem value_next (c : ℕ) : (value F.n c : ℝ)*(1 + 1/2^24) ≤ value F.n (c+1) := by
  have s := step (n := F.n) (by decide) c
  have b : value F.n c ≤ (2^24-1) * spacing F.n c := by
    have := Division.mant_lt (n := 2^23) (by decide) c
    change Dyadic.mant (2^23) c * spacing (2^23) c ≤ (2^24-1) * spacing (2^23) c
    exact Nat.mul_le_mul_right _ (by omega)
  have : 2^24 * value F.n c + value F.n c ≤ 2^24 * value F.n (c+1) := by omega
  have : (2^24 * value F.n c + value F.n c : ℝ) ≤ 2^24 * value F.n (c+1) := by exact_mod_cast this
  norm_num at this ⊢; linarith

/-- A cut is below the next value. -/
theorem cut_lt_next {c : ℕ} (h : value F.n c < value F.n (c+1)) : cut c < (value F.n (c+1) : ℝ)/2^149 := by
  have h : (value F.n c : ℝ) < value F.n (c+1) := by exact_mod_cast h
  unfold cut mid
  rw [Nat.cast_add, show (2:ℝ)^150 = 2*2^149 by norm_num, div_mul_eq_div_div, div_lt_div_iff_of_pos_right (by positivity)]
  linarith

theorem cut_ge_value (c : ℕ) : (value F.n c : ℝ)/2^149*(1 + 1/2^25) ≤ cut c := by
  have h := value_next c
  unfold cut mid
  rw [Nat.cast_add, show (2:ℝ)^150 = 2*2^149 by norm_num, div_mul_eq_div_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
  norm_num at h ⊢; linarith

/-- The value and the cut above the word with the exponent field `f` and the significand `r`. -/
theorem word_cut {f r : ℕ} (f0 : 1 ≤ f) (r0 : 2^23 ≤ r) (r1 : r < 2^24) :
    value F.n (f*2^23 + (r-2^23)) = r*2^(f-1) ∧ cut (f*2^23 + (r-2^23)) = (2*r+1)*2^(f-1)/2^150 := by
  have v : value F.n (f*2^23 + (r-2^23)) = r*2^(f-1) := by
    rw [value_fields (by omega), show (f*2^23 + (r-2^23)) % 2^23 = r-2^23 by omega,
      show (f*2^23 + (r-2^23))/2^23 = f by omega, show 2^23 + (r-2^23) = r by omega]
  refine ⟨v, ?_⟩
  have s := step (n := F.n) (by decide) (f*2^23 + (r-2^23))
  have g : spacing F.n (f*2^23 + (r-2^23)) = 2^(f-1) := by
    unfold spacing; rw [F_n]; congr 1; omega
  unfold cut mid
  rw [s, g, v]; push_cast; ring

/-- The two first terms of the series are bounds. -/
theorem dawson_large {t : ℝ} (h : 2^14 ≤ t) :
    1/(2*t) ≤ dawson t ∧ |dawson t - (1/(2*t) + 1/(4*t^3))| ≤ 1/2^50*(1/(2*t)) := by
  have t0 : 0 < t := lt_of_lt_of_le (by positivity) h
  have s := series_from (n := 2) (i := 320) (starts_ok.2 16 (by decide) (by decide)) (by decide) (by decide) (x := t)
    (le_trans (by norm_num) h)
  have e : series 2 t = 1/(2*t) + 1/(4*t^3) := by simp [series, oddFact]; field_simp; ring
  have o : (oddFact 2:ℝ)/2^2/t^(2*2+1) = 3/2/t^4*(1/(2*t)) := by simp [oddFact]; field_simp
  rw [e, o] at s
  have q : 3/2/t^4 ≤ 1/2^50 := by
    rw [div_le_iff₀ (by positivity)]
    calc (3:ℝ)/2 ≤ 1/2^50*(2^14)^4 := by norm_num
      _ ≤ _ := by gcongr
  have p : 0 < 1/(2*t) := by positivity
  refine ⟨?_, s.trans (mul_le_mul_of_nonneg_right q p.le)⟩
  have c : 3/2/t^4*(1/(2*t)) ≤ 1/(4*t^3) := by
    have : 3 ≤ t^2 := by calc (3:ℝ) ≤ (2^14)^2 := by norm_num
      _ ≤ _ := by gcongr
    rw [show 3/2/t^4*(1/(2*t)) = 3/(4*t^3)/t^2 by field_simp; norm_num, div_le_iff₀ (by positivity), div_mul_eq_mul_div]
    gcongr; linarith
  have := (abs_le.mp s).1
  linarith

/-- The test of the code needs its second condition only. -/
theorem small_gap {m f G : ℕ} (m0 : 2^23 ≤ m) (f0 : 141 ≤ f) (d : G*(m*m) < 2^(347-2*f)) : G < 2^19 := by
  by_contra c
  have a : 2^19*(2^23*2^23) ≤ G*(m*m) := Nat.mul_le_mul (not_lt.mp c) (Nat.mul_le_mul m0 m0)
  have b : 2^(347-2*f) ≤ 2^65 := Nat.pow_le_pow_right (by decide) (by omega)
  have e : 2^65 = 2^19*(2^23*2^23) := by rw [← pow_add, ← pow_add]
  rw [e] at b
  exact absurd (d.trans_le b) (not_lt.mpr a)

/-- `m` is not a power of two, so that the product is none. -/
theorem no_power {m G e : ℕ} (m2 : 2^23 < m) (m1 : m < 2^24) : G*(m*m) ≠ 2^e := by
  intro h
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (⟨G*m, by rw [← h]; ring⟩ : m ∣ 2^e)
  rcases Nat.lt_or_ge j 24 with c | c
  · have : 2^j ≤ 2^23 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← hj] at this
    exact absurd m2 (not_lt.mpr this)
  · have : 2^24 ≤ 2^j := Nat.pow_le_pow_right (by decide) c
    rw [← hj] at this
    exact absurd m1 (not_lt.mpr this)

theorem split_compare {m G e : ℕ} (m2 : 2^23 < m) (m1 : m < 2^24) :
    (G*(m*m) < 2^e → 1 + ((G*(m*m) : ℕ) : ℝ)/(2^48*(m*m)) < 1 + 2^e/(2^48*(m*m))) ∧
      (¬ G*(m*m) < 2^e → 1 + 2^e/(2^48*(m*m)) < 1 + ((G*(m*m) : ℕ) : ℝ)/(2^48*(m*m))) := by
  have mp : (0:ℝ) < m := by exact_mod_cast (Nat.zero_le _).trans_lt m2
  have den : (0:ℝ) < 2^48*(m*m) := by positivity
  have ne := no_power (G := G) (e := e) m2 m1
  have c : ((2^e : ℕ) : ℝ) = 2^e := by rw [Nat.cast_pow, Nat.cast_two]
  generalize G*(m*m) = A at *
  rw [← c]
  generalize 2^e = B at *
  exact ⟨fun h => add_lt_add_right (div_lt_div_of_pos_right (Nat.cast_lt.mpr h) den) 1,
    fun h => add_lt_add_right (div_lt_div_of_pos_right (Nat.cast_lt.mpr (lt_of_le_of_ne (not_lt.mp h) ne.symm)) den) 1⟩

theorem quotient_code {a x : W} (ha : a.toNat < 0x7f800000) (lo : 0 < x.toNat) (hi : x.toNat < 0x7f800000) (vp : 0 < value F.n x.toNat) :
    (fdiv a x).toNat = round F (value F.n x.toNat) (value F.n a.toNat*2^149) := by
  have e := fdiv_form (a := a) (b := x) (by rw [F_sign, F_inf]; omega) (by rw [F_sign, F_inf]; omega) (by rw [F_sign]; omega)
  rw [F_sign, show x.toNat % 2^31 = x.toNat by omega, show a.toNat % 2^31 = a.toNat by omega,
    show F.q = 149 from rfl, decide_eq_false (by omega), decide_eq_false (by omega)] at e
  generalize value F.n a.toNat*2^149 = N at *
  have c := (round_correct F (d := value F.n x.toNat) vp N).1
  rw [F_inf] at c
  rw [e, BitVec.toNat_ofNat]
  simp only [Bool.xor_self, Format.pack, Bool.false_eq_true, ↓reduceIte]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt c (by norm_num))

theorem half_quotient {x : W} (lo : 0x46800000 ≤ x.toNat) (hi : x.toNat < 0x7e000000) (vp : 0 < value F.n x.toNat) :
    (fdiv 0x3f000000#32 x).toNat = round F (value F.n x.toNat) (2^148*2^149) := by
  have half : value F.n (0x3f000000#32 : W).toNat = 2^148 := by decide +kernel
  have e := quotient_code (a := 0x3f000000#32) (x := x) (by decide) (by omega) (by omega) vp
  rwa [half] at e

theorem quotient_real {v : ℝ} (h : 0 < v) : ((2^148*2^149 : ℕ) : ℝ)/v/2^149 = 1/(2*(v/2^149)) := by
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, show (2:ℝ)^149 = 2*2^148 by rw [← pow_succ']]
  have p : (0:ℝ) < 2^148 := by positivity
  generalize (2:ℝ)^148 = P at *
  field_simp

theorem half_nearest {x : W} (lo : 0x46800000 ≤ x.toNat) (hi : x.toNat < 0x7e000000) (vp : 0 < value F.n x.toNat) :
    Nearest (1/(2*real x)) (fdiv 0x3f000000#32 x) := by
  have n := nearest_quotient vp (2^148*2^149) (half_quotient lo hi vp)
  rw [quotient_real (Nat.cast_pos.mpr vp)] at n
  rw [Atan.real_of_code (a := x) (by omega)]
  exact n

theorem half_finite {x : W} (fx : finite x) (n : Nearest (1/(2*real x)) (fdiv 0x3f000000#32 x)) (h : 1 ≤ real x) :
    (fdiv 0x3f000000#32 x).toNat < 0x7f800000 := by
  have f2 : finite 0x3f000000#32 := by unfold finite; decide +kernel
  have r2 : real 0x3f000000#32 = 1/2 := by
    unfold real; rw [show val 0x3f000000#32 = 2^148 by decide +kernel]; push_cast; norm_num
  have q := (div_real f2 fx (by linarith) (by
    rw [r2, abs_of_pos (by norm_num), abs_of_pos (by linarith)]
    calc (1:ℝ)/2 ≤ 1*2^100 := by norm_num
      _ ≤ real x*2^100 := mul_le_mul_of_nonneg_right h (by positivity))).1
  have b := n.1
  generalize fdiv 0x3f000000#32 x = w at *
  unfold finite at q
  rw [F_sign, F_inf] at q
  omega

theorem tail_near {x : W} (lo : 0x46800000 ≤ x.toNat) (hi : x.toNat < 0x7e000000) :
    ∃ V, Nearest V (tailOut x) ∧ |V - dawson (real x)| ≤ 1/2^48*dawson (real x) := by
  -- The input.
  obtain ⟨m, hm⟩ : ∃ m, m = 2^23 + x.toNat%2^23 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = x.toNat/2^23 := ⟨_, rfl⟩
  have m0 : 2^23 ≤ m := by omega
  have m1 : m < 2^24 := by omega
  have f0 : 141 ≤ f := by omega
  have f1 : f < 252 := by omega
  have word : x.toNat = f*2^23 + (m-2^23) := by omega
  have code : value F.n x.toNat = m*2^(f-1) := by rw [word]; exact (word_cut (by omega) m0 m1).1
  have fx : finite x := by unfold finite; rw [F_sign, F_inf]; omega
  have M0 : (2:ℝ)^23 ≤ m := by exact_mod_cast m0
  have M1 : (m:ℝ) < 2^24 := by exact_mod_cast m1
  have mp : (0:ℝ) < m := lt_of_lt_of_le (by positivity) M0
  have rx : 2*real x = m*2^(f-126)/2^23 := by
    unfold real
    rw [val_signed, ite_eq_right (by omega), show x.toNat % 2^31 = x.toNat by omega, code]
    push_cast
    rw [show f-1 = f-126+125 by omega, pow_add, show (2:ℝ)^149 = 2^125*2^24 by norm_num]
    field_simp
  obtain ⟨u, hu⟩ : ∃ u, u = 2*real x := ⟨_, rfl⟩
  rw [← hu] at rx
  have low {k : ℕ} (h : k ≤ f - 126) : 2^k ≤ u := by
    rw [rx, le_div_iff₀ (by positivity)]
    calc (2:ℝ)^k*2^23 ≤ 2^(f-126)*2^23 := by gcongr; norm_num
      _ ≤ _ := by rw [mul_comm]; gcongr
  have u0 : 0 < u := lt_of_lt_of_le (by positivity) (low (k := 15) (by omega))
  have small : (m:ℝ)*2^(f-126) < 2^173 := by
    calc (m:ℝ)*2^(f-126) < 2^24*2^(f-126) := by gcongr
      _ = 2^(24+(f-126)) := (pow_add ..).symm
      _ ≤ 2^173 := pow_le_pow_right₀ one_le_two (by omega)
  -- The rounded reciprocal.
  have nq := half_nearest lo hi (by rw [code]; positivity)
  have fin := half_finite fx nq (by have := low (k := 15) (by omega); rw [hu] at this; norm_num at this; linarith)
  rw [← hu] at nq
  have wn := tail_nat lo (by omega) fin hm rfl
  rw [← hf] at wn
  have out : tailOut x = asif_mc_dawson_tail x (fdiv 0x3f000000#32 x) := rfl
  rw [← out] at wn
  clear out
  generalize tailOut x = w at *
  generalize fdiv 0x3f000000#32 x = q at *
  -- The value.
  obtain ⟨S, hS⟩ : ∃ S, S = if f < 151 then 1 + 2/u^2 else 1 := ⟨_, rfl⟩
  have sq : 2/u^2 ≤ 1/2^29 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (2:ℝ)*2^29 = (2^15)^2 := by norm_num
      _ ≤ u^2 := by gcongr; exact low (by omega)
      _ = _ := (one_mul _).symm
  have sq0 : 0 < 2/u^2 := by positivity
  have T00 : 1 ≤ S := by rw [hS]; split <;> linarith
  have T2 : S < 1 + 1/2^28 := by
    rw [hS]; split
    · linarith [show (1:ℝ)/2^29 < 1/2^28 by norm_num]
    · norm_num
  have side (i : ℕ) : cut i < 1/u ↔ cut i*u < 1 := by rw [lt_div_iff₀ u0]
  have side' (i : ℕ) : cut i < S/u ↔ cut i*u < S := by rw [lt_div_iff₀ u0]
  have ne (i : ℕ) : cut i*u ≠ 1 := by rw [rx]; exact cut_ne small i
  have below {i : ℕ} (h : i < q.toNat) : cut i*u < 1 := by
    rcases (nq.2 i (by omega)).mp h with c | c
    · exact (side i).mp c
    · exact absurd (by rw [c.1]; field_simp) (ne i)
  have above : 1 < cut q.toNat*u := by
    have := mt (nq.2 q.toNat fin).mpr (lt_irrefl _)
    push Not at this
    exact lt_of_le_of_ne (by by_contra c; exact absurd ((side _).mpr (not_le.mp c)) (not_lt.mpr this.1)) (ne _).symm
  have later {i : ℕ} (h : q.toNat < i) : S < cut i*u := by
    refine T2.trans ?_
    have c1 : cut q.toNat < (value F.n (q.toNat+1) : ℝ)/2^149 := cut_lt_next (value_strict (by omega))
    have c2 := cut_ge_value (q.toNat+1)
    have c3 : cut (q.toNat+1) ≤ cut i := by
      unfold cut
      have : (mid (q.toNat+1) : ℝ) ≤ mid i := by exact_mod_cast mid_mono h
      gcongr
    have c4 : 1 < (value F.n (q.toNat+1) : ℝ)/2^149*u := above.trans (by gcongr)
    calc (1:ℝ) + 1/2^28 < 1*(1 + 1/2^25) := by norm_num
      _ ≤ (value F.n (q.toNat+1) : ℝ)/2^149*u*(1 + 1/2^25) := by gcongr
      _ = (value F.n (q.toNat+1) : ℝ)/2^149*(1 + 1/2^25)*u := by ring
      _ ≤ cut i*u := by gcongr; exact c2.trans c3
  refine ⟨S/u, ?_, ?_⟩
  swap
  · -- The distance to the function.
    have tx : (2:ℝ)^14 ≤ real x := by have := low (k := 15) (by omega); rw [hu] at this; norm_num at *; linarith
    obtain ⟨g, d⟩ := dawson_large tx
    have g1 : 0 < 1/(2*real x) := by positivity
    have goal {y : ℝ} (h : |y - dawson (real x)| ≤ 1/2^48*(1/(2*real x))) : |y - dawson (real x)| ≤ 1/2^48*dawson (real x) :=
      h.trans (mul_le_mul_of_nonneg_left g (by positivity))
    apply goal
    have xp : 0 < real x := by linarith
    by_cases c : f < 151
    · have e : S/u = 1/(2*real x) + 1/(4*real x^3) := by rw [hS, ite_eq_left c, hu]; field_simp; ring
      rw [e, abs_sub_comm]
      exact d.trans (mul_le_mul_of_nonneg_right (by norm_num) g1.le)
    · have e : S/u = 1/(2*real x) := by rw [hS, ite_eq_right c, hu]
      have big : (2:ℝ)^24 ≤ real x := by have := low (k := 25) (by omega); rw [hu] at this; norm_num at *; linarith
      have c : 1/(4*real x^3) ≤ 1/2^49*(1/(2*real x)) := by
        rw [show 1/(4*real x^3) = 1/(2*real x^2)*(1/(2*real x)) by field_simp; norm_num]
        gcongr
        calc (2:ℝ)^49 = 2*(2^24)^2 := by norm_num
          _ ≤ _ := by gcongr
      have c0 : 0 < 1/(4*real x^3) := by positivity
      rw [e, abs_sub_comm]
      have d := abs_le.mp d
      rw [abs_le]
      generalize 1/(2*real x) = y at *
      generalize 1/(4*real x^3) = z at *
      constructor <;> norm_num at * <;> linarith
  -- The test decides the cut above the reciprocal.
  suffices test : (w.toNat = q.toNat + 1 ∧ cut q.toNat*u < S) ∨ (w.toNat = q.toNat ∧ S < cut q.toNat*u) by
    refine ⟨by rcases test with c | c <;> omega, fun i _ => ?_⟩
    have yes (h : cut i*u < S) (l : i < w.toNat) : i < w.toNat ↔ cut i < S/u ∨ (cut i = S/u ∧ i % 2 = 1) :=
      ⟨fun _ => .inl ((side' i).mpr h), fun _ => l⟩
    have no (h : S < cut i*u) (l : ¬ i < w.toNat) : i < w.toNat ↔ cut i < S/u ∨ (cut i = S/u ∧ i % 2 = 1) := by
      refine ⟨fun c => absurd c l, ?_⟩
      rintro (c | c)
      · exact absurd ((side' i).mp c) (not_lt.mpr h.le)
      · rw [c.1, div_mul_cancel₀ _ u0.ne'] at h; exact absurd h (lt_irrefl _)
    rcases lt_trichotomy i q.toNat with c | c | c
    · exact yes ((below c).trans_le T00) (by rcases test with d | d <;> omega)
    · rcases test with d | d
      · exact yes (by rw [c]; exact d.2) (by omega)
      · exact no (by rw [c]; exact d.2) (by omega)
    · exact no (later c) (by rcases test with d | d <;> omega)
  by_cases far : 151 ≤ f
  · right
    exact ⟨by rw [wn, ite_eq_right (by omega)]; rfl, by rw [hS, ite_eq_right (by omega)]; exact above⟩
  have far := not_le.mp far
  have scale : (2:ℝ)^(251-f)/2^150*(2^(f-126)/2^23) = 1/2^48 := by
    rw [div_mul_div_comm, ← pow_add, ← pow_add, show 251-f+(f-126) = 125 by omega]; norm_num
  by_cases p2 : m = 2^23
  · -- A power of two: the reciprocal is a word.
    right
    obtain ⟨v, c⟩ := word_cut (f := 253-f) (r := 2^23) (by omega) (le_refl _) (by norm_num)
    rw [Nat.sub_self, Nat.add_zero] at v c
    have n : ((253-f)*2^23) % 2^32 = (253-f)*2^23 := Nat.mod_eq_of_lt (by omega)
    have ru : u = 2^(f-126) := by rw [rx, p2, Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc, mul_div_cancel₀ _ (by positivity)]
    have v' : (value F.n ((253-f)*2^23) : ℝ) = 2^23*2^(252-f) := by
      rw [v, show 253-f-1 = 252-f by omega, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    have same : q = BitVec.ofNat 32 ((253-f)*2^23) := by
      refine nq.unique (nearest_exact (by rw [BitVec.toNat_ofNat, n]; omega) ?_)
      rw [BitVec.toNat_ofNat, n, v', ru, div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_add, ← pow_add,
        show 23+(252-f)+(f-126) = 149 by omega]
    have qn : q.toNat = (253-f)*2^23 := by rw [same, BitVec.toNat_ofNat, n]
    refine ⟨?_, T2.trans ?_⟩
    · rw [wn, ite_eq_right]
      · rfl
      rintro ⟨-, h, -⟩
      rw [p2] at h
      unfold recipSig at h
      rw [ite_eq_left rfl] at h
      exact absurd h (by norm_num)
    · rw [qn, c, ru, show 253-f-1 = 251-f+1 by omega, pow_succ (2:ℝ) (251-f), Nat.cast_pow, Nat.cast_ofNat,
        show ((2:ℝ)*2^23+1)*(2^(251-f)*2)/2^150*2^(f-126) = (2*2^23+1)*2*2^23*(2^(251-f)/2^150*(2^(f-126)/2^23)) by ring, scale]
      norm_num
  have m2 : 2^23 + 1 ≤ m := by omega
  have M2 : (2:ℝ)^23 + 1 ≤ m := by exact_mod_cast m2
  -- The exponent field of the reciprocal.
  have lower : (252-f)*2^23 ≤ q.toNat := by
    have : (252-f)*2^23 - 1 < q.toNat := by
      refine (nq.2 _ (by omega)).mpr (.inl ((side _).mpr ?_))
      have v := (word_cut (f := 252-f) (r := 2^23) (by omega) (le_refl _) (by norm_num)).1
      rw [Nat.sub_self, Nat.add_zero, show 252-f-1 = 251-f by omega] at v
      have c : cut ((252-f)*2^23 - 1) ≤ 2^23*2^(251-f)/2^149 := by
        have l := (cut_lt_next (c := (252-f)*2^23 - 1) (value_strict (by omega))).le
        rw [show (252-f)*2^23 - 1 + 1 = (252-f)*2^23 by omega, v, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at l
        exact l
      calc cut ((252-f)*2^23 - 1)*u ≤ 2^23*2^(251-f)/2^149*u := by gcongr
        _ = 2^24*m*(2^(251-f)/2^150*(2^(f-126)/2^23)) := by rw [rx]; ring
        _ = 2^24*m/2^48 := by rw [scale]; ring
        _ < 1 := by
          have h : (m:ℝ) < 2^24 := by exact_mod_cast m1
          rw [div_lt_one (by positivity)]
          exact (mul_lt_mul_of_pos_left h (by positivity)).trans_eq (by norm_num)
    omega
  have upper : q.toNat < (253-f)*2^23 := by
    by_contra n
    have b := below (i := (253-f)*2^23 - 1) (by omega)
    have c := (word_cut (f := 252-f) (r := 2^24-1) (by omega) (by norm_num) (by norm_num)).2
    rw [show (252-f)*2^23 + (2^24-1-2^23) = (253-f)*2^23 - 1 by omega, show 252-f-1 = 251-f by omega] at c
    rw [c, rx, show (2*((2^24-1 : ℕ) : ℝ)+1)*2^(251-f)/2^150*(m*2^(f-126)/2^23) =
      (2*((2^24-1 : ℕ) : ℝ)+1)*m*(2^(251-f)/2^150*(2^(f-126)/2^23)) by ring, scale] at b
    rw [show ((2^24-1 : ℕ) : ℝ) = 16777215 by norm_num] at b
    have h : (2*(16777215:ℝ)+1)*(2^23+1)*(1/2^48) ≤ (2*16777215+1)*m*(1/2^48) := by gcongr
    exact absurd (h.trans_lt b) (by norm_num)
  obtain ⟨r, hr⟩ : ∃ r, r = 2^23 + q.toNat % 2^23 := ⟨_, rfl⟩
  have r0 : 2^23 ≤ r := by omega
  have r1 : r < 2^24 := by omega
  have qw : q.toNat = (252-f)*2^23 + (r-2^23) := by omega
  have cq : cut q.toNat*u = ((2*r+1)*m : ℕ)/2^48 := by
    rw [qw, (word_cut (by omega) r0 r1).2, rx, show 252-f-1 = 251-f by omega,
      show (2*(r:ℝ)+1)*2^(251-f)/2^150*(m*2^(f-126)/2^23) = (2*r+1)*m*(2^(251-f)/2^150*(2^(f-126)/2^23)) by ring, scale]
    push_cast; ring
  have big : 2^48 < (2*r+1)*m := by
    rw [cq, one_lt_div (by positivity)] at above
    exact_mod_cast above
  have small : (2*r+1)*m < 2^48 + 2*m := by
    have : (2*(r-1)+1)*m < 2^48 := by
      by_cases e : r = 2^23
      · rw [e]
        calc (2*(2^23-1)+1)*m ≤ (2^24-1)*2^24 := Nat.mul_le_mul (by norm_num) m1.le
          _ < 2^48 := by norm_num
      · have b := below (i := q.toNat - 1) (by omega)
        rw [show q.toNat - 1 = (252-f)*2^23 + ((r-1)-2^23) by omega, (word_cut (by omega) (by omega) (by omega)).2, rx,
          show 252-f-1 = 251-f by omega, show (2*((r-1 : ℕ) : ℝ)+1)*2^(251-f)/2^150*(m*2^(f-126)/2^23) =
            (2*((r-1 : ℕ) : ℝ)+1)*m*(2^(251-f)/2^150*(2^(f-126)/2^23)) by ring, scale, mul_one_div, div_lt_one (by positivity)] at b
        exact_mod_cast b
    have e : (2*r+1)*m = (2*(r-1)+1)*m + 2*m := by rw [← Nat.add_mul]; congr 1; omega
    omega
  obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_lt big
  obtain ⟨G, hG⟩ : ∃ G, G = g+1 := ⟨_, rfl⟩
  rw [Nat.add_assoc, ← hG] at hg
  have rs : recipSig m q.toNat = r := by unfold recipSig; rw [ite_eq_right p2, hr]
  have md : m*(2*recipSig m q.toNat + 1) % 2^32 = G := by rw [rs, Nat.mul_comm, hg]; omega
  rw [md] at wn
  rw [cq, hg]
  -- On the scale `2^48*m^2`.
  have mm : 0 < m*m := by positivity
  have exp : 2^(347-2*f) = 2^(343-2*f)*16 := by rw [show (16:ℕ) = 2^4 by rfl, ← pow_add]; congr 1; omega
  have two : 2/u^2 = 2^(347-2*f)/(2^48*(m*m)) := by
    rw [rx, div_pow, mul_pow, ← pow_mul, div_div_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
    have : (2:ℝ)^(347-2*f)*2^((f-126)*2) = 2^95 := by rw [← pow_add]; congr 1; omega
    calc 2*((2:ℝ)^23)^2*(2^48*((m:ℝ)*(m:ℝ))) = 2^95*((m:ℝ)*(m:ℝ)) := by ring
      _ = (2:ℝ)^(347-2*f)*2^((f-126)*2)*((m:ℝ)*(m:ℝ)) := by rw [this]
      _ = _ := by ring
  have split : (((2^48 + G : ℕ) : ℝ))/2^48 = 1 + (G*(m*m) : ℕ)/(2^48*(m*m)) := by push_cast; field_simp; norm_num
  rw [split, hS, ite_eq_left far, two]
  have test : G*(m*m)/16 < 2^(343-2*f) ↔ G*(m*m) < 2^(347-2*f) := by rw [Nat.div_lt_iff_lt_mul (by decide), exp]
  have cmp := split_compare (G := G) (e := 347-2*f) m2 m1
  by_cases d : G*(m*m) < 2^(347-2*f)
  · have z : x.toNat/2^23 < 151 ∧ G < 2^19 ∧ G*(m*m)/16 < 2^(343-2*f) := ⟨by rw [← hf]; exact far, small_gap m0 f0 d, test.mpr d⟩
    rw [← hf] at z
    exact .inl ⟨wn.trans (congrArg (q.toNat + ·) (ite_eq_left z)), cmp.1 d⟩
  · exact .inr ⟨wn.trans (congrArg (q.toNat + ·) (ite_eq_right fun h => d (test.mp h.2.2))), cmp.2 d⟩


/-! ### From 10 on: the cells of the series -/

/-- A term of the series for the argument `w*2^k/128`, without the factor `64/2^k`. -/
noncomputable def far (k n : ℕ) (w : ℝ) : ℝ := (oddFact n*2^(13*n))/2^(2*k*n)*w⁻¹^(2*n+1)
noncomputable def fars (k : ℕ) (w : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => fars k w n + far k n w

theorem term_far (k n : ℕ) {w : ℝ} (hw : 0 < w) : 2^k*(oddFact n/2^(n+1)/(w*2^k/128)^(2*n+1)) = 64*far k n w := by
  unfold far
  have e : (w*2^k/128)^(2*n+1) = w^(2*n+1)*(2^(2*k*n)*2^k)/2^(14*n+7) := by
    rw [show (128:ℝ) = 2^7 by norm_num, div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_add]
    rw [show 7*(2*n+1) = 14*n+7 by ring, show k*(2*n+1) = 2*k*n+k by ring]
  rw [e, inv_pow, show 14*n+7 = (13*n+6)+(n+1) by ring, pow_add 2 (13*n+6), pow_add 2 (13*n)]
  have a : w^(2*n+1) ≠ 0 := by positivity
  generalize w^(2*n+1) = y at *
  field_simp
  norm_num

theorem series_far (k N : ℕ) {w : ℝ} (hw : 0 < w) : 2^k*series N (w*2^k/128) = 64*fars k w N := by
  induction N with
  | zero => simp [series, fars]
  | succ n ih => rw [series, fars, mul_add, mul_add, ih, term_far k n hw]

theorem ev_farSeries (k v n : ℕ) {t : ℝ} (hw : (v:ℝ)+t ≠ 0) :
    ev (farSeries k v n) t = 2^(2*k*n)*(v+t)^(2*n+1)*fars k (v+t) (n+1) := by
  induction n with
  | zero =>
    simp [farSeries, ev, fars, far, oddFact]
    field_simp
  | succ n ih =>
    rw [farSeries, ev_plus, ev_scaled, ev_times, ih,
      show fars k ((v:ℝ)+t) (n+1+1) = fars k ((v:ℝ)+t) (n+1) + far k (n+1) ((v:ℝ)+t) from rfl]
    have q : ev [((v*v : ℕ) : ℤ), ((2*v : ℕ) : ℤ), 1] t = (v+t)^2 := by simp [ev]; ring
    have c : ev [((oddFact (n+1)*2^(13*(n+1)) : ℕ) : ℤ)] t = oddFact (n+1)*2^(13*(n+1)) := by
      simp only [ev]; push_cast; ring
    rw [q, c, far]
    generalize (v:ℝ)+t = w at *
    have one : w^(2*(n+1)+1)*w⁻¹^(2*(n+1)+1) = 1 := by rw [← mul_pow, mul_inv_cancel₀ hw, one_pow]
    have P : (2:ℝ)^(2*k*(n+1)) ≠ 0 := by positivity
    rw [mul_add (2^(2*k*(n+1))*w^(2*(n+1)+1)), show 2^(2*k*(n+1))*w^(2*(n+1)+1)*((oddFact (n+1)*2^(13*(n+1)))/2^(2*k*(n+1))*w⁻¹^(2*(n+1)+1)) =
      (w^(2*(n+1)+1)*w⁻¹^(2*(n+1)+1))*(oddFact (n+1)*2^(13*(n+1)))*(2^(2*k*(n+1))/2^(2*k*(n+1))) by ring,
      one, div_self P]
    push_cast
    rw [show 2*k*(n+1) = 2*k+2*k*n by ring, pow_add]
    ring

/-- The polynomial of a cell is near the partial sum of the series. -/
theorem far_cell {k v : ℕ} (k3 : 3 ≤ k) (ok : farOk k v = true) {t : ℝ} (ht : |t| ≤ 1) :
    1 ≤ (v:ℝ)+t ∧ |ev (farCell k v) t/2^90 - fars k (v+t) (termsOf k)| ≤ 1/2^76 := by
  obtain ⟨b, v2⟩ := farOk_spec ok
  obtain ⟨n, hn⟩ := Erfcx.terms_pos k3
  have bt := ev_total (farDiff k v) ht
  generalize total (farDiff k v) = T at b bt
  have w1 : ((v-1 : ℕ) : ℝ) ≤ v+t := by
    rw [Nat.cast_sub (by omega)]; have := (abs_le.mp ht).1; push_cast; linarith
  have w0 : 1 ≤ (v:ℝ)+t := by
    refine le_trans ?_ w1
    exact_mod_cast (by omega : 1 ≤ v-1)
  refine ⟨w0, ?_⟩
  rw [farDiff, hn, ev_plus, ev_scaled, ev_scaled, ev_times, Erfcx.ev_powers, Nat.add_sub_cancel,
    ev_farSeries k v n (by linarith), show 2*(n+1)-1 = 2*n+1 by omega] at bt
  rw [hn, Nat.add_sub_cancel, show 2*(n+1)-1 = 2*n+1 by omega] at b
  rw [hn]
  have b : (T:ℝ)*2^76 ≤ 2^(2*k*n+90)*((v-1 : ℕ) : ℝ)^(2*n+1) := by exact_mod_cast b
  have W : ((v-1 : ℕ) : ℝ)^(2*n+1) ≤ (v+t)^(2*n+1) := pow_le_pow_left₀ (Nat.cast_nonneg _) w1 _
  have W0 : 0 < ((v:ℝ)+t)^(2*n+1) := by positivity
  generalize ((v-1 : ℕ) : ℝ)^(2*n+1) = W' at *
  generalize fars k (v+t) (n+1) = H at *
  generalize ((v:ℝ)+t)^(2*n+1) = Y at *
  generalize ev (farCell k v) t = C at *
  have P0 : (0:ℝ) < 2^(2*k*n) := by positivity
  rw [pow_add] at b
  push_cast at bt
  generalize (2:ℝ)^(2*k*n) = P at *
  have e : P*(C*Y) + -1237940039285380274899124224*(P*Y*H) = P*Y*(C - 2^90*H) := by ring
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < P*Y)] at bt
  have k1 : P*Y*(|C - 2^90*H| * 2^76) ≤ P*Y*2^90 := by
    calc P*Y*(|C - 2^90*H| * 2^76) = P*Y * |C - 2^90*H| * 2^76 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right bt (by positivity)).trans b
      _ ≤ P*2^90*Y := by gcongr
      _ = _ := by ring
  have k1 := le_of_mul_le_mul_left k1 (by positivity)
  rw [show C/2^90 - H = (C - 2^90*H)/2^90 by field_simp, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^90),
    div_le_div_iff₀ (by positivity) (by positivity)]
  rw [one_mul]; exact k1

/-- `2^k*D` at the word `m*2^(k-23)`, as a function of `m`. -/
noncomputable def farValue (k : ℕ) (m : ℝ) : ℝ := 2^k*dawson (m*2^k/2^23)

/-- Twice the first omitted term. -/
theorem far_omitted {k : ℕ} (k3 : 3 ≤ k) {w : ℝ} (w0 : 128 ≤ w) (w3 : k = 3 → 160 ≤ w) :
    2*(64*far k (termsOf k) w) + 1/2^70 ≤ ((farErr k : ℕ) : ℝ)/2^228 := by
  have wp : 0 < w := by linarith
  unfold far
  rw [pow_succ]
  have i1 : w⁻¹ ≤ 1/128 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) w0
  have i0 : 0 < w⁻¹ := by positivity
  rcases Nat.lt_or_ge k 25 with c | c
  · have T := far_terms k c k3
    rw [AsIf.Erfcx.farTerm, Nat.ble_eq] at T
    have T : (oddFact (termsOf k):ℝ)*2^(13*termsOf k+64) ≤ 2^(2*k*termsOf k)*((cond (Nat.beq k 3) 160 128 : ℕ) : ℝ)^(2*termsOf k) := by exact_mod_cast T
    have cw : ((cond (Nat.beq k 3) 160 128 : ℕ) : ℝ) ≤ w := by
      by_cases h : k = 3
      · subst h; exact w3 rfl
      · rw [show Nat.beq k 3 = false by rw [Bool.eq_false_iff]; intro c; exact h (Nat.beq_eq.mp c)]; exact w0
    have e : farErr k = 2^166 := by unfold farErr; rw [Nat.blt_eq.mpr c]; rfl
    rw [e]
    have T := T.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) cw (2*termsOf k)) (by positivity))
    generalize termsOf k = n at *
    rw [pow_add] at T
    have Y : 0 < w^(2*n) := by positivity
    have P : (0:ℝ) < 2^(2*k*n) := by positivity
    rw [inv_pow]
    have k1 : (oddFact n:ℝ)*2^(13*n)/2^(2*k*n)*(w^(2*n))⁻¹ ≤ 1/2^64 := by
      rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    refine (add_le_add (b := 2*(64*(1/2^64*(1/128)))) ?_ le_rfl).trans (by push_cast; norm_num)
    calc 2*(64*(oddFact n*2^(13*n)/2^(2*k*n)*((w^(2*n))⁻¹*w⁻¹))) = 2*(64*(oddFact n*2^(13*n)/2^(2*k*n)*(w^(2*n))⁻¹*w⁻¹)) := by ring
      _ ≤ 2*(64*(1/2^64*(1/128))) := by gcongr
  · rw [Erfcx.terms_far c]
    have e : farErr k = 2^177+2^160 := by
      unfold farErr; rw [show Nat.blt k 25 = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega]; rfl
    have P : (2:ℝ)^50 ≤ 2^(2*k*1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [e]
    have i : (2^(2*k*1):ℝ)⁻¹ ≤ (2^50)⁻¹ := inv_anti₀ (by positivity) P
    refine (add_le_add (b := 2*(64*(2^13*(2^50)⁻¹*((1/128)^2*(1/128))))) ?_ le_rfl).trans (by push_cast; norm_num)
    calc 2*(64*((oddFact 1:ℝ)*2^(13*1)/2^(2*k*1)*(w⁻¹^(2*1)*w⁻¹))) = 2*(64*(2^13*(2^(2*k*1))⁻¹*(w⁻¹^2*w⁻¹))) := by
          rw [show (oddFact 1:ℝ) = 1 by norm_num [oddFact]]; ring
      _ ≤ 2*(64*(2^13*(2^50)⁻¹*((1/128)^2*(1/128)))) := by gcongr

theorem seriesSum_length (k v n : ℕ) : (seriesSum k v n).length ≤ 10 := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => rw [seriesSum, Erfcx.plus_length, Erfcx.recip_length]; omega

/-- From `2^25` on the polynomials are the same for all exponents. -/
theorem far_same {k K : ℕ} (k3 : 3 ≤ k) (hK : K = k ∨ (25 ≤ k ∧ 25 ≤ K)) :
    3 ≤ K ∧ farErr K = farErr k ∧ ∀ w, fars K w (termsOf K) = fars k w (termsOf k) := by
  rcases hK with rfl | ⟨a, b⟩
  · exact ⟨k3, rfl, fun _ => rfl⟩
  · have e {k : ℕ} (a : 25 ≤ k) : Nat.blt k 25 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; omega
    refine ⟨by omega, by unfold farErr; rw [e a, e b], fun w => ?_⟩
    rw [Erfcx.terms_far a, Erfcx.terms_far b]
    simp [fars, far]

theorem start_terms {k : ℕ} (k3 : 3 ≤ k) : startOk (termsOf k) 320 = true := by
  rcases Nat.lt_or_ge k 26 with c | c
  · exact starts_ok.2 k c k3
  · have h := starts_ok.2 25 (by decide) (by decide)
    rw [Erfcx.terms_far (le_refl 25)] at h
    rw [Erfcx.terms_far (k := k) (by omega)]; exact h

/-- **The polynomial of a cell against the function.** -/
theorem far_line {k K v m : ℕ} (k3 : 3 ≤ k) (hK : K = k ∨ (25 ≤ k ∧ 25 ≤ K)) (ok : farOk k v = true) (m1 : v*2^16 ≤ m+2^16) (m2 : m ≤ (v+1)*2^16)
    (m0 : 2^23 ≤ m) (m3 : k = 3 → 0xa00000 ≤ m) :
    |ev (farLine k v) (((m:ℤ)-((v*2^16 : ℕ) : ℤ) : ℤ) : ℝ)/2^228 - farValue K m| ≤ ((farErr k : ℕ) : ℝ)/2^228 := by
  obtain ⟨K3, eK, fK⟩ := far_same k3 hK
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (((m:ℤ)-((v*2^16 : ℕ) : ℤ) : ℤ) : ℝ)/2^16 := ⟨_, rfl⟩
  have t1 : |t| ≤ 1 := by
    have m1 : (v:ℝ)*2^16 ≤ m+2^16 := by exact_mod_cast m1
    have m2 : (m:ℝ) ≤ (v+1)*2^16 := by exact_mod_cast m2
    rw [ht, abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]; push_cast
    constructor <;> linarith
  have x : (v:ℝ)+t = m/2^16 := by rw [ht]; push_cast; field_simp; ring
  obtain ⟨-, C⟩ := far_cell k3 ok t1
  rw [x] at C
  have m0' : (2:ℝ)^23 ≤ m := by exact_mod_cast m0
  have w0 : 128 ≤ (m:ℝ)/2^16 := by rw [le_div_iff₀ (by positivity)]; norm_num at *; linarith
  have w3 : K = 3 → 160 ≤ (m:ℝ)/2^16 := fun h => by
    have : ((0xa00000:ℕ):ℝ) ≤ m := by exact_mod_cast m3 (by omega)
    rw [le_div_iff₀ (by positivity)]; norm_num at *; linarith
  have O := far_omitted K3 w0 w3
  rw [eK] at O
  have ex : (m:ℝ)*2^K/2^23 = m/2^16*2^K/128 := by norm_num; ring
  have P : (0:ℝ) < 2^K := by positivity
  have x10 : (((320:ℕ):ℝ))/32 ≤ (m:ℝ)/2^16*2^K/128 := by
    rcases Nat.lt_or_ge 3 K with c | c
    · have : (2:ℝ)^4 ≤ 2^K := pow_le_pow_right₀ (by norm_num) c
      calc (((320:ℕ):ℝ))/32 ≤ 128*2^4/128 := by norm_num
        _ ≤ _ := by gcongr
    · obtain rfl : K = 3 := by omega
      have := w3 rfl
      rw [le_div_iff₀ (by norm_num)]; norm_num at *; linarith
  unfold farValue
  rw [ex]
  generalize (m:ℝ)/2^16 = w at *
  have wp : 0 < w := by linarith
  have len : (farCell k v).length ≤ 9+1 := by
    rw [farCell, Erfcx.floorAll_length]
    exact seriesSum_length k v _
  have e : ev (farLine k v) (((m:ℤ)-((v*2^16 : ℕ) : ℤ) : ℤ) : ℝ)/2^228 = 64*(ev (farCell k v) t/2^90) := by
    rw [farLine, ev_line _ _ _ _ len, ← ht]
    norm_num; ring
  have S := series_from (start_terms K3) (by decide) (by decide) x10
  have S := mul_le_mul_of_nonneg_left S P.le
  rw [← abs_of_pos P, ← abs_mul, abs_of_pos P, mul_sub, series_far K _ wp, fK] at S
  have two : 2^K*((oddFact (termsOf K):ℝ)/2^(termsOf K)/(w*2^K/128)^(2*termsOf K+1)) = 2*(64*far K (termsOf K) w) := by
    rw [← term_far K _ wp, pow_succ (2:ℝ) (termsOf K)]; field_simp
  rw [two] at S
  have S := S.trans (le_sub_iff_add_le.mpr O)
  rw [e]
  generalize ev (farCell k v) t/2^90 = c at *
  generalize 2^K*dawson (w*2^K/128) = M at *
  generalize fars k w (termsOf k) = H at *
  generalize ((farErr k : ℕ) : ℝ)/2^228 = E at *
  have a := abs_le.mp C
  have b := abs_le.mp S
  rw [abs_le]; constructor <;> norm_num at * <;> linarith


theorem farValue_pos (k : ℕ) {i : ℕ} (hi : 0 < i) : 0 < farValue k i := by
  have : (0:ℝ) < i := by exact_mod_cast hi
  exact mul_pos (by positivity) (dawson_pos (by positivity))
theorem farValue_anti (k : ℕ) {i j : ℕ} (hi : 2^23 ≤ i) (h : i ≤ j) : farValue k j ≤ farValue k i := by
  have h : (i:ℝ) ≤ j := by exact_mod_cast h
  have hi : (2:ℝ)^23 ≤ i := by exact_mod_cast hi
  have k1 : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have one : 1 ≤ (i:ℝ)*2^k/2^23 := by
    rw [le_div_iff₀ (by positivity)]
    calc 1*(2:ℝ)^23 = 2^23*1 := by ring
      _ ≤ _ := by gcongr
  have le : (i:ℝ)*2^k/2^23 ≤ j*2^k/2^23 := by gcongr
  exact mul_le_mul_of_nonneg_left (falling one_pos peak.2 one (one.trans le) le) (by positivity)

theorem slack_room (k : ℕ) {e : ℝ} (he : e ≤ 60) (v : ℝ) :
    ((farErr k : ℕ) : ℝ)/2^228 + e/2^48*(((farErr k : ℕ) : ℝ)/2^228) ≤ 0/2^48*v + ((farSlack k : ℕ) : ℝ)/2^(60+20) := by
  rw [zero_div, zero_mul, zero_add]
  have a : e/2^48*(((farErr k : ℕ) : ℝ)/2^228) ≤ 60/2^48*(((farErr k : ℕ) : ℝ)/2^228) := by gcongr
  refine (add_le_add le_rfl a).trans ?_
  unfold farErr farSlack
  cases Nat.blt k 25 <;> simp only [Bool.cond_true, Bool.cond_false] <;> push_cast <;> norm_num

/-- **The inputs of a patch.** `k` is the exponent of the patch and `K` that of the input. -/
theorem far_patch {k K eps m : ℕ} {p : Patch} (k3 : 3 ≤ k) (hK : K = k ∨ (k = 25 ∧ 25 ≤ K ∧ K ≤ 124)) (e11 : eps ≤ 60)
    {tk : Many} (ts : tk.Sound) (C : farClear tk k eps (-(k:ℤ)) p = true) {ks : List ℕ} {hard : List W} {code : ℕ → W → (W → Bool) → Bool}
    (R : farRuns k ks hard code p = true) (mem : K ∈ ks) (m0 : 2^23 ≤ m) (first : 2^23 ≤ p.first) (m3 : k = 3 → 0xa00000 ≤ p.first)
    (m1 : p.first ≤ m) (m2 : m < p.last) (soft : bigWord K m ∉ hard) {y : W}
    (sound : ∀ f : W → Bool, code K (bigWord K m) f = true → f y = true) {V : ℝ} (N : Nearest V y)
    (hV : |V - dawson (m*2^K/2^23)| ≤ eps/2^48*dawson (m*2^K/2^23)) : Nearest (dawson (m*2^K/2^23)) y := by
  obtain ⟨i1, i2, cover, okc, ok⟩ := farClear_spec ts C
  have hK' : K = k ∨ (25 ≤ k ∧ 25 ≤ K) := by omega
  obtain ⟨u, hu, ul, uh⟩ := chain_spec cover m1 m2
  obtain ⟨ug, uj, ok⟩ := ok u hu
  obtain ⟨u1, u2⟩ := (chain_inner cover).2 u hu
  have P : (0:ℝ) < 2^K := by positivity
  have back : dawson (m*2^K/2^23) = farValue K m/2^K := by unfold farValue; field_simp
  by_cases skip : m ∈ u.band.skip
  · refine inside_nearest (sound _ (farRuns_spec R hu skip uh mem soft)) ?_
    have h := far_line k3 hK' okc (by omega : p.i*2^16 ≤ m+2^16) (by omega) m0 (fun h => (m3 h).trans m1)
    rw [ev_int] at h
    have s (x : ℝ) : x/2^(228+K) = x/2^228/2^K := by rw [pow_add, div_div]
    rw [back, s, s, ← sub_div, abs_div, abs_of_pos P, div_le_div_iff_of_pos_right P, abs_sub_comm, Int.cast_natCast]
    exact h
  have back2 (v : ℝ) : (2:ℝ)^(-(K:ℤ))*(v*2^K) = v := by
    rw [zpow_neg, zpow_natCast]; field_simp
  have ok : u.Fine (farLine k p.i) 228 ((p.i*2^16 : ℕ) : ℤ) (-(K:ℤ))
      (needOf eps 228 20 (eval (farLine k p.i) ((u.band.lo:ℤ)-((p.i*2^16 : ℕ) : ℤ))) + farSlack k) := by
    rcases hK with rfl | ⟨a, b, c⟩
    · exact ok
    · exact AsIf.Erfcx.ok_shift uj (by omega) c ok
  have near (j : ℕ) (j1 : u.band.lo ≤ j) (j2 : j < u.band.lo+u.band.n) :=
    far_line (m := j) k3 hK' okc (by omega) (by omega) (by omega) (fun h => (m3 h).trans (by omega))
  rw [← back2 V] at N
  rw [← back2 (dawson _), back, div_mul_cancel₀ _ P.ne']
  have le_last : m ≤ u.band.last := by unfold Band.last; omega
  have lo0 : 2^23 ≤ u.band.lo := by omega
  refine fine_nearest ok (f := fun j => farValue K j) (e1 := ((farErr k : ℕ) : ℝ)/2^228) (e2 := (eps-0)/2^48*farValue K u.band.lo)
    near ?_ ul uh skip (.inr ⟨farValue_anti K m0 le_last, farValue_anti K lo0 ul⟩) ?_ N
  · rw [ug]
    have n0 := near u.band.lo le_rfl (by omega)
    rw [ev_int] at n0
    exact Erfcx.need_room (by norm_num) (by linarith [(abs_le.mp n0).1]) (slack_room k (by exact_mod_cast e11) _)
  · have e : V*2^K - farValue K m = (V - dawson (m*2^K/2^23))*2^K := by rw [back]; field_simp
    rw [e, abs_mul, abs_of_pos P, _root_.sub_zero]
    refine (mul_le_mul_of_nonneg_right hV P.le).trans ?_
    rw [back, mul_assoc, div_mul_cancel₀ _ P.ne']
    exact mul_le_mul_of_nonneg_left (farValue_anti K lo0 ul) (by positivity)

/-! ### From `2^125` on -/

theorem down_word {a : W} {k m : ℕ} (k1 : k < 128) (m1 : 2^23 ≤ m) (m2 : m < 2^24) (ea : a.toNat = (k+126)*2^23 + m) :
    ((-((a >>> 23) - 127#32)) - 1#32).toInt = -((k+1 : ℕ) : ℤ) := by
  have e : a >>> 23 = BitVec.ofNat 32 (k+127) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, ea]; omega
  have all : ∀ k < 128, ((-((BitVec.ofNat 32 (k+127)) - 127#32)) - 1#32).toInt = -((k+1 : ℕ) : ℤ) := by decide +kernel
  rw [e]; exact all k k1
theorem mantissa_word {a : W} {k m : ℕ} (m1 : 2^23 ≤ m) (m2 : m < 2^24) (ea : a.toNat = (k+126)*2^23 + m) :
    ((127#32 <<< 23) ||| (a &&& 0x7fffff#32)).toNat = (149-23)*2^23 + m := by
  rw [BitVec.toNat_or, BitVec.toNat_and, show (0x7fffff#32).toNat = 2^23-1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (127#32 <<< 23 : W).toNat = 2^23*127 by decide, ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide))]
  omega

theorem last_near {a : W} {k m : ℕ} (k0 : 25 ≤ k) (k1 : k < 128) (m1 : 2^23 ≤ m) (m2 : m < 2^24) (ea : a.toNat = (k+126)*2^23 + m) :
    ∃ V, Nearest V (lastOut a) ∧ |V - dawson (m*2^k/2^23)| ≤ ((8:ℕ):ℝ)/2^48*dawson (m*2^k/2^23) := by
  obtain ⟨r, fm⟩ := code_real (a := (127#32 <<< 23) ||| (a &&& 0x7fffff#32)) (g := 23) (by omega) (by omega) m1 m2 (mantissa_word m1 m2 ea)
  have m1' : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
  have m2' : (m:ℝ) < 2^24 := by exact_mod_cast m2
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = m/2^23 := ⟨_, rfl⟩
  have M1 : 1 ≤ M := by rw [hM, le_div_iff₀ (by positivity)]; linarith
  have M2 : M < 2 := by rw [hM, div_lt_iff₀ (by positivity)]; norm_num at *; linarith
  have K : (2:ℝ)^25 ≤ 2^k := pow_le_pow_right₀ (by norm_num) k0
  have X : (m:ℝ)*2^k/2^23 = M*2^k := by rw [hM]; ring
  have x0 : (2:ℝ)^25 ≤ M*2^k := by calc (2:ℝ)^25 = 1*2^25 := (one_mul _).symm
    _ ≤ _ := by gcongr
  rw [X]
  obtain ⟨low, near⟩ := dawson_large (t := M*2^k) (le_trans (by norm_num) x0)
  have P : (0:ℝ) < 2^k := by positivity
  have xp : 0 < M*2^k := by positivity
  -- The quotient.
  have oo : Ok AsIf.Dawsn.one := ⟨one_word, zero_word.1, by change |real 0x00000000#32| ≤ _; rw [zero_word.2, abs_zero]; positivity⟩
  have od : Ok (DF.mk ((127#32 <<< 23) ||| (a &&& 0x7fffff#32)) 0x00000000#32) := ⟨fm, zero_word.1, by
    change |real 0x00000000#32| ≤ _; rw [zero_word.2, abs_zero]; positivity⟩
  have h1 : |real AsIf.Dawsn.one.hi| = 1 := by change |real 0x3f800000#32| = 1; rw [real_one, abs_one]
  obtain ⟨-, ⟨z, pz⟩, eq⟩ := df_div_pair oo od (by rw [r, ← hM]; linarith)
    (by rw [r, ← hM]; norm_num at *; linarith) (by rw [h1]; norm_num) (by rw [h1]; norm_num)
  rw [dv_word, r, ← hM, one_fit.2, h1] at eq
  change |M*dv (asif_df_div AsIf.Dawsn.one _) - _| ≤ _ at eq
  unfold lastOut
  generalize asif_df_div AsIf.Dawsn.one _ = q at *
  have eq := abs_le.mp eq
  have q0 : 1/4 ≤ dv q := by
    by_contra h
    have h := not_le.mp h
    have : M*dv q ≤ M*(1/4) := mul_le_mul_of_nonneg_left h.le (by linarith)
    norm_num at *; linarith
  have q3 : dv q ≤ 2 := by
    by_contra h
    have h := not_le.mp h
    have : 1*2 ≤ M*dv q := mul_le_mul M1 h.le (by norm_num) (by linarith)
    norm_num at *; linarith
  have n := scaled_nearest (k := (-((a >>> 23) - 127#32)) - 1#32) (pair_word pz (by linarith)) (le_trans (by norm_num) q0) (by linarith)
    (by rw [down_word k1 m1 m2 ea]; omega) (by rw [down_word k1 m1 m2 ea]; omega)
  refine ⟨_, n, ?_⟩
  rw [down_word k1 m1 m2 ea, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
  have M0 : 0 < M := by linarith
  have u0 : 0 < 1/(2*(M*2^k)) := by positivity
  have v : dv q/2^(k+1) = M*dv q*(1/(2*(M*2^k))) := by rw [pow_succ]; field_simp
  have c : 1/(4*(M*2^k)^3) ≤ 1/2^49*(1/(2*(M*2^k))) := by
    rw [show 1/(4*(M*2^k)^3) = 1/(2*(M*2^k)^2)*(1/(2*(M*2^k))) by field_simp; norm_num]
    refine mul_le_mul_of_nonneg_right ?_ u0.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (1:ℝ)*2^49 ≤ 1*(2*(2^25)^2) := by norm_num
      _ ≤ _ := by gcongr
  have c0 : 0 < 1/(4*(M*2^k)^3) := by positivity
  have near := abs_le.mp near
  rw [v]
  have a1 : (1 - 7.2/2^48)*(1/(2*(M*2^k))) ≤ M*dv q*(1/(2*(M*2^k))) := mul_le_mul_of_nonneg_right (by norm_num at *; linarith) u0.le
  have a2 : M*dv q*(1/(2*(M*2^k))) ≤ (1 + 7.2/2^48)*(1/(2*(M*2^k))) := mul_le_mul_of_nonneg_right (by norm_num at *; linarith) u0.le
  generalize M*dv q*(1/(2*(M*2^k))) = Y at *
  generalize dawson (M*2^k) = D at *
  generalize 1/(4*(M*2^k)^3) = Z at *
  generalize 1/(2*(M*2^k)) = u at *
  push_cast
  rw [abs_le]
  constructor <;> norm_num at * <;> linarith

theorem far_scale (K : ℕ) : (3 ≤ K ∧ K ≤ 127) → ∃ k ∈ farList, (K = k ∨ (k = 25 ∧ 25 ≤ K ∧ K ≤ 124)) ∧ K ∈ farExps k ∧
    3 ≤ k ∧ farEps k = farEps K := by
  intro ⟨a, b⟩
  have all : ∀ K < 128, 3 ≤ K → (Nat.ble K 124 && Nat.ble 25 K && (farExps 25).contains K && Nat.beq (farEps 25) (farEps K) ||
      farList.contains K && (farExps K).contains K) = true := by decide +kernel
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, List.contains_iff_mem, and_assoc] at all
  rcases all K (by omega) a with ⟨c, d, e, f⟩ | ⟨c, d⟩
  · exact ⟨25, by decide, .inr ⟨rfl, d, c⟩, e, by decide, f⟩
  · exact ⟨K, c, .inl rfl, d, a, rfl⟩

theorem far_starts : ∀ k ∈ farList, ∀ j ∈ farGroups k, ((farPatches j).all fun p => Nat.ble (farFirst k) p.first) = true := by
  decide +kernel

/-- The exponent and the significand of a word from 8 on. -/
theorem big_word {x : W} (lo : 0x41000000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) {K m : ℕ} (hK : K = x.toNat/2^23 - 127)
    (hm : m = 2^23 + x.toNat%2^23) : 2^23 ≤ m ∧ m < 2^24 ∧ x.toNat = (K+126)*2^23 + m ∧ 3 ≤ K ∧ K ≤ 127 ∧ finite x ∧
      real x = m*2^K/2^23 ∧ bigWord K m = x := by
  have ea : x.toNat = (K+126)*2^23 + m := by omega
  refine ⟨by omega, by omega, ea, by omega, by omega, by unfold finite; rw [F_sign, F_inf]; omega, ?_, ?_⟩
  · rw [(Atan.real_code (a := x) (b := K+127) (m := m) (by omega) (by omega) (by omega) (by omega)).2, pow_add,
      show (2:ℝ)^150 = 2^127*2^23 by norm_num]
    field_simp
  · apply BitVec.eq_of_toNat_eq
    unfold bigWord
    rw [BitVec.toNat_ofNat, ← ea, Nat.mod_eq_of_lt x.isLt]

/-- **Inputs from 10 on.** -/
theorem far_nearest {x : W} (lo : 0x41200000 ≤ x.toNat) (hi : x.toNat < 0x7f800000) (tab : x ∉ hardAbs) :
    Nearest (dawson (real x)) (main x) := by
  obtain ⟨K, hK⟩ : ∃ K, K = x.toNat/2^23 - 127 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = 2^23 + x.toNat%2^23 := ⟨_, rfl⟩
  obtain ⟨m1, m2, ea, K3, K127, fx, r, w⟩ := big_word (by omega) hi hK hm
  obtain ⟨k, mem, rel, exps, k3, eps⟩ := far_scale K ⟨K3, K127⟩
  obtain ⟨cover, groups⟩ := far_cover k mem
  have start : farFirst k ≤ m := by
    unfold farFirst
    by_cases c : k = 3
    · subst c; change 0xa00000 ≤ m; omega
    · rw [show Nat.beq k 3 = false by rw [Bool.eq_false_iff]; intro h; exact c (Nat.beq_eq.mp h)]; exact m1
  obtain ⟨p, hp, p1, p2⟩ := covers_spec cover start m2
  obtain ⟨j, hj, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨sk, jn⟩ := groups j hj
  obtain ⟨tk, ts, C⟩ := AsIf.Dawsn.farClears_spec (far_clears j jn) hp
  have R := List.all_eq_true.mp (far_runs j jn) p hp
  have F := Nat.ble_eq.mp (List.all_eq_true.mp (far_starts k mem j hj) p hp)
  rw [sk] at C R
  rw [Bool.and_eq_true] at C
  have first : 2^23 ≤ p.first := le_trans (by unfold farFirst; cases Nat.beq k 3 <;> decide) F
  have m3 : k = 3 → 0xa00000 ≤ p.first := fun h => by subst h; exact F
  have e11 : farEps k ≤ 60 := by unfold farEps; cases Nat.blt k 14 <;> cases Nat.blt k 125 <;> decide
  -- The code.
  have code : (∃ V, Nearest V (main x) ∧ |V - dawson (real x)| ≤ ((farEps k : ℕ) : ℝ)/2^48*dawson (real x)) ∧
      ∀ f : W → Bool, farF K x f = true → f (main x) = true := by
    have pos : 0 < dawson (real x) := by
      apply dawson_pos; rw [r]
      have : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      positivity
    rw [eps]
    unfold farEps farF
    by_cases c : K < 14
    · rw [Nat.blt_eq.mpr c, Bool.cond_true, AsIf.Dawsn.main_far (by omega) (by omega)]
      refine ⟨?_, fun f h => by rwa [Bool.cond_true, seriesF_eq] at h⟩
      have x0 : 8 ≤ real x := by
        rw [r, le_div_iff₀ (by positivity)]
        have : (2:ℝ)^23 ≤ m := by exact_mod_cast m1
        calc (8:ℝ)*2^23 = 2^23*2^3 := by norm_num
          _ ≤ _ := by gcongr; norm_num
      have x1 : real x ≤ 2^20 := by
        rw [r, div_le_iff₀ (by positivity)]
        have : (m:ℝ) ≤ 2^24 := by exact_mod_cast m2.le
        calc (m:ℝ)*2^K ≤ 2^24*2^14 := by gcongr; norm_num
          _ ≤ _ := by norm_num
      obtain ⟨V, N, h, -⟩ := far_series fx x0 x1
      exact ⟨V, N, h.trans (mul_le_mul_of_nonneg_right (by norm_num) pos.le)⟩
    · rw [show Nat.blt K 14 = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; exact c, Bool.cond_false]
      by_cases d : K < 125
      · rw [Nat.blt_eq.mpr d, Bool.cond_true, main_tail (by omega) (by omega)]
        refine ⟨?_, fun f h => by rwa [Bool.cond_false, Bool.cond_true, tailF_eq] at h⟩
        obtain ⟨V, N, h⟩ := tail_near (x := x) (by omega) (by omega)
        exact ⟨V, N, by rw [Nat.cast_one]; exact h⟩
      · rw [show Nat.blt K 125 = false by rw [Bool.eq_false_iff, ne_eq, Nat.blt_eq]; exact d, Bool.cond_false, main_last (by omega)]
        refine ⟨?_, fun f h => lastF_sound (by rwa [Bool.cond_false, Bool.cond_false] at h)⟩
        rw [r]; exact last_near (by omega) (by omega) m1 m2 ea
  obtain ⟨⟨V, N, hV⟩, sound⟩ := code
  rw [r] at hV ⊢
  exact far_patch k3 rel e11 ts C.2 R exps m1 first m3 p1 p2 (by rw [w]; exact tab) (fun f h => by rw [w] at h; exact sound f h) N hV


/-! ### The inputs from `2^-13` to 10 -/

theorem scales_spec : ∀ t ∈ nearScales, 20 ≤ t.1.2 ∧ t.1.2 ≤ 36 ∧ 2^23 ≤ t.2.1 ∧ t.2.2 ≤ 2^24 ∧ t.1.1 < 8 ∧
    (149-t.1.2)*2^23 + t.2.2 ≤ 0x41200000 ∧ 0x39000000 ≤ (149-t.1.2)*2^23 + t.2.1 := by decide +kernel
/-- The first three branches. -/
theorem scales_small : ∀ t ∈ nearScales, t.1.1 < 3 → (149-t.1.2)*2^23 + t.2.2 ≤ 0x3fa00001 ∧
    2*(t.2.2-1) ≤ ([1, 2, 0].getD t.1.1 0)*2^t.1.2 + cond (Nat.beq t.1.1 2) (5*2^(t.1.2-1)) 0 ∧
    (t.1.1 ≠ 0 → 2^t.1.2 ≤ 2*t.2.1) ∧ (t.1.1 = 2 → 2^t.1.2 ≤ t.2.1) := by decide +kernel
/-- The segments. -/
theorem scales_seg : ∀ t ∈ nearScales, 3 ≤ t.1.1 → t.1.1 < 7 → segLo (t.1.1-3) ≤ (149-t.1.2)*2^23 + t.2.1 ∧
    (149-t.1.2)*2^23 + t.2.2 ≤ segHi (t.1.1-3) ∧ 2^t.1.2 ≤ t.2.1 ∧
    (codeMid t.1.1 - [16, 20, 28, 44].getD (t.1.1-3) 0)*2^(t.1.2-5) ≤ t.2.1 ∧
    (t.2.2 : ℤ) - 1 ≤ (codeMid t.1.1 + [16, 20, 28, 44].getD (t.1.1-3) 0)*2^(t.1.2-5) ∧
    [16, 20, 28, 44].getD (t.1.1-3) 0*2^(t.1.2-5) ≤ (2^24 : ℤ) := by decide +kernel
theorem scales_last : ∀ t ∈ nearScales, t.1.1 = 7 → t.1.2 = 20 := by decide +kernel

/-- **The code on the inputs of a patch.** -/
theorem near_code {b g lo hi m i : ℕ} {a : W} (t : ((b, g), (lo, hi)) ∈ nearScales) (m1 : lo ≤ m) (m2 : m < hi)
    (ea : a.toNat = (149-g)*2^23 + m) (hi : i ≤ 320) (fit : b = 7 ∨ AsIf.Dawsn.fitOk b i = true) (i1 : i*2^(g-4) ≤ 2*m+2^(g-5)) (i2 : m ≤ (i+1)*2^(g-5)) :
    Admits b ((m:ℝ)/2^g) (main a) ∧ ∀ k : W → Bool, nearF b a k = true → k (main a) = true := by
  obtain ⟨g1, g2, l1, l2, b8, top, bot⟩ := scales_spec _ t
  dsimp only at g1 g2 l1 l2 b8 top bot
  obtain ⟨r, fa⟩ := code_real (a := a) (g := g) (m := m) (by omega) (by omega) (by omega) (by omega) ea
  have G : (0:ℝ) < 2^g := by positivity
  have m0 : (2:ℝ)^23 ≤ m := by exact_mod_cast (by omega : 2^23 ≤ m)
  have x0 : 1/2^13 ≤ (m:ℝ)/2^g := by
    rw [le_div_iff₀ G]
    calc 1/2^13*(2:ℝ)^g ≤ 1/2^13*2^36 := by gcongr; norm_num
      _ = 2^23 := by norm_num
      _ ≤ _ := m0
  have x1 : (m:ℝ)/2^g ≤ 10 := by
    have h : a.toNat < 0x41200000 := by omega
    have t : real 0x41200000#32 = 10 := by
      unfold real; rw [show val 0x41200000#32 = 10*2^149 by decide +kernel]; push_cast; norm_num
    rw [← r, ← t, Atan.real_of_code (a := 0x41200000#32) (by decide), Atan.real_of_code (a := a) (by omega)]
    have : value F.n a.toNat ≤ value F.n (0x41200000#32 : W).toNat := value_le.mpr h.le
    have : (value F.n a.toNat : ℝ) ≤ value F.n (0x41200000#32 : W).toNat := by exact_mod_cast this
    gcongr
  -- The place in the cell.
  obtain ⟨t', ht⟩ : ∃ t' : ℝ, t' = 32*((m:ℝ)/2^g) - i := ⟨_, rfl⟩
  have g5 : (2:ℝ)^g = 2^(g-5)*32 := by rw [show (32:ℝ) = 2^5 by norm_num, ← pow_add]; congr 1; omega
  have G5 : (0:ℝ) < 2^(g-5) := by positivity
  have place : (i:ℝ)/32 + t'/32 = (m:ℝ)/2^g := by rw [ht]; ring
  have half : (i:ℝ) - 1/2 ≤ i + t' := by
    have e : i*2^(g-4) = 2*i*2^(g-5) := by rw [show g-4 = g-5+1 by omega, pow_succ]; ring
    rw [e] at i1
    have i1 : 2*(i:ℝ)*2^(g-5) ≤ 2*m + 2^(g-5) := by exact_mod_cast i1
    have : 32*((m:ℝ)/2^g) = m/2^(g-5) := by rw [g5]; field_simp
    rw [ht, this]
    have : (i:ℝ) - 1/2 ≤ m/2^(g-5) := by rw [le_div_iff₀ G5]; linarith
    linarith
  have t1 : |t'| ≤ 1 := by
    have i2 : (m:ℝ) ≤ (i+1)*2^(g-5) := by exact_mod_cast i2
    have : 32*((m:ℝ)/2^g) = m/2^(g-5) := by rw [g5]; field_simp
    have : (m:ℝ)/2^(g-5) ≤ i+1 := by rw [div_le_iff₀ G5]; exact i2
    rw [abs_le]; constructor <;> linarith
  rcases Nat.lt_or_ge b 3 with c | c
  · obtain ⟨s1, s2, s3, s4⟩ := scales_small _ t c
    dsimp only at s1 s2 s3 s4
    have k : Nat.ble b 2 = true := Nat.ble_eq.mpr (by omega)
    rw [AsIf.Dawsn.main_small (by omega)]
    refine ⟨small_admits c hi (fit.resolve_left (by omega)) fa r x0 ?_ (fun h => ?_) (fun h => ?_) t1 place half, fun f h => ?_⟩
    · rw [div_le_iff₀ G]
      have mh : 2*m ≤ 2*(_ - 1) := Nat.mul_le_mul_left 2 (Nat.le_sub_one_of_lt m2)
      have s2 := mh.trans s2
      clear t mh
      match b, c with
      | 0, _ =>
        simp only [List.getD_cons_zero, show Nat.beq 0 2 = false from rfl, Bool.cond_false, Nat.add_zero, Nat.one_mul] at s2 ⊢
        have s2 : 2*(m:ℝ) ≤ 2^g := by exact_mod_cast s2
        push_cast; linarith
      | 1, _ =>
        simp only [List.getD_cons_zero, List.getD_cons_succ, show Nat.beq 1 2 = false from rfl, Bool.cond_false, Nat.add_zero] at s2 ⊢
        have s2 : 2*(m:ℝ) ≤ 2*2^g := by exact_mod_cast s2
        push_cast; linarith
      | 2, _ =>
        simp only [List.getD_cons_zero, List.getD_cons_succ, show Nat.beq 2 2 = true from rfl, Bool.cond_true, Nat.zero_mul, Nat.zero_add] at s2 ⊢
        have s2 : 2*(m:ℝ) ≤ 5*2^(g-1) := by exact_mod_cast s2
        have e : (2:ℝ)^g = 2^(g-1)*2 := by rw [← pow_succ]; congr 1; omega
        rw [e]; push_cast; linarith
    · have s3 := (s3 h).trans (Nat.mul_le_mul_left 2 m1)
      have s3 : (2:ℝ)^g ≤ 2*m := by exact_mod_cast s3
      rw [le_div_iff₀ G]; linarith
    · have s4 : (2:ℝ)^g ≤ m := by exact_mod_cast (s4 h).trans m1
      rw [le_div_iff₀ G]; linarith
    · unfold nearF at h
      rwa [k, Bool.cond_true, smallF_eq] at h
  have k : Nat.ble b 2 = false := by rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; omega
  rcases Nat.lt_or_ge b 7 with d | d
  · obtain ⟨s1, s2, s3, s4, s5, s6⟩ := scales_seg _ t c d
    dsimp only at s1 s2 s3 s4 s5 s6
    obtain ⟨s, rfl⟩ : ∃ s, b = s+3 := ⟨b-3, by omega⟩
    rw [Nat.add_sub_cancel] at s1 s2 s4 s5 s6
    have one : 1 ≤ (m:ℝ)/2^g := by
      rw [le_div_iff₀ G, one_mul]; exact_mod_cast s3.trans m1
    rw [main_seg (s := s) (by omega) (by omega) (by omega)]
    have m1' : (codeMid (s+3) - [16, 20, 28, 44].getD s 0)*2^(g-5) ≤ (m:ℤ) := s4.trans (by exact_mod_cast m1)
    have m2' : (m:ℤ) ≤ (codeMid (s+3) + [16, 20, 28, 44].getD s 0)*2^(g-5) := le_trans (by omega) s5
    clear s1 s2 s3 s4 s5
    refine ⟨seg_admits (by omega) hi (fit.resolve_left (by omega)) fa (by omega) (by omega) r ?_ ?_ t1 place one x1, fun f h => ?_⟩
    · rw [sub_mul] at m1'
      rw [add_mul] at m2'
      generalize ([16, 20, 28, 44].getD s 0 : ℤ)*2^(g-5) = A at *
      generalize codeMid (s+3)*2^(g-5) = B at *
      omega
    · have q : ((([16, 20, 28, 44].getD s 0 : ℤ) : ℝ))/32 = (([1/2, 5/8, 7/8, 11/8].getD s 0 : ℚ) : ℝ) := by
        match s, (by omega : s < 4) with
        | 0, _ | 1, _ | 2, _ | 3, _ => simp only [List.getD_cons_zero, List.getD_cons_succ]; norm_num
      rw [← q]
      have m1' : ((codeMid (s+3) : ℝ) - (([16, 20, 28, 44].getD s 0 : ℤ) : ℝ))*2^(g-5) ≤ m := by exact_mod_cast m1'
      have m2' : (m:ℝ) ≤ ((codeMid (s+3) : ℝ) + (([16, 20, 28, 44].getD s 0 : ℤ) : ℝ))*2^(g-5) := by exact_mod_cast m2'
      generalize (([16, 20, 28, 44].getD s 0 : ℤ) : ℝ) = A at *
      generalize (codeMid (s+3) : ℝ) = B at *
      have e : (m:ℝ)/2^g = m/2^(g-5)/32 := by rw [g5]; field_simp
      have a1 : B - A ≤ m/2^(g-5) := by rw [le_div_iff₀ G5]; exact m1'
      have a2 : m/2^(g-5) ≤ B + A := by rw [div_le_iff₀ G5]; exact m2'
      rw [e, abs_le]
      constructor <;> linarith
    · unfold nearF at h
      rw [k, Bool.cond_false, show Nat.beq (s+3) 7 = false by rw [Bool.eq_false_iff]; intro e; have := Nat.beq_eq.mp e; omega,
        Bool.cond_false, Nat.add_sub_cancel, segF_eq (by omega)] at h
      exact h
  · obtain rfl : b = 7 := by omega
    obtain rfl := scales_last _ t rfl
    rw [AsIf.Dawsn.main_far (by omega) (by omega)]
    have x8 : 8 ≤ (m:ℝ)/2^20 := by rw [le_div_iff₀ (by positivity)]; norm_num at *; linarith
    refine ⟨?_, fun f h => ?_⟩
    · obtain ⟨V, N, -, h⟩ := far_series fa (by rw [r]; exact x8) (by rw [r]; exact x1.trans (by norm_num))
      rw [r] at h
      refine ⟨V, N, h.trans ?_⟩
      unfold allow
      rw [k, Bool.cond_false, div_le_div_iff₀ (by positivity) (by positivity)]
      have e : (epsOf 7:ℝ) = 4 := by norm_num [epsOf]
      rw [e]
      norm_num at *; linarith
    · unfold nearF at h
      rwa [k, Bool.cond_false, show Nat.beq 7 7 = true from rfl, Bool.cond_true, seriesF_eq] at h

theorem near_nearest {b g lo hi m : ℕ} {a : W} (t : ((b, g), (lo, hi)) ∈ nearScales) (m1 : lo ≤ m) (m2 : m < hi)
    (ea : a.toNat = (149-g)*2^23 + m) (tab : a ∉ hardAbs) : Nearest (dawson (real a)) (main a) := by
  obtain ⟨g1, g2, l1, l2, b8, -, -⟩ := scales_spec _ t
  obtain ⟨cover, groups⟩ := near_cover _ t
  dsimp only at g1 g2 l1 l2 b8 cover groups
  obtain ⟨p, hp, p1, p2⟩ := covers_spec cover m1 m2
  obtain ⟨k, hk, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨sk, kn⟩ := groups k hk
  obtain ⟨tk, ts, C⟩ := AsIf.Dawsn.nearClear_spec (near_clears k kn) hp
  have R := List.all_eq_true.mp (near_runs k kn) p hp
  rw [sk] at C R
  dsimp only at C R
  obtain ⟨i1, i2, i3, -, fit, -⟩ := dClear_spec ts C
  obtain ⟨⟨V, N, hV⟩, sound⟩ := near_code t m1 m2 ea i3 fit (by omega) (by omega)
  rw [(code_real (by omega) (by omega) (by omega) (by omega) ea).1]
  exact near_patch g1 g2 ts C R p1 p2 (by rw [wordOf_eq ea]; exact tab)
    (fun k h => by rw [wordOf_eq ea] at h; exact sound k h) N hV

theorem small_nearest {a : W} (lo : 0x39000000 ≤ a.toNat) (hi : a.toNat < 0x41200000) (tab : a ∉ hardAbs) :
    Nearest (dawson (real a)) (main a) := by
  have mem (g : ℕ) (h1 : g < 37) (h0 : 25 ≤ g) : ((0, g), (2^23, 2^24)) ∈ nearScales := by interval_cases g <;> decide +kernel
  rcases (show a.toNat < 0x3f000000 ∨ (0x3f000000 ≤ a.toNat ∧ a.toNat < 0x3f800000) ∨ (0x3f800000 ≤ a.toNat ∧ a.toNat < 0x3fa00001) ∨
      (0x3fa00001 ≤ a.toNat ∧ a.toNat < 0x40000000) ∨ (0x40000000 ≤ a.toNat ∧ a.toNat < 0x40100000) ∨
      (0x40100000 ≤ a.toNat ∧ a.toNat < 0x40600000) ∨ (0x40600000 ≤ a.toNat ∧ a.toNat < 0x40800000) ∨
      (0x40800000 ≤ a.toNat ∧ a.toNat < 0x40a80000) ∨ (0x40a80000 ≤ a.toNat ∧ a.toNat < 0x41000000) ∨ 0x41000000 ≤ a.toNat by omega)
    with h | h | h | h | h | h | h | h | h | h
  · exact near_nearest (mem (150 - a.toNat/2^23) (by omega) (by omega)) (m := 2^23 + a.toNat%2^23) (by omega) (by omega) (by omega) tab
  · exact near_nearest (b := 1) (g := 24) (lo := 2^23) (hi := 2^24) (by decide +kernel) (m := a.toNat - 125*2^23) (by omega) (by omega) (by omega) tab
  · exact near_nearest (b := 2) (g := 23) (lo := 2^23) (hi := 0xa00001) (by decide +kernel) (m := a.toNat - 126*2^23) (by omega) (by omega) (by omega) tab
  · exact near_nearest (b := 3) (g := 23) (lo := 0xa00001) (hi := 2^24) (by decide +kernel) (m := a.toNat - 126*2^23) (by omega) (by omega) (by omega) tab
  · exact near_nearest (b := 3) (g := 22) (lo := 2^23) (hi := 0x900000) (by decide +kernel) (m := a.toNat - 127*2^23) (by omega) (by omega) (by omega) tab
  · exact near_nearest (b := 4) (g := 22) (lo := 0x900000) (hi := 0xe00000) (by decide +kernel) (m := a.toNat - 127*2^23) (by omega) (by omega) (by omega) tab
  · exact near_nearest (b := 5) (g := 22) (lo := 0xe00000) (hi := 2^24) (by decide +kernel) (m := a.toNat - 127*2^23) (by omega) (by omega) (by omega) tab
  · exact near_nearest (b := 5) (g := 21) (lo := 2^23) (hi := 0xa80000) (by decide +kernel) (m := a.toNat - 128*2^23) (by omega) (by omega) (by omega) tab
  · exact near_nearest (b := 6) (g := 21) (lo := 0xa80000) (hi := 2^24) (by decide +kernel) (m := a.toNat - 128*2^23) (by omega) (by omega) (by omega) tab
  · exact near_nearest (b := 7) (g := 20) (lo := 2^23) (hi := 0xa00000) (by decide +kernel) (m := a.toNat - 129*2^23) (by omega) (by omega) (by omega) tab

/-! ### The table and the assembly -/

theorem hard_big {k v m : ℕ} {x y : W} (h : farAt k v m y = true) (k3 : 3 ≤ k) (k1 : k ≤ 127) (m1 : 2^23 ≤ m) (m2 : m < 2^24)
    (m3 : k = 3 → 0xa00000 ≤ m) (ea : x.toNat = (k+126)*2^23 + m) : Nearest (dawson (real x)) y := by
  obtain ⟨i1, i2, ok, ins⟩ := farAt_spec h
  obtain ⟨-, -, -, -, -, -, r, -⟩ := big_word (x := x) (by omega) (by omega) (K := k) (m := m) (by omega) (by omega)
  have L := far_line k3 (.inl rfl) ok i1 i2 m1 m3
  have P : (0:ℝ) < 2^k := by positivity
  have back : dawson (m*2^k/2^23) = farValue k m/2^k := by unfold farValue; field_simp
  rw [r]
  refine inside_nearest ins ?_
  rw [ev_int] at L
  have s (x : ℝ) : x/2^(228+k) = x/2^228/2^k := by rw [pow_add, div_div]
  rw [back, s, s, ← sub_div, abs_div, abs_of_pos P, div_le_div_iff_of_pos_right P, abs_sub_comm, Int.cast_natCast]
  exact L

theorem hard_word {i g m : ℕ} {x y : W} (h : dAt i g m y = true) (g5 : 5 ≤ g) (g2 : g ≤ 149) (m1 : 2^23 ≤ m) (m2 : m < 2^24)
    (ea : x.toNat = (149-g)*2^23 + m) : Nearest (dawson (real x)) y := by
  rw [(code_real (by omega) g2 m1 m2 ea).1]; exact at_nearest h g5


theorem table_pairs : hardPos.map (fun l => (at1 l 0#32, at1 l 1#32)) = [(0x399285ff#32, 0x399285ff#32), (0x39d352c7#32, 0x39d352c5#32),
    (0x3a59099d#32, 0x3a590997#32), (0x3a88b9a0#32, 0x3a88b999#32), (0x3b50b93e#32, 0x3b50b8e1#32), (0x3d63612a#32, 0x3d62e9b9#32),
    (0x3da0bfd4#32, 0x3da01739#32), (0x3f365150#32, 0x3f038d35#32), (0x3f9912c7#32, 0x3f021709#32), (0x40a8eba0#32, 0x3dc5ac1d#32),
    (0x411e78d5#32, 0x3d4fd85c#32), (0x417f799e#32, 0x3d00841b#32), (0x42b5df40#32, 0x3bb42e77#32), (0x4405fa2c#32, 0x3a74944d#32),
    (0x4618e832#32, 0x38564cd9#32)] := by decide +kernel

theorem hard_nearest {l : List W} (hl : l ∈ hardPos) : Nearest (dawson (real (at1 l 0#32))) (at1 l 1#32) := by
  have near := hard_near
  have far := hard_far
  simp only [Bool.and_eq_true] at near far
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := near
  obtain ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩ := far
  have mem := List.mem_map_of_mem (f := fun l => (at1 l 0#32, at1 l 1#32)) hl
  rw [table_pairs] at mem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
  rcases mem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h.1, h.2]
  · exact hard_word h1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_word h2 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_word h3 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_word h4 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_word h5 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_word h6 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_word h7 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_word h8 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_word h9 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_word h10 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_word h11 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_big f1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_big f2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_big f3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hard_big f4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The table ends below the branch of the quotient `1/(2x)`. -/
theorem table_top : ∀ l ∈ hardPos, (at1 l 0#32).toNat < 0x46800000 := by decide +kernel

/-- Below `2^-13` the function is the input up to less than half a unit. -/
theorem near_self {y : ℝ} (h : |y| < 1/2^13) (h0 : y ≠ 0) : |dawson y - y| < |y|/2^25 := by
  have pos {a : ℝ} (a0 : 0 < a) (a1 : a < 1/2^13) : |dawson a - a| < a/2^25 := by
    have lo := dawson_low a0.le
    have hi := dawson_le a0.le
    have c : 2/3*a^3 < a/2^25 := by
      calc 2/3*a^3 = 2/3*(a*a)*a := by ring
        _ < 1/2^25*a := by
          refine mul_lt_mul_of_pos_right ?_ a0
          have : a*a ≤ 1/2^13*(1/2^13) := mul_le_mul a1.le a1.le a0.le (by positivity)
          norm_num at *; linarith
        _ = _ := by ring
    rw [abs_lt]; constructor <;> linarith
  rcases lt_or_gt_of_ne h0 with c | c
  · rw [abs_of_neg c] at h ⊢
    have := pos (a := -y) (by linarith) h
    rwa [dawson_neg, show -dawson y - -y = -(dawson y - y) by ring, abs_neg] at this
  · rw [abs_of_pos c] at h ⊢
    exact pos c h

/-- **The size of the result from `2^-13` on.** -/
theorem parts {x : W} (lo : 0x39000000 ≤ x.toNat % 2^31) (hi : x.toNat % 2^31 < 0x7f800000) :
    ∃ y, Nearest (dawson (real (AsIf.Atan.mag x))) y ∧ as_if_dawsnf_cr x = AsIf.Atan.sign x ||| y := by
  have m := AsIf.Atan.mag_toNat x
  rcases Nat.lt_or_ge (x.toNat % 2^31) 0x46800000 with t | t
  · rcases AsIf.Dawsn.eq_main lo t with ⟨l, hl, e, r⟩ | ⟨n, r⟩
    · exact ⟨_, e ▸ hard_nearest hl, r⟩
    refine ⟨_, ?_, r⟩
    rcases Nat.lt_or_ge (AsIf.Atan.mag x).toNat 0x41200000 with c | c
    · exact small_nearest (by omega) c n
    · exact far_nearest c (by omega) n
  · refine ⟨_, far_nearest (by omega) (by omega) ?_, AsIf.Dawsn.eq_top t hi⟩
    intro h
    obtain ⟨l, hl, e⟩ := List.mem_map.mp h
    have := table_top l hl
    rw [e] at this
    omega

end Dawsn

open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Dawsn

set_option maxRecDepth 10000
/-- **`dawsnf` is correctly rounded.** `dawson x = exp (-x^2) * ∫ t in 0..x, exp (t^2)`. A zero gives the same zero. -/
theorem dawsnf_correct {x : BitVec 32} (fx : finite x) :
    (real x = 0 ∧ as_if_dawsnf_cr x = x) ∨ Rounds (dawson (real x)) (as_if_dawsnf_cr x) := by
  have f : x.toNat % 2^31 < 0x7f800000 := by
    have := fx; unfold finite at this; rwa [F_sign, F_inf] at this
  have m := AsIf.Atan.mag_toNat x
  have rm := Atan.real_of_code (a := AsIf.Atan.mag x) (by omega)
  have sg : real x = if AsIf.Sincos.neg? x then -real (AsIf.Atan.mag x) else real (AsIf.Atan.mag x) := AsIfReal.real_sign x
  have ab : |real x| = real (AsIf.Atan.mag x) := by
    have r0 : 0 ≤ real (AsIf.Atan.mag x) := by rw [rm]; positivity
    rw [sg]; split
    · rw [abs_neg, abs_of_nonneg r0]
    · rw [abs_of_nonneg r0]
  have pos : x.toNat % 2^31 ≠ 0 → 0 < real (AsIf.Atan.mag x) := fun z => by
    have : 0 < value F.n (AsIf.Atan.mag x).toNat := lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_not_le fun c => by
      have := (value_le (i := (AsIf.Atan.mag x).toNat) (j := 0)).mp c; omega)
    rw [rm]; positivity
  rcases Nat.lt_or_ge (x.toNat % 2^31) 0x39000000 with a | a
  · rw [AsIf.Dawsn.eq_self a]
    by_cases z : x.toNat % 2^31 = 0
    · refine .inl ⟨?_, rfl⟩
      rw [← abs_eq_zero, ab, rm, m, z, show value F.n 0 = 0 by decide +kernel, Nat.cast_zero, zero_div]
    · right
      refine Expm1.rounds_self (by omega) f (near_self ?_ fun h => ?_)
      · have b : real 0x39000000#32 = 1/2^13 := by
          unfold real; rw [show val 0x39000000#32 = 2^136 by decide +kernel]; push_cast; norm_num
        rw [ab, ← b, rm, Atan.real_of_code (by decide)]
        have : value F.n (AsIf.Atan.mag x).toNat < value F.n (0x39000000#32 : W).toNat :=
          Nat.lt_of_not_le fun c => by have := value_le.mp c; change 0x39000000 ≤ _ at this; omega
        have : (value F.n (AsIf.Atan.mag x).toNat : ℝ) < value F.n (0x39000000#32 : W).toNat := by exact_mod_cast this
        gcongr
      · rw [h, abs_zero] at ab; exact absurd ab (pos z).ne
  · right
    obtain ⟨y, n, e⟩ := parts a f
    have r := rounds_flip (dawson_pos (pos (by omega))) n (AsIf.Sincos.neg? x)
    rw [e, show AsIf.Atan.sign x = AsIf.Sincos.signWord (AsIf.Sincos.neg? x) from AsIf.Sincos.sign_word x,
      AsIf.Sincos.or_sign (by have := n.1; omega), sg]
    split at r <;> rename_i c
    · rwa [ite_eq_left c, dawson_neg]
    · rwa [ite_eq_right c]

/-- The infinities give zeros of the same sign, which are the limits. -/
theorem dawsnf_infinity : as_if_dawsnf_cr 0x7f800000#32 = 0x00000000#32 ∧ as_if_dawsnf_cr 0xff800000#32 = 0x80000000#32 :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- A NaN gives the default NaN. -/
theorem dawsnf_nan {x : BitVec 32} (h : 0x7f800000 < x.toNat % 2^31) : as_if_dawsnf_cr x = 0x7fc00000#32 := by
  rw [AsIf.Dawsn.eq_nan h]
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  change EFT.Lane.add x x = _
  unfold EFT.Lane.add
  rw [nan]
  rfl

/-- **The remaining inputs.** The zeros are kept, and the infinities give zeros of the same sign. A NaN gives the default NaN. -/
theorem dawsnf_special : as_if_dawsnf_cr 0x00000000#32 = 0x00000000#32 ∧ as_if_dawsnf_cr 0x80000000#32 = 0x80000000#32 ∧
    as_if_dawsnf_cr 0x7f800000#32 = 0x00000000#32 ∧ as_if_dawsnf_cr 0xff800000#32 = 0x80000000#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → as_if_dawsnf_cr x = 0x7fc00000#32 :=
  ⟨by decide +kernel, by decide +kernel, dawsnf_infinity.1, dawsnf_infinity.2, fun _ h => dawsnf_nan h⟩

end AsIfReal
