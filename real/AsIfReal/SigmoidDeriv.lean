import AsIfReal.SinhOver
import AsIf.MathCore.SigmoidDerivFar
import AsIf.MathCore.SigmoidDerivBranch
import AsIf.MathCore.SigmoidDerivTable
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
**The C function `as_if_sigmoid_derivf_cr` rounds the derivative of the logistic function correctly for every binary32 input.**

The derivative is `1/(e^x + e^-x + 2)`. Everything is stated with an extra factor `2^j`, for `tanh'(x) = 4*sigmoid'(2x)`.
-/

namespace AsIfReal.SigmoidDeriv
open AsIf AsIf.Hyp AsIf.Quot AsIf.SigmoidDeriv AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Hyp AsIfReal.Quot
open AsIf.Exp (LN taylor wordOf gapOf)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600
set_option linter.constructorNameAsVariable false

/-! The function. -/

/-- The derivative of the logistic function. -/
noncomputable def bell (x : ℝ) : ℝ := 1/(exp x + exp (-x) + 2)

theorem deriv_eq (x : ℝ) : deriv Real.sigmoid x = bell x := by
  have d : deriv Real.sigmoid x = Real.sigmoid x*(1 - Real.sigmoid x) := by rw [Real.deriv_sigmoid]
  rw [d]
  unfold bell Real.sigmoid
  have p := exp_pos x
  have m := exp_pos (-x)
  have e := inverse_exp x
  have s : 1 - (1 + exp (-x))⁻¹ = exp (-x)*(1 + exp (-x))⁻¹ := by field_simp; ring
  rw [s, eq_div_iff (by positivity)]
  field_simp
  linear_combination e

theorem bell_pos (x : ℝ) : 0 < bell x := by
  have p := exp_pos x
  have m := exp_pos (-x)
  unfold bell; positivity

theorem bell_abs (x : ℝ) : bell |x| = bell x := by
  rcases abs_choice x with h | h
  · rw [h]
  · rw [h]; unfold bell; rw [neg_neg, add_comm (exp (-x))]

theorem bell_anti {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) : bell y ≤ bell x := by
  have c := cosh_le_cosh.mpr (show |x| ≤ |y| by rwa [abs_of_nonneg h0, abs_of_nonneg (h0.trans h)])
  rw [cosh_eq, cosh_eq] at c
  have p := exp_pos x
  have m := exp_pos (-x)
  unfold bell
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- `bell` in terms of `t = e^-x`. -/
theorem bell_shape (x : ℝ) : bell x = exp (-x)/((1 + exp (-x))*(1 + exp (-x))) := by
  have p := exp_pos x
  have m := exp_pos (-x)
  have e := inverse_exp x
  unfold bell
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination -e

theorem means (j : ℕ) : Means (slope j) (fun X => 2^j*bell X) := by
  intro g s X X0 hX m w
  have W0 : (0:ℝ) < 2^w := by positivity
  have J0 : (0:ℝ) < 2^j := by positivity
  have p := exp_pos X
  have n := exp_pos (-X)
  have e : mixAt ((slope j).mix g s m w) X = 2^w*(exp X + exp (-X) + 2)*(2^j*bell X - m/2^w) := by
    show ((-m : ℤ) : ℝ)*exp X + ((-m : ℤ) : ℝ)*exp (-X) + ((((2^(w+j) : ℕ) : ℤ) - 2*m : ℤ) : ℝ) = _
    unfold bell
    push_cast
    rw [pow_add]; field_simp; ring
  rw [e]
  have k : 0 < 2^w*(exp X + exp (-X) + 2) := by positivity
  constructor
  · intro h; have := pos_of_mul_pos_right h k.le; show _ < 2^j*bell X; linarith
  · intro h
    show 2^j*bell X < _
    by_contra n
    linarith [mul_nonneg k.le (show 0 ≤ 2^j*bell X - m/2^w by linarith)]

theorem den_ne (j : ℕ) (c : ℤ) : (slope j).den c ≠ [] := by 
  show AsIf.Quot.square c ≠ []; unfold AsIf.Quot.square; exact List.cons_ne_nil _ _

/-! Relative errors. -/

theorem rel_trans {x y z a b : ℝ} (h1 : |x - y| ≤ a*y) (h2 : |y - z| ≤ b*z) (a0 : 0 ≤ a) :
    |x - z| ≤ (a + b + a*b)*z := by
  have y1 : y ≤ (1 + b)*z := by linarith [(abs_le.mp h2).2]
  rw [show x - z = (x - y) + (y - z) by ring]
  refine (abs_add_le _ _).trans ?_
  calc _ ≤ a*((1 + b)*z) + b*z := by gcongr; exact h1.trans (by gcongr)
    _ = _ := by ring

theorem rel_square {x y a : ℝ} (h : |x - y| ≤ a*y) (y0 : 0 ≤ y) (a0 : 0 ≤ a) : |x*x - y*y| ≤ (2*a + a*a)*(y*y) := by
  have s : |x + y| ≤ (2 + a)*y := by
    have := abs_le.mp h
    have : 0 ≤ a*y := by positivity
    rw [abs_le]; constructor <;> linarith
  rw [show x*x - y*y = (x - y)*(x + y) by ring, abs_mul]
  calc _ ≤ a*y*((2 + a)*y) := by gcongr
    _ = _ := by ring

theorem rel_div {n m d e a b : ℝ} (h1 : |n - m| ≤ a*m) (h2 : |d - e| ≤ b*e) (m0 : 0 ≤ m) (e0 : 0 < e) (a0 : 0 ≤ a)
    (b0 : 0 ≤ b) (b1 : b ≤ 1/2) : |n/d - m/e| ≤ (a + b)*(1 + 2*b)*(m/e) := by
  have d1 : (1 - b)*e ≤ d := by linarith [(abs_le.mp h2).1]
  have d0 : 0 < d := lt_of_lt_of_le (mul_pos (by linarith) e0) d1
  have inv : e/d ≤ 1 + 2*b := by
    rw [div_le_iff₀ d0]
    have : 1 ≤ (1 + 2*b)*(1 - b) := by nlinarith
    calc e = 1*e := by ring
      _ ≤ (1 + 2*b)*(1 - b)*e := by gcongr
      _ = (1 + 2*b)*((1 - b)*e) := by ring
      _ ≤ _ := by gcongr
  have s : n/d - m/e = ((n - m)*e - m*(d - e))/(d*e) := by field_simp; ring
  rw [s, abs_div, abs_of_pos (mul_pos d0 e0)]
  have t : |(n - m)*e - m*(d - e)| ≤ (a + b)*m*e := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos e0, abs_of_nonneg m0]
    calc _ ≤ a*m*e + m*(b*e) := by gcongr
      _ = _ := by ring
  calc _ ≤ (a + b)*m*e/(d*e) := by gcongr
    _ = (a + b)*(e/d)*(m/e) := by field_simp
    _ ≤ _ := by gcongr

/-- `t/(1+t)^2` at a perturbed argument: near `t = 1` the error nearly cancels. `m` bounds `(1-t)/(1+t)`. -/
theorem perturbed {t r q m : ℝ} (t0 : 0 < t) (t1 : t ≤ 1) (h : |r - t| ≤ q*t) (q0 : 0 ≤ q) (q1 : q ≤ 1/2^10)
    (m0 : 0 ≤ m) (m1 : m ≤ 1) (hm : 1 - t ≤ m*(1 + t)) :
    |r/((1 + r)*(1 + r)) - t/((1 + t)*(1 + t))| ≤ (q*m + 5*q*q)*(t/((1 + t)*(1 + t))) := by
  have qt : q*t ≤ q*(1 + t) := by gcongr; linarith
  have b := abs_le.mp h
  have r0 : 0 < 1 + r := by nlinarith
  have low : (1 - q)*(1 + t) ≤ 1 + r := by linarith [b.1]
  have T0 : 0 < 1 + t := by linarith
  have s : r/((1 + r)*(1 + r)) - t/((1 + t)*(1 + t)) = (r - t)*(1 - t*r)/((1 + r)*(1 + r)*((1 + t)*(1 + t))) := by
    field_simp; ring
  have c : |1 - t*r| ≤ (m + q)*((1 + t)*(1 + t)) := by
    have e : 1 - t*r = (1 - t)*(1 + t) - t*(r - t) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 1 - t by linarith), abs_of_pos T0, abs_of_pos t0]
    calc _ ≤ m*(1 + t)*(1 + t) + (1 + t)*(q*(1 + t)) := by
          gcongr
          · linarith
          · exact h.trans qt
      _ = _ := by ring
  have inv : (1 + t)*(1 + t)/((1 + r)*(1 + r)) ≤ 1 + 3*q := by
    rw [div_le_iff₀ (by positivity)]
    have k : 1 ≤ (1 + 3*q)*((1 - q)*(1 - q)) := by
      have : (1 + 3*q)*((1 - q)*(1 - q)) = 1 + q*(1 - 5*q + 3*q*q) := by ring
      rw [this]
      have : 0 ≤ 1 - 5*q + 3*q*q := by norm_num at q1; nlinarith
      nlinarith
    calc (1 + t)*(1 + t) = 1*((1 + t)*(1 + t)) := by ring
      _ ≤ (1 + 3*q)*((1 - q)*(1 - q))*((1 + t)*(1 + t)) := by gcongr
      _ = (1 + 3*q)*((1 - q)*(1 + t)*((1 - q)*(1 + t))) := by ring
      _ ≤ _ := by
        have : 0 ≤ (1 - q)*(1 + t) := by norm_num at q1; exact mul_nonneg (by linarith) T0.le
        gcongr
  rw [s, abs_div, abs_mul, abs_of_pos (show 0 < (1 + r)*(1 + r)*((1 + t)*(1 + t)) by positivity)]
  calc _ ≤ q*t*((m + q)*((1 + t)*(1 + t)))/((1 + r)*(1 + r)*((1 + t)*(1 + t))) := by gcongr
    _ = q*(m + q)*((1 + t)*(1 + t)/((1 + r)*(1 + r)))*(t/((1 + t)*(1 + t))) := by field_simp
    _ ≤ q*(m + q)*(1 + 3*q)*(t/((1 + t)*(1 + t))) := by gcongr
    _ ≤ _ := by
      gcongr
      have : q*(m + q)*(1 + 3*q) = q*m + q*q*(1 + 3*m + 3*q) := by ring
      rw [this, mul_assoc 5, mul_comm 5]
      norm_num at q1
      gcongr
      linarith

/-! The polynomials. -/

/-- **A cell.** -/
theorem cell_near (j : ℕ) {X : ℝ} (x128 : X ≤ 128) :
    Cellwise (slope j) (fun X => 2^j*bell X) X (0.762/2^48) := by
  intro c Y c0 inside hY near whole
  obtain ⟨-, M1, -⟩ := sums_near c0 inside hY near
  have f1 := fall_near c
  have c2 : c/32 ≤ 448 := by
    have l := ln2_bounds
    have i := abs_le.mp (inside_bound inside)
    by_contra n
    have : (14336:ℝ) ≤ c := by exact_mod_cast (by omega : (14336:ℤ) ≤ c)
    nlinarith [i.1, l.1]
  have T : (0:ℝ) < 2^548 := by positivity
  have P0 := exp_pos X
  have N0 := exp_pos (-X)
  have E0 := exp_pos (-((2*c+1)*(log 2/64)))
  have den : ((Poly.eval ((slope j).den c) Y : ℤ) : ℝ) =
      (((Poly.eval (plus c) Y : ℤ) : ℝ)/2^548 + (2:ℝ)^(-(c/32))*((Sech.root c : ℝ)/2^100))*2^548 := by
    have e : (2:ℝ)^(448 - c/32).toNat = 2^448*(2:ℝ)^(-(c/32)) := split_power (by push_cast; ring) (by omega)
    show ((Poly.eval (AsIf.Quot.square c) Y : ℤ) : ℝ) = _
    rw [eval_square]
    push_cast
    rw [e, add_mul, div_mul_cancel₀ _ T.ne', show (2:ℝ)^548 = 2^448*2^100 by rw [← pow_add]]
    field_simp
  have up : (2:ℝ)^(slope j).up c = 2^j/2*(2:ℝ)^(-(c/32)) := by
    show (2:ℝ)^((j:ℤ) - 1 - c/32) = _
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_sub₀ (by norm_num)]; norm_num
  have num : ((Poly.eval ((slope j).num c) Y : ℤ) : ℝ) = 2^548 := by
    show (((2^548 + Y*0 : ℤ)) : ℝ) = _
    push_cast; ring
  have root : (slope j).root c = Sech.root c := rfl
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (2:ℝ)^(-(c/32))*((Sech.root c : ℝ)/2^100) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((Poly.eval (plus c) Y : ℤ) : ℝ)/2^548 := ⟨_, rfl⟩
  rw [← hM] at M1
  rw [← hR] at f1
  rw [← hM, ← hR] at den
  generalize exp (-((2*c+1)*(log 2/64))) = E at *
  obtain ⟨S, hS⟩ : ∃ S, S = exp X + exp (-X) := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; positivity
  have FS : bell X = 1/(S + 2) := by unfold bell; rw [hS]
  rw [← hS] at M1
  have D : |M + R - E*(S + 2)| ≤ 0.7606/2^48*(E*(S + 2)) := by
    rw [show M + R - E*(S + 2) = (M - E*S) + (R - 2*E) by ring]
    refine (abs_add_le _ _).trans ?_
    have t : (1:ℝ)/2^99*(2*E) ≤ 0.0001/2^48*(2*E) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have u : 0 ≤ (0.0001:ℝ)/2^48*(E*S) := by positivity
    have w : 0 ≤ (0.7605:ℝ)/2^48*(2*E) := by positivity
    calc _ ≤ 0.7605/2^48*(E*S) + 1/2^99*(2*E) := add_le_add M1 f1
      _ ≤ (0.7605/2^48*(E*S) + 0.0001/2^48*(E*S)) + (0.7605/2^48*(2*E) + 0.0001/2^48*(2*E)) := by linarith
      _ = _ := by ring
  have T0 : 0 < E*(S + 2) := by positivity
  have D0 : 0 < M + R := by
    have := (abs_le.mp D).1
    norm_num at this; linarith
  have q := rel_div (n := R) (m := 2*E) (a := 1/2^99) f1 D (by positivity) T0 (by positivity) (by positivity) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · have : (0:ℝ) < ((Poly.eval ((slope j).den c) Y : ℤ) : ℝ) := by rw [den]; positivity
    exact_mod_cast this
  · show ((2^548 : ℕ) : ℤ) ≤ (2^548 : ℤ) + Y*0
    rw [mul_zero, add_zero]; norm_num
  · rw [num, den, up, root]
    have J0 : (0:ℝ) < 2^j/2 := by positivity
    have shape : 2^j/2*(2:ℝ)^(-(c/32))*((Sech.root c : ℝ)/2^100*(2^548/((M + R)*2^548))) = 2^j/2*(R/(M + R)) := by
      rw [hR]; generalize (2:ℝ)^548 = t at *; field_simp
    have goal : 2^j*bell X = 2^j/2*(2*E/(E*(S + 2))) := by rw [FS]; field_simp
    show |_ - 2^j*bell X| ≤ 0.762/2^48*(2^j*bell X)
    rw [shape, goal, ← mul_sub, abs_mul, abs_of_pos J0]
    calc _ ≤ 2^j/2*((1/2^99 + 0.7606/2^48)*(1 + 2*(0.7606/2^48))*(2*E/(E*(S + 2)))) := by gcongr
      _ ≤ 2^j/2*(0.762/2^48*(2*E/(E*(S + 2)))) := by gcongr; norm_num
      _ = _ := by ring

/-- **The polynomial near 0.** -/
theorem patch_near (j : ℕ) {g : ℕ} {lo s : ℤ} {X : ℝ} (X0 : 0 < X) (X4 : X ≤ 1/4) (hX : X*2^g = s) :
    Patchwise (slope j) (fun X => 2^j*bell X) g lo s X (1/2^60) := by
  have n := Quot.series_near (m := ⟨1, 1, 2⟩) (g := g) (s := s) (by rwa [abs_of_pos X0]) hX
  rw [abs_of_pos X0] at n
  have T0 : (0:ℝ) < 2^(100 + 14*g) := by positivity
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ((Poly.eval (Mix.series ⟨1, 1, 2⟩ g 0 inverse) s : ℤ) : ℝ)/2^(100 + 14*g) := ⟨_, rfl⟩
  have den : ((Poly.eval ((slope j).pden g) s : ℤ) : ℝ) = W*2^(100 + 14*g) := by
    rw [hW, div_mul_cancel₀ _ T0.ne']; rfl
  have num : ((Poly.eval ((slope j).pnum g) s : ℤ) : ℝ) = 2^j*2^(100 + 14*g) := by
    show (((((2^(100 + 14*g + j) : ℕ) : ℤ) + s*0 : ℤ)) : ℝ) = _
    push_cast; rw [pow_add _ _ j]; ring
  rw [← hW] at n
  have m : mixAt ⟨1, 1, 2⟩ X = exp X + exp (-X) + 2 := by unfold mixAt; push_cast; ring
  rw [m] at n
  have a1 := add_one_le_exp X
  have a2 := add_one_le_exp (-X)
  have close : |W - (exp X + exp (-X) + 2)| ≤ 1/2^62*(exp X + exp (-X) + 2) := by
    refine n.trans ?_
    have x3 : X^3 ≤ (1/4)^3 := by gcongr
    norm_num at x3 ⊢
    linarith
  have q := rel_div (n := 1) (m := 1) (a := 0) (by norm_num) close (by norm_num) (by linarith) le_rfl (by positivity) (by norm_num)
  have W0 : 0 < W := by have := (abs_le.mp close).1; norm_num at this ⊢; linarith
  refine ⟨?_, ?_, ?_⟩
  · have : (0:ℝ) < ((Poly.eval ((slope j).pden g) s : ℤ) : ℝ) := by rw [den]; positivity
    exact_mod_cast this
  · show ((2^(100 + 14*g + j) : ℕ) : ℤ) ≤ ((2^(100 + 14*g + j) : ℕ) : ℤ) + s*0
    omega
  · rw [num, den, show 2^j*2^(100 + 14*g)/(W*2^(100 + 14*g)) = 2^j*(1/W) by field_simp]
    show |_ - 2^j*bell X| ≤ 1/2^60*(2^j*bell X)
    rw [← mul_sub, abs_mul, abs_of_pos (show (0:ℝ) < 2^j by positivity)]
    have f0 := bell_pos X
    unfold bell at f0 ⊢
    calc _ ≤ 2^j*((0 + 1/2^62)*(1 + 2*(1/2^62))*(1/(exp X + exp (-X) + 2))) := by gcongr
      _ ≤ 2^j*(1/2^60*(1/(exp X + exp (-X) + 2))) := by gcongr; norm_num
      _ = _ := by ring

/-! The computed values. -/

/-- The scaling step with the extra power of 2. -/
theorem scaled {t : DF} {k j : W} (p : Exp.Pair t.hi t.lo) (lo : 1/2^20 ≤ realPair t) (hi : realPair t ≤ 2^28)
    (hk : k.toInt.natAbs ≤ 500) (j0 : 0 ≤ j.toInt) (j1 : j.toInt ≤ 10) :
    Nearest (2^j.toInt.toNat*(realPair t*(2:ℝ)^k.toInt)) (asif_mc_scale_df_pow2 t (k + j)) := by
  have e : (k + j).toInt = k.toInt + j.toInt := by rw [BitVec.toInt_add, Int.bmod_eq_of_le] <;> omega
  have N := scale_wide (k := k + j) p lo hi (by rw [e]; omega)
  rw [e, zpow_add₀ (by norm_num), show j.toInt = ((j.toInt.toNat : ℕ) : ℤ) by omega, zpow_natCast] at N
  convert N using 1; ring

/-- `m*(1 + e^-x)` against `1 - e^-x`. -/
theorem slope_bound {X : ℝ} (h : 0 ≤ X) : 1 - exp (-X) ≤ X/2*(1 + exp (-X)) := by
  have s : sinh (X/2) ≤ X/2*cosh (X/2) := by
    refine hasSum_le (fun n => ?_) (Real.hasSum_sinh (X/2)) ((Real.hasSum_cosh (X/2)).mul_left (X/2))
    rw [pow_succ, mul_comm ((X/2)^(2*n)), mul_div_assoc]
    have : ((2*n).factorial : ℝ) ≤ ((2*n+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_le (by omega)
    gcongr
  rw [sinh_eq, cosh_eq] at s
  have m := exp_pos (-(X/2))
  have a : exp (-(X/2))*exp (X/2) = 1 := by rw [mul_comm]; exact inverse_exp _
  have b : exp (-(X/2))*exp (-(X/2)) = exp (-X) := by rw [← exp_add]; congr 1; ring
  have t := mul_le_mul_of_nonneg_left s m.le
  have e1 : exp (-(X/2))*((exp (X/2) - exp (-(X/2)))/2) = (1 - exp (-X))/2 := by linear_combination 1/2*a - 1/2*b
  have e2 : exp (-(X/2))*(X/2*((exp (X/2) + exp (-(X/2)))/2)) = X/4*(1 + exp (-X)) := by linear_combination X/4*a + X/4*b
  rw [e1, e2] at t
  linarith

/-- The exponent of the core for `-40 ≤ -x < 0`. -/
theorem core_down {X : ℝ} {k : ℤ} (h0 : 0 ≤ X) (hi : X ≤ 40) (low : 0.98 ≤ exp (-X)*(2:ℝ)^(-k))
    (high : exp (-X)*(2:ℝ)^(-k) ≤ 2.02) : -70 ≤ k ∧ k ≤ 0 := by
  have l := ln2_bounds
  have two (n : ℤ) : (2:ℝ)^n = exp (log 2*n) := by rw [exp_mul, exp_log (by norm_num), rpow_intCast]
  rw [two, ← exp_add] at low high
  constructor <;> by_contra n
  · have c : (k:ℝ) ≤ -71 := by exact_mod_cast (by omega : k ≤ -71)
    have a : 3 ≤ -X + log 2*((-k : ℤ) : ℝ) := by push_cast; nlinarith [l.1]
    linarith [add_one_le_exp (-X + log 2*((-k : ℤ) : ℝ))]
  · have c : (1:ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have a : -X + log 2*((-k : ℤ) : ℝ) ≤ -0.6931 := by push_cast; nlinarith [l.1]
    have b := add_one_le_exp (0.6931:ℝ)
    have d := inverse_exp 0.6931
    have e := exp_le_exp.mpr a
    have f := exp_pos (-0.6931:ℝ)
    have : exp (-0.6931)*1.6931 ≤ 1 := by rw [← d, mul_comm]; gcongr; linarith
    linarith [low.trans e]

/-- The core at a negated argument. -/
theorem core_neg {a : W} (fa : finite a) {e : ℕ} (he : e ≤ 7) (h : (val a).natAbs ≤ 2^(149+e)) :
    Computed (-real a) e (core (fneg a)).1 (core (fneg a)).2 := by
  have vn : val (fneg a) = -val a := neg_val _
  have rn : real (fneg a) = -real a := by unfold real; rw [vn]; push_cast; ring
  have fn : finite (fneg a) := finite_neg fa
  have C := computed fn he (by rw [vn, Int.natAbs_neg]; exact h)
  rwa [rn] at C

set_option maxHeartbeats 1000000 in
/-- **The computed value below 36.** `m` bounds `tanh (a/2)`. -/
theorem middle_value {a : W} (fa : finite a) {e : ℕ} (he : e ≤ 7) (h : (val a).natAbs ≤ 2^(149+e))
    (lo : 0 < real a) (hi : real a ≤ 36) {m : ℝ} (m0 : 0 ≤ m) (m1 : m ≤ 1)
    (hm : 1 - exp (-real a) ≤ m*(1 + exp (-real a))) :
    ∃ V : ℝ, (∀ j : W, 0 ≤ j.toInt → j.toInt ≤ 10 → Nearest (2^j.toInt.toNat*V) (middle (fneg a) j)) ∧
      |V - bell (real a)| ≤ ((17 + 5*2^e)*m + 26.16)/2^48*bell (real a) := by
  have C := core_neg fa he h
  unfold middle
  generalize core (fneg a) = r at *
  obtain ⟨v, k⟩ := r
  dsimp only at *
  obtain ⟨v1, v2, v3, v4⟩ := core_words C
  have q1 := tiny_error he
  obtain ⟨pair, small, -, err, low, high⟩ := C
  obtain ⟨k1, k2⟩ := core_down lo.le (hi.trans (by norm_num)) low high
  -- `P = 2^k` as a rational number.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = -k.toInt := ⟨(-k.toInt).toNat, by omega⟩
  have en : (-k.toInt).toNat = n := by omega
  obtain ⟨P, hP⟩ : ∃ P : ℚ, P = 1/2^n := ⟨_, rfl⟩
  have cP : (P:ℝ) = (2:ℝ)^k.toInt := by
    rw [hP, show k.toInt = -(n:ℤ) by omega, zpow_neg, zpow_natCast]; push_cast; rw [one_div]
  have P0 : (0:ℝ) < P := by rw [cP]; positivity
  have inv : (2:ℝ)^(-k.toInt)*P = 1 := by rw [cP, ← zpow_add₀ (by norm_num)]; simp
  obtain ⟨t, ht⟩ : ∃ t, t = exp (-real a) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; exact exp_pos _
  have t1 : t ≤ 1 := by rw [ht]; exact exp_le_one_iff.mpr (by linarith)
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (17 + 5*2^e)/2^48 := ⟨_, rfl⟩
  rw [← hq] at err q1
  rw [← ht] at err hm
  have q0 : 0 ≤ q := by rw [hq]; positivity
  obtain ⟨r, hr⟩ : ∃ r, r = realPair v*P := ⟨_, rfl⟩
  have near : |r - t| ≤ q*t := by
    have e : t = t*(2:ℝ)^(-k.toInt)*P := by rw [mul_assoc, inv, mul_one]
    rw [hr]
    calc |realPair v*P - t| = |realPair v - t*(2:ℝ)^(-k.toInt)| * P := by
          rw [← abs_of_pos P0, ← abs_mul, abs_of_pos P0, sub_mul, ← e]
      _ ≤ q*(t*(2:ℝ)^(-k.toInt))*P := by gcongr
      _ = _ := by rw [mul_assoc, ← e]
  have rb := abs_le.mp near
  have qt : q*t ≤ 1/2^38*1 := by gcongr
  have r0 : 0 < r := by
    have : q*t ≤ 1/2^38*t := by gcongr
    norm_num at this; linarith [rb.1]
  have r1 : r ≤ 1 + 1/2^38 := by linarith [rb.2]
  have rv1 : ((Real32.rv v.hi : ℚ) : ℝ) = real v.hi := real_rv _
  have rv2 : ((Real32.rv v.lo : ℚ) : ℝ) = real v.lo := real_rv _
  have H : real v.hi*P ≤ 1.000001*r := by
    rw [hr, ← mul_assoc]; gcongr
    have := abs_le.mp v3
    norm_num at this ⊢; linarith [this.1]
  have cast_le {x : ℚ} {y : ℚ} (h : (x:ℝ) ≤ y) : x ≤ y := by exact_mod_cast h
  have a1 : (97/100 : ℚ) ≤ Real32.rv v.hi := cast_le (by rw [rv1]; push_cast; norm_num at v1 ⊢; linarith)
  have a2 : Real32.rv v.hi ≤ 203/100 := cast_le (by rw [rv1]; push_cast; norm_num at v2 ⊢; linarith)
  obtain ⟨dp, d1, d2, near1⟩ := under_near (P := P) pair k1 k2 a1 a2 (by rw [en, hP]; field_simp)
    (cast_le (by push_cast; rw [rv1]; norm_num at H r1 ⊢; linarith))
  obtain ⟨qp, E, near2, near3⟩ := ratio_near pair a1 a2 dp d1 d2
  have near1 := cast_within near1
  have near2 := cast_within near2
  have near3 := cast_within near3
  have dh : ((Real32.rv (under v k).hi : ℚ) : ℝ) = real (under v k).hi := real_rv _
  push_cast at near1 near2 near3
  simp only [real_rv] at near1
  simp only [real_rv] at near2
  simp only [real_rv] at near3
  obtain ⟨D, hD⟩ : ∃ D, D = realPair (under v k) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = realPair (ratio v k) := ⟨_, rfl⟩
  have near1 : |D - (1 + r)| ≤ 2.05/2^48*(1 + r) := by
    refine le_trans (le_of_eq (by rw [hD, hr]; unfold realPair; rfl)) (near1.trans ?_)
    rw [show (2.05:ℝ)/2^48*(1 + r) = 2.05*(1 + r)/2^48 by ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    norm_num at H r1 ⊢; linarith
  have ratio := abs_le.mp (pair_ratio dp)
  have d9 : (0.99:ℝ) ≤ real (under v k).hi := by
    have : ((99/100 : ℚ) : ℝ) ≤ ((Real32.rv (under v k).hi : ℚ) : ℝ) := by exact_mod_cast d1
    rw [dh] at this; push_cast at this; norm_num at this ⊢; linarith
  rw [abs_of_pos (by linarith)] at ratio
  have Dh : real (under v k).hi ≤ 1.000001*D := by
    rw [hD]; unfold realPair; norm_num at ratio d9 ⊢; linarith [ratio.1]
  have near2 : |(E:ℝ) - D*D| ≤ 6.0301/2^48*(D*D) := by
    refine le_trans (le_of_eq (by rw [hD]; unfold realPair; rfl)) (near2.trans ?_)
    have D0 : 0 ≤ D := by linarith
    calc _ ≤ 603/100*(1.000001*D*(1.000001*D))/2^48 := by gcongr
      _ = 6.03*(1.000001*1.000001)/2^48*(D*D) := by ring
      _ ≤ _ := by
        have : 0 ≤ D*D := mul_self_nonneg D
        gcongr; norm_num
  have R0 : 0 < 1 + r := by linarith
  have near2 := rel_trans near2 (rel_square near1 R0.le (by norm_num)) (by norm_num)
  have near2 : |(E:ℝ) - (1 + r)*(1 + r)| ≤ 10.1302/2^48*((1 + r)*(1 + r)) := by
    refine near2.trans ?_
    gcongr; norm_num
  have E0 : (0:ℝ) < E := by
    have := (abs_le.mp near2).1
    have s : 0 < (1 + r)*(1 + r) := by positivity
    norm_num at this; linarith
  have V0 : 0 < realPair v := by
    by_contra n
    linarith [mul_nonneg (show 0 ≤ -realPair v by linarith) P0.le]
  have near3 : |Q*E - realPair v| ≤ 16.001/2^48*realPair v := by
    refine le_trans (le_of_eq (by rw [hQ]; unfold realPair; rfl)) (near3.trans ?_)
    have := abs_le.mp v3
    norm_num at this v1 ⊢; linarith [this.1]
  have part := rel_div near3 near2 V0.le (by positivity) (by norm_num) (by norm_num) (by norm_num)
  rw [mul_div_cancel_right₀ _ E0.ne'] at part
  -- The quotient lies between 1/5 and 3.
  have big : 0.96 ≤ realPair v ∧ realPair v ≤ 2.04 := by
    have := abs_le.mp v3
    norm_num at this v1 v2 ⊢; constructor <;> linarith [this.1, this.2]
  have r2 : r ≤ 1.01 := by norm_num at r1 ⊢; linarith
  have rr : r*r ≤ 1.01*1.01 := mul_le_mul r2 r2 r0.le (by norm_num)
  have ro : (1 + r)*(1 + r) = 1 + 2*r + r*r := by ring
  have sq1 : 1 ≤ (1 + r)*(1 + r) := by rw [ro]; linarith [mul_pos r0 r0]
  have sq2 : (1 + r)*(1 + r) ≤ 4.1 := by rw [ro]; norm_num at rr r2 ⊢; linarith
  have ex1 : 0.23 ≤ realPair v/((1 + r)*(1 + r)) := by
    rw [le_div_iff₀ (by linarith)]; norm_num at big sq2 ⊢; linarith [big.1]
  have ex2 : realPair v/((1 + r)*(1 + r)) ≤ 2.04 := by
    rw [div_le_iff₀ (by linarith)]; norm_num at big sq1 ⊢; linarith [big.2]
  have pb := abs_le.mp part
  refine ⟨Q*P, fun j j0 j1 => ?_, ?_⟩
  · rw [hQ, cP]
    exact scaled qp (by rw [← hQ]; norm_num at pb ex1 ex2 ⊢; linarith [pb.1])
      (by rw [← hQ]; norm_num at pb ex1 ex2 ⊢; linarith [pb.2]) (by omega) j0 j1
  · have shape : bell (real a) = t/((1 + t)*(1 + t)) := by rw [bell_shape, ← ht]
    have part : |Q*P - r/((1 + r)*(1 + r))| ≤ 26.14/2^48*(r/((1 + r)*(1 + r))) := by
      rw [show r/((1 + r)*(1 + r)) = realPair v/((1 + r)*(1 + r))*P by rw [hr]; ring, ← sub_mul, abs_mul, abs_of_pos P0,
        ← mul_assoc]
      have : 0 ≤ realPair v/((1 + r)*(1 + r)) := by linarith
      gcongr
      refine part.trans ?_
      gcongr; norm_num
    have pert := perturbed t0 t1 near q0 (q1.trans (by norm_num)) m0 m1 hm
    have all := rel_trans part pert (by norm_num)
    rw [shape]
    refine all.trans ?_
    have F0 : 0 ≤ t/((1 + t)*(1 + t)) := by positivity
    gcongr
    have qq : q*q ≤ 1/2^38*(1/2^38) := by gcongr
    have qm : q*m ≤ 1/2^38*1 := by gcongr
    have e : ((17 + 5*2^e)*m + 26.16)/2^48 = q*m + 26.16/2^48 := by rw [hq]; ring
    rw [e]
    norm_num at qq qm ⊢; linarith

/-- **The computed value from 36 on**, where the denominator is left out. -/
theorem tail_value {a : W} (fa : finite a) {e : ℕ} (he : e ≤ 7) (h : (val a).natAbs ≤ 2^(149+e))
    (lo : 36 ≤ real a) (hi : real a ≤ 128) :
    ∃ V : ℝ, (∀ j : W, 0 ≤ j.toInt → j.toInt ≤ 10 → Nearest (2^j.toInt.toNat*V) (tail (fneg a) j)) ∧
      |V - bell (real a)| ≤ ((17 + 5*2^e) + 26.16)/2^48*bell (real a) := by
  have C := core_neg fa he h
  unfold tail
  generalize core (fneg a) = r at *
  obtain ⟨v, k⟩ := r
  dsimp only at *
  obtain ⟨v1, v2, v3, v4⟩ := core_words C
  have q1 := tiny_error he
  obtain ⟨pair, small, -, err, low, high⟩ := C
  have ks : k.toInt.natAbs ≤ 250 := by
    have l := ln2_bounds
    have two (n : ℤ) : (2:ℝ)^n = exp (log 2*n) := by rw [exp_mul, exp_log (by norm_num), rpow_intCast]
    rw [two, ← exp_add] at low high
    by_contra n
    rcases (by omega : 251 ≤ k.toInt ∨ k.toInt ≤ -251) with c | c
    · have c : (251:ℝ) ≤ k.toInt := by exact_mod_cast c
      have t : -real a + log 2*((-k.toInt : ℤ) : ℝ) ≤ -1 := by push_cast; nlinarith [l.1]
      have d : exp (-1) ≤ 1/2 := by
        rw [exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (1:ℝ)])
      linarith [exp_le_exp.mpr t]
    · have c : (k.toInt:ℝ) ≤ -251 := by exact_mod_cast c
      have t : 2 ≤ -real a + log 2*((-k.toInt : ℤ) : ℝ) := by push_cast; nlinarith [l.1]
      linarith [add_one_le_exp (-real a + log 2*((-k.toInt : ℤ) : ℝ))]
  have big : 0.96 ≤ realPair v ∧ realPair v ≤ 2.04 := by
    have := abs_le.mp v3
    norm_num at this v1 v2 ⊢; constructor <;> linarith [this.1, this.2]
  refine ⟨realPair v*(2:ℝ)^k.toInt, fun j j0 j1 => scaled pair (by norm_num at big ⊢; linarith [big.1])
    (by norm_num at big ⊢; linarith [big.2]) (by omega) j0 j1, ?_⟩
  have P0 : (0:ℝ) < 2^k.toInt := by positivity
  have inv : (2:ℝ)^(-k.toInt)*(2:ℝ)^k.toInt = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
  rw [bell_shape]
  have t0 := exp_pos (-real a)
  have rest : exp (-real a) ≤ 1/2^51 := by
    have a2 : (2.718:ℝ)^36 ≤ exp (real a) := (SinhOver.exp_nat 36).trans (exp_le_exp.mpr (by push_cast; linarith))
    have a3 : (2:ℝ)^51 ≤ 2.718^36 := by norm_num
    have a4 := inverse_exp (real a)
    rw [le_div_iff₀ (by positivity)]
    calc exp (-real a)*2^51 ≤ exp (-real a)*exp (real a) := by gcongr; exact a3.trans a2
      _ = 1 := by rw [mul_comm]; exact a4
  generalize exp (-real a) = t at *
  have E1 : (2:ℝ)^e ≤ 128 := by
    calc (2:ℝ)^e ≤ 2^7 := pow_le_pow_right₀ (by norm_num) he
      _ = 128 := by norm_num
  have E0 : (0:ℝ) < 2^e := by positivity
  have near : |realPair v*(2:ℝ)^k.toInt - t| ≤ (17 + 5*2^e)/2^48*t := by
    have e' : t = t*(2:ℝ)^(-k.toInt)*(2:ℝ)^k.toInt := by rw [mul_assoc, inv, mul_one]
    generalize (2:ℝ)^k.toInt = P at *
    calc |realPair v*P - t| = |realPair v - t*(2:ℝ)^(-k.toInt)| * P := by
          rw [← abs_of_pos P0, ← abs_mul, abs_of_pos P0, sub_mul, ← e']
      _ ≤ (17 + 5*2^e)/2^48*(t*(2:ℝ)^(-k.toInt))*P := by gcongr
      _ = _ := by rw [mul_assoc, ← e']
  have two : |t - t/((1 + t)*(1 + t))| ≤ 1/2^49*(t/((1 + t)*(1 + t))) := by
    have s : t - t/((1 + t)*(1 + t)) = (2*t + t*t)*(t/((1 + t)*(1 + t))) := by field_simp; ring
    rw [s, abs_of_nonneg (by positivity)]
    gcongr
    have : t*t ≤ 1/2^51*t := by gcongr
    norm_num at rest this ⊢; linarith
  have all := rel_trans near two (by positivity)
  refine all.trans ?_
  have F0 : 0 ≤ t/((1 + t)*(1 + t)) := by positivity
  gcongr
  have : ((17:ℝ) + 5*2^e)/2^48*(1/2^49) ≤ 1000/2^48*(1/2^49) := by gcongr; linarith
  have e' : ((17:ℝ) + 5*2^e + 26.16)/2^48 = (17 + 5*2^e)/2^48 + 26.16/2^48 := by ring
  rw [e']
  norm_num at this ⊢; linarith

/-- The word 36. -/
theorem split_36 {a : W} (h : a.toNat < 0x7f800000) : fle 0x42100000#32 a = decide (0x42100000 ≤ a.toNat) ∧
    (0x42100000 ≤ a.toNat → 36 ≤ real a) ∧ (a.toNat < 0x42100000 → real a ≤ 36) := by
  have v := val_code a
  rw [Nat.mod_eq_of_lt (by omega)] at v
  have ra : real a = (value F.n a.toNat : ℝ)/2^149 := by
    unfold real; rw [show val a = ((value F.n a.toNat : ℕ) : ℤ) by have := v.2.1 (by omega); omega, Int.cast_natCast]
  have thirty : value F.n 0x42100000 = 36*2^149 := by decide +kernel
  refine ⟨SinhOver.fle_nat (by decide) h, fun m => ?_, fun m => ?_⟩
  · rw [ra, le_div_iff₀ (by positivity)]
    have : 36*2^149 ≤ value F.n a.toNat := by rw [← thirty]; exact value_le.mpr m
    exact_mod_cast this
  · rw [ra, div_le_iff₀ (by positivity)]
    have : value F.n a.toNat ≤ 36*2^149 := by rw [← thirty]; exact value_le.mpr m.le
    exact_mod_cast this

/-- **The computed value of the arithmetic**, for every power `j`. -/
theorem power_value {a : W} (fa : finite a) (h : a.toNat < 0x7f800000) {e : ℕ} (he : e ≤ 7)
    (hv : (val a).natAbs ≤ 2^(149+e)) (lo : 0 < real a) (hi : real a ≤ 128) {m : ℝ} (m0 : 0 ≤ m) (m1 : m ≤ 1)
    (hm : 1 - exp (-real a) ≤ m*(1 + exp (-real a))) (top : 36 ≤ real a → m = 1) :
    ∃ V : ℝ, (∀ j : W, 0 ≤ j.toInt → j.toInt ≤ 10 → Nearest (2^j.toInt.toNat*V) (power j a)) ∧
      |V - bell (real a)| ≤ ((17 + 5*2^e)*m + 26.16)/2^48*bell (real a) := by
  obtain ⟨s1, s2, s3⟩ := split_36 h
  unfold power
  rw [s1]
  by_cases c : 0x42100000 ≤ a.toNat
  · rw [decide_eq_true c]
    simp only [cond_t]
    obtain ⟨V, N, hV⟩ := tail_value fa he hv (s2 c) hi
    refine ⟨V, N, ?_⟩
    rw [top (s2 c), mul_one]; exact hV
  · rw [decide_eq_false c]
    simp only [cond_f]
    exact middle_value fa he hv lo (s3 (by omega)) m0 m1 hm

/-! Ranges. -/

/-- The binade of the values between two inputs of the same binade. The function decreases. -/
theorem binade {j g : ℕ} {K lo hi s : ℤ} {X : ℝ} (g1 : 17 ≤ g) (hX : X*2^g = s) (l0 : 0 < lo) (h24 : hi ≤ 2^24)
    (h1 : lo ≤ s) (h2 : s < hi) (o1 : (slope j).sits K g lo = true) (o2 : (slope j).sits K g (hi-1) = true) :
    2^K*(1 - 1/2^27) ≤ 2^j*bell X ∧ 2^j*bell X ≤ 2^K*(2*(1 + 1/2^27)) := by
  have G : (0:ℝ) < 2^g := by positivity
  have J : (0:ℝ) < 2^j := by positivity
  have at' {t : ℤ} (t0 : 0 < t) (t1 : t ≤ 2^24) : 0 < (t:ℝ)/2^g ∧ (t:ℝ)/2^g*2^g = t ∧ (t:ℝ)/2^g ≤ 128 := by
    have a : (0:ℝ) < t := by exact_mod_cast t0
    have b : (t:ℝ) ≤ 2^24 := by exact_mod_cast t1
    exact ⟨by positivity, by field_simp, SinhOver.below_128 g1 (by gcongr)⟩
  have l := at' l0 (by omega)
  have u := at' (t := hi-1) (by omega) (by omega)
  have X1 : (lo:ℝ)/2^g ≤ X := by
    rw [div_le_iff₀ G, hX]; exact_mod_cast h1
  have X2 : X ≤ ((hi-1 : ℤ) : ℝ)/2^g := by
    rw [le_div_iff₀ G, hX]; exact_mod_cast (by omega : s ≤ hi-1)
  have a := (Quot.sits_real (means j) u.1 u.2.1 u.2.2 o2).1
  have b := (Quot.sits_real (means j) l.1 l.2.1 l.2.2 o1).2
  exact ⟨a.trans (by gcongr; exact bell_anti (l.1.le.trans X1) X2), le_trans (by gcongr; exact bell_anti l.1.le X1) b⟩

/-- The bound of `tanh (x/2)` for the inputs of a binade. -/
noncomputable def factor (g : ℕ) : ℝ := if g ≤ 23 then 1 else 2^23/2^g

theorem factor_ok {g : ℕ} {X : ℝ} (X0 : 0 ≤ X) (h : X ≤ 2^24/2^g) :
    0 ≤ factor g ∧ factor g ≤ 1 ∧ 1 - exp (-X) ≤ factor g*(1 + exp (-X)) ∧ (36 ≤ X → factor g = 1) := by
  have m := exp_pos (-X)
  unfold factor
  split
  · exact ⟨by norm_num, le_rfl, by linarith, fun _ => rfl⟩
  · have G : (0:ℝ) < 2^g := by positivity
    have big : (2:ℝ)^24 ≤ 2^g := pow_le_pow_right₀ (by norm_num) (by omega)
    refine ⟨by positivity, by rw [div_le_one G]; linarith [show (2:ℝ)^23 ≤ 2^24 by norm_num], (slope_bound X0).trans ?_, fun t => ?_⟩
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc X/2 ≤ 2^24/2^g/2 := by linarith
        _ = _ := by ring
    · have : (2:ℝ)^24/2^g ≤ 1 := by rw [div_le_one G]; exact big
      linarith

/-- The room of the sweeps. -/
theorem rooms {g : ℕ} (g1 : 17 ≤ g) (g2 : g ≤ 36) :
    0.762/2^48 + ((17 + 5*2^(24-g))*factor g + 26.16)/2^48 ≤ (1:ℝ)/2^32 ∧
    0.762/2^48 + 1.01/2^(if g ≤ 20 then 46 else 52) + ((17 + 5*2^(24-g))*factor g + 26.16)/2^48 <
      (0.999*rate g/2^50 : ℝ) := by
  interval_cases g <;> norm_num [factor, rate]

/-- **Every magnitude with an ordinary result.** The computed value comes along for `tanh'`. -/
theorem ordinary_rounds {a : W} (fa : finite a) (low : a.toNat < 2^31) (h1 : 0x39000000 ≤ a.toNat)
    (h2 : a.toNat < 0x42cff1b5) (soft : a ∉ hardWords) : Nearest (bell (real a)) (outcome a) ∧
      ∃ V : ℝ, Nearest V (outcome a) ∧ Nearest (4*V) (power 2#32 a) := by
  obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := Exp.word_at (x := a) (by omega) (by omega)
  rw [Nat.mod_eq_of_lt low] at hg hs
  have g17 : 17 ≤ g := by omega
  have g36 : g ≤ 36 := by omega
  have hX := word_real (by omega) e
  obtain ⟨X0, X1, X2⟩ := SinhOver.inputs hX (by omega) (by omega)
  have x128 := SinhOver.below_128 g17 X2
  obtain ⟨m0, m1, hm, top⟩ := factor_ok X0.le X2
  obtain ⟨V, N, hV⟩ := power_value fa (by omega) (e := 24-g) (by omega) (size_bound e (by omega) (by omega)) X0 x128
    m0 m1 hm top
  obtain ⟨r1, r2⟩ := rooms g17 g36
  have N0 := N 0#32 (by decide) (by decide)
  have N2 := N 2#32 (by decide) (by decide)
  rw [show (0#32 : W).toInt.toNat = 0 by decide, pow_zero, one_mul] at N0
  rw [show (2#32 : W).toInt.toNat = 2 by decide, show (2:ℝ)^2 = 4 by norm_num] at N2
  refine ⟨?_, V, N0, N2⟩
  have F0 := bell_pos (real a)
  have one : (2:ℝ)^0*bell (real a) = bell (real a) := by rw [pow_zero, one_mul]
  have fast : ∀ p : W → Bool, AsIf.SigmoidDeriv.fast a p = true → p (power 0#32 a) = true := fun p h => fast_sound h
  rw [← one] at hV ⊢
  change Nearest ((fun X => 2^0*bell X) (real a)) _
  by_cases g26 : 26 ≤ g
  · obtain ⟨r, mem, rg, lo, hi⟩ := find_patch (s := s) g26 g36 (by omega) (by omega)
    obtain ⟨swept, points, ok⟩ := all_patches r mem
    have fit := List.all_eq_true.mp patches_fit r mem
    simp only [patchFits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fit
    obtain ⟨⟨⟨e1, e2⟩, l0⟩, h24⟩ := fit
    simp only [Quot.Patch.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨K0, o1⟩, o2⟩ := ok
    subst rg
    obtain ⟨b1, b2⟩ := binade g17 hX l0 h24 lo hi o1 o2
    have X4 : real a ≤ 1/4 := by
      refine X2.trans ?_
      rw [div_le_iff₀ (by positivity)]
      calc (2:ℝ)^24 = 1/4*2^26 := by norm_num
        _ ≤ _ := by gcongr; norm_num
    rw [ite_eq_right (by omega)] at r2
    refine Quot.patch_nearest (means 0) (by simp [AsIf.Quot.slope, Mix.series, inverse]) X0 x128 hX (by rw [e2]; norm_num) K0 swept
      points lo hi w soft fast (by rw [one]; exact F0) b1 b2 (patch_near 0 X0 X4 hX) hV ?_ ?_ N0
    · linarith [r1, show (1:ℝ)/2^60 ≤ 0.762/2^48 by norm_num]
    · rw [e1, e2]; linarith [r2, show (1:ℝ)/2^60 ≤ 0.762/2^48 by norm_num]
  · obtain ⟨r, mem, rg, lo, hi⟩ := find_span (s := s) g17 (by omega) (by omega) (by unfold last limit; split <;> omega)
    obtain ⟨swept, points, ok⟩ := all_spans r mem
    have fit := List.all_eq_true.mp spans_fit r mem
    simp only [spanFits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fit
    obtain ⟨⟨⟨e1, e2⟩, l0⟩, h24⟩ := fit
    simp only [Quot.Span.ok, Bool.and_eq_true] at ok
    obtain ⟨⟨sound, o1⟩, o2⟩ := ok
    subst rg
    obtain ⟨b1, b2⟩ := binade g17 hX l0 h24 lo hi o1 o2
    refine Quot.span_nearest (means 0) (den_ne 0) X0 x128 hX (by omega) (by rw [e2]; split <;> omega) swept points sound lo hi w
      soft fast (by rw [one]; exact F0) b1 b2 (cell_near 0 x128) hV r1 ?_ N0
    rw [e1, e2]; exact r2

/-- Near 0. -/
theorem near_quarter {X : ℝ} (h : |X| ≤ 1/2^12) : 1/4*(1 - 3/2^27) ≤ bell X ∧ bell X ≤ 1/4 := by
  have low : 2 ≤ exp X + exp (-X) := by linarith [add_one_le_exp X, add_one_le_exp (-X)]
  have c := cosh_le_exp_half_sq X
  rw [cosh_eq] at c
  have sq : X^2/2 ≤ 1/2^25 := by
    have : |X|^2 ≤ (1/2^12)^2 := by gcongr
    rw [sq_abs] at this
    norm_num at this ⊢; linarith
  have sq0 : 0 ≤ X^2/2 := by positivity
  have b := abs_le.mp (abs_exp_sub_one_sub_id_le (x := X^2/2) (by rw [abs_of_nonneg sq0]; exact sq.trans (by norm_num)))
  have sq2 : (X^2/2)^2 ≤ (1/2^25)^2 := by gcongr
  have high : exp X + exp (-X) ≤ 2 + 5/2^26 := by norm_num at sq sq2 ⊢; linarith [b.2]
  have p := exp_pos X
  have n := exp_pos (-X)
  unfold bell
  constructor
  · rw [le_div_iff₀ (by positivity)]
    calc 1/4*(1 - 3/2^27)*(exp X + exp (-X) + 2) ≤ 1/4*(1 - 3/2^27)*(2 + 5/2^26 + 2) := by gcongr
      _ ≤ 1 := by norm_num
  · rw [div_le_iff₀ (by positivity)]; linarith

theorem tiny_size {x : W} (h : x.toNat % 2^31 < 0x39000000) : |real x| ≤ 1/2^13 := by
  have T : (0:ℝ) < 2^149 := by positivity
  have up : (val x).natAbs ≤ 2^136 := by
    rw [(val_code x).1, show 2^136 = value F.n 0x39000000 by decide +kernel]
    exact value_le.mpr h.le
  unfold real
  rw [abs_div, abs_of_pos T, div_le_iff₀ T, ← Int.cast_abs, ← Nat.cast_natAbs]
  have : ((val x).natAbs : ℝ) ≤ ((2^136 : ℕ) : ℝ) := by exact_mod_cast up
  refine this.trans ?_
  norm_num

/-- A quarter. -/
theorem nearest_quarter {v : ℝ} (lo : 1/4*(1 - 3/2^27) ≤ v) (hi : v ≤ 1/4) : Nearest v 0x3e800000#32 := by
  have c1 : cut 0x3e7fffff = 1/4*(1 - 1/2^25) := by
    unfold cut
    rw [show mid 0x3e7fffff = 2^148-2^123 by decide +kernel, Nat.cast_sub (by norm_num)]
    norm_num
  have c2 : cut 0x3e800000 = 1/4*(1 + 1/2^24) := by
    unfold cut
    rw [show mid 0x3e800000 = 2^148+2^124 by decide +kernel]
    norm_num
  refine nearest_between (by decide) (by decide) ?_ ?_
  · rw [show (0x3e800000#32 : W).toNat - 1 = 0x3e7fffff from rfl, c1]; norm_num at lo ⊢; linarith
  · rw [show (0x3e800000#32 : W).toNat = 0x3e800000 from rfl, c2]; norm_num at hi ⊢; linarith

/-- `x ≥ 103.97`: underflow to 0. -/
theorem high_value {a : W} (h : 0x42cff1b5 ≤ a.toNat) (h' : a.toNat < 2^31) : bell (real a) ≤ 1/2^150*(1 - 1/2^20) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have v : 0xcff1b5*2^132 ≤ val a := by
    have c := (val_code a).1
    have d := (val_code a).2.1 h'
    have : value F.n 0x42cff1b5 ≤ value F.n (a.toNat % 2^31) := value_le.mpr (by omega)
    rw [show value F.n 0x42cff1b5 = 0xcff1b5*2^132 by decide +kernel, ← c] at this
    omega
  have X : ((limit : ℤ) : ℝ)/2^17 ≤ real a := by
    unfold real limit
    rw [le_div_iff₀ T]
    have : ((0xcff1b5*2^132 : ℤ) : ℝ) ≤ (val a : ℝ) := by exact_mod_cast v
    refine le_trans (le_of_eq ?_) this
    push_cast; norm_num
  have X0 : 0 < ((limit : ℤ) : ℝ)/2^17 := by unfold limit; push_cast; positivity
  refine (bell_anti X0.le X).trans ?_
  have p := (positive_real (X := ((limit : ℤ) : ℝ)/2^17) limit_low (by field_simp) (by
    rw [abs_of_pos X0]; unfold limit; push_cast; norm_num)).2
  rw [Quot.mix_neg] at p
  have := (means 0 17 limit _ X0 (by field_simp) (2^20 - 1) 170).2 (by linarith)
  dsimp only at this
  rw [pow_zero, one_mul] at this
  refine this.le.trans (le_of_eq ?_)
  push_cast; norm_num

theorem high_rounds {a : W} (h : 0x42cff1b5 ≤ a.toNat) (h' : a.toNat < 2^31) : Nearest (bell (real a)) 0#32 := by
  have := high_value h h'
  exact nearest_zero (by norm_num at this ⊢; linarith)

/-- Between the underflow of the function and the branch for it, the arithmetic underflows. -/
theorem tail_zero {a : W} (fa : finite a) (h : 0x42cff1b5 ≤ a.toNat) (h' : a.toNat < 0x42d00000) :
    outcome a = 0#32 := by
  obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := Exp.word_at (x := a) (by omega) (by omega)
  rw [Nat.mod_eq_of_lt (show a.toNat < 2^31 by omega)] at hg hs
  have g17 : g = 17 := by omega
  subst g17
  have hX := word_real (by omega) e
  obtain ⟨X0, X1, X2⟩ := SinhOver.inputs hX (by omega) (by omega)
  obtain ⟨m0, m1, hm, top⟩ := factor_ok X0.le X2
  obtain ⟨V, N, hV⟩ := power_value fa (by omega) (e := 7) (by omega) (size_bound e (by omega) (by omega)) X0
    (X2.trans (by norm_num)) m0 m1 hm top
  have N0 := N 0#32 (by decide) (by decide)
  rw [show (0#32 : W).toInt.toNat = 0 by decide, pow_zero, one_mul] at N0
  refine N0.unique (nearest_zero ?_)
  have small := high_value h (by omega)
  have F0 := bell_pos (real a)
  have c : ((17:ℝ) + 5*2^7)*factor 17 + 26.16 ≤ 700 := by norm_num [factor]
  have := (abs_le.mp hV).2
  have d : (((17:ℝ) + 5*2^7)*factor 17 + 26.16)/2^48*bell (real a) ≤ 700/2^48*bell (real a) := by gcongr
  norm_num at this d small ⊢; linarith

/-- The inputs of the table. -/
theorem hard_rounds {x : W} (h : x ∈ hardWords) : Nearest (bell |real x|) (as_if_sigmoid_derivf_cr x) := by
  have m := hard_mag h
  have ok := List.all_eq_true.mp entries_ok _ m
  rw [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨ok, even⟩ := ok
  have same : as_if_sigmoid_derivf_cr x = as_if_sigmoid_derivf_cr (x &&& 0x7fffffff#32) := by
    have e := mag_eq x
    have lt := x.isLt
    by_cases s : x.toNat < 2^31
    · exact congrArg _ (BitVec.eq_of_toNat_eq (by rw [e]; omega))
    · rw [← even]; refine congrArg _ (BitVec.eq_of_toNat_eq ?_)
      rw [BitVec.toNat_add, e, show (0x80000000#32).toNat = 2^31 by rfl]; omega
  rw [same, ← mag_real]
  generalize x &&& 0x7fffffff#32 = a at *
  unfold hardOk at ok
  extract_lets g s at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨e, g17, hg⟩, b⟩ := ok
  have hX := word_real hg e
  obtain ⟨X0, -, X2⟩ := SinhOver.inputs hX (by omega) (by omega)
  have := AsIfReal.Quot.nearest_of_right (means 0) X0 hX (SinhOver.below_128 g17 X2) b
  rwa [pow_zero, one_mul] at this

end AsIfReal.SigmoidDeriv

namespace AsIfReal
open AsIf AsIf.Hyp AsIf.SigmoidDeriv AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Hyp AsIfReal.SigmoidDeriv

set_option maxRecDepth 10000
set_option exponentiation.threshold 600
set_option linter.constructorNameAsVariable false

/-- **`as_if_sigmoid_derivf_cr` is correctly rounded.** For every finite input, zeros and subnormals included, the
result is the binary32 number nearest to the derivative of the logistic function, ties to even, with gradual underflow. -/
theorem sigmoid_derivf_correct {x : BitVec 32} (fx : finite x) :
    Nearest (deriv Real.sigmoid (real x)) (as_if_sigmoid_derivf_cr x) := by
  have f := Exp.fields fx
  have fa := mag_finite fx
  have ra := mag_real x
  have ma : (x &&& 0x7fffffff#32).toNat = x.toNat % 2^31 := mag_eq x
  rw [deriv_eq, of_number (by omega)]
  by_cases tiny : x.toNat % 2^31 < 0x39000000
  · rw [of_tiny (by omega)]
    obtain ⟨lo, hi⟩ := near_quarter ((tiny_size tiny).trans (by norm_num))
    exact nearest_quarter lo hi
  rw [← bell_abs]
  by_cases top : 0x42d00000 ≤ x.toNat % 2^31
  · rw [of_high (by omega) (by omega), ← ra]; exact high_rounds (by omega) (by omega)
  by_cases hard : x ∈ hardWords
  · rw [← of_number (by omega)]; exact hard_rounds hard
  rw [AsIf.SigmoidDeriv.ordinary (by omega) (by omega) hard, ← ra]
  have soft : x &&& 0x7fffffff#32 ∉ hardWords := fun h => hard (hard_both h)
  by_cases high : 0x42cff1b5 ≤ x.toNat % 2^31
  · rw [tail_zero fa (by omega) (by omega)]
    exact high_rounds (by omega) (by omega)
  · exact (ordinary_rounds fa (by omega) (by omega) (by omega) soft).1

/-- The remaining inputs: both infinities give `+0`, and a NaN gives a NaN. -/
theorem sigmoid_derivf_special : as_if_sigmoid_derivf_cr 0x7f800000#32 = 0#32 ∧
    as_if_sigmoid_derivf_cr 0xff800000#32 = 0#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_sigmoid_derivf_cr x).toNat % 2^31 := by
  refine ⟨?_, ?_, fun x h => ?_⟩
  · rw [of_number (by decide), show (0x7f800000#32 &&& 0x7fffffff#32 : W) = 0x7f800000#32 by decide, of_infinity]
  · rw [of_number (by decide), show (0xff800000#32 &&& 0x7fffffff#32 : W) = 0x7f800000#32 by decide, of_infinity]
  rw [AsIf.SigmoidDeriv.of_nan h]
  change 0x7f800000 < (add x x).toNat % 2^31
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  unfold add
  rw [nan]
  decide +kernel

end AsIfReal
