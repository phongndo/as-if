import AsIfReal.TanhDeriv
import AsIf.MathCore.TanhfNear
import AsIf.MathCore.TanhfFar
import AsIf.MathCore.TanhfLink
import AsIf.MathCore.TanhfBranch
import AsIf.MathCore.TanhfTable

/-! **The C function `as_if_tanhf_cr` rounds `tanh x` correctly for every binary32 input.** -/

namespace AsIfReal.Tanhf
open AsIf AsIf.Hyp AsIf.Quot AsIf.Tanhf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Hyp AsIfReal.Quot
open AsIfReal.SigmoidDeriv (rel_trans rel_div slope_bound)
open AsIf.Exp (LN taylor wordOf gapOf)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600
set_option linter.constructorNameAsVariable false

/-! The function. -/

theorem of_exp (x : ℝ) : tanh x = (exp x - exp (-x))/(exp x + exp (-x)) := by
  have a := exp_pos x
  have b := exp_pos (-x)
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq]; field_simp

/-- With `e^2x`. -/
theorem of_square (x : ℝ) : tanh x = (exp (2*x) - 1)/(exp (2*x) + 1) := by
  have a := exp_pos x
  have b := exp_pos (-x)
  have i := inverse_exp x
  have e : exp (2*x) = exp x*exp x := by rw [← exp_add]; congr 1; ring
  rw [of_exp, e, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-2*exp x)*i

theorem grows {x y : ℝ} (h : x ≤ y) : tanh x ≤ tanh y := by
  have a := exp_le_exp.mpr (show 2*x ≤ 2*y by linarith)
  have b := exp_pos (2*x)
  rw [of_square, of_square, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem positive {x : ℝ} (h : 0 < x) : 0 < tanh x := by
  have a := one_lt_exp_iff.mpr (show 0 < 2*x by linarith)
  rw [of_square]
  exact div_pos (by linarith) (by linarith)

theorem below {x : ℝ} (h : 0 ≤ x) : tanh x ≤ x := by
  have s := slope_bound (show 0 ≤ 2*x by linarith)
  have p := exp_pos (2*x)
  have i := inverse_exp (2*x)
  have n := exp_pos (-(2*x))
  rw [of_square, div_le_iff₀ (by linarith)]
  have t := mul_le_mul_of_nonneg_left s p.le
  linarith [show exp (2*x)*(1 - exp (-(2*x))) = exp (2*x) - 1 by linear_combination -i,
    show exp (2*x)*(2*x/2*(1 + exp (-(2*x)))) = x*(exp (2*x) + 1) by linear_combination x*i]

theorem means : Means tanhKind tanh := by
  intro g s X X0 hX m w
  have W0 : (0:ℝ) < 2^w := by positivity
  have p := exp_pos X
  have n := exp_pos (-X)
  have e : mixAt (tanhKind.mix g s m w) X = 2^w*(exp X + exp (-X))*(tanh X - m/2^w) := by
    rw [of_exp]
    show ((((2^w : ℕ) : ℤ) - m : ℤ) : ℝ)*exp X + ((-(((2^w : ℕ) : ℤ) + m) : ℤ) : ℝ)*exp (-X) + ((0:ℤ) : ℝ) = _
    push_cast
    field_simp; ring
  rw [e]
  have k : 0 < 2^w*(exp X + exp (-X)) := by positivity
  constructor
  · intro h; linarith [pos_of_mul_pos_right h k.le]
  · intro h
    by_contra n
    linarith [mul_nonneg k.le (show 0 ≤ tanh X - m/2^w by linarith)]

theorem den_ne (c : ℤ) : tanhKind.den c ≠ [] := by show AsIf.Quot.plus c ≠ []; exact List.cons_ne_nil _ _

/-! The polynomials. -/

/-- **A cell.** `q` bounds `coth X`. -/
theorem cell_near {X q : ℝ} (hq : 1 ≤ q) (q5 : q ≤ 5)
    (C : exp X + exp (-X) ≤ q*(exp X - exp (-X))) : Cellwise tanhKind tanh X (0.761*(1 + q)/2^48) := by
  intro c Y c0 inside hY near whole
  obtain ⟨M1, W1, e1⟩ := sums_near c0 inside hY near
  have s1 := exp_inside inside
  have T : (0:ℝ) < 2^548 := by positivity
  have num : tanhKind.num c = AsIf.Quot.minus c := rfl
  have den : tanhKind.den c = AsIf.Quot.plus c := rfl
  have up : tanhKind.up c = 0 := rfl
  have root : tanhKind.root c = 2^100 := rfl
  have fl : tanhKind.floor c = 2^546 := rfl
  rw [num, up, root, den, fl, of_exp]
  have E0 := exp_pos (-((2*c+1)*(log 2/64)))
  generalize exp (-((2*c+1)*(log 2/64))) = E at *
  generalize exp (X - (2*c+1)*(log 2/64)) = p at *
  obtain ⟨S, hS⟩ : ∃ S, S = exp X - exp (-X) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = exp X + exp (-X) := ⟨_, rfl⟩
  have m0 := exp_pos (-X)
  have x0 := exp_pos X
  rw [← hS, ← hP] at C M1
  rw [← hP] at W1
  rw [← hS, ← hP]
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((Poly.eval (AsIf.Quot.minus c) Y : ℤ) : ℝ)/2^548 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ((Poly.eval (AsIf.Quot.plus c) Y : ℤ) : ℝ)/2^548 := ⟨_, rfl⟩
  have hN : ((Poly.eval (AsIf.Quot.minus c) Y : ℤ) : ℝ) = M*2^548 := by rw [hM]; field_simp
  have hD : ((Poly.eval (AsIf.Quot.plus c) Y : ℤ) : ℝ) = W*2^548 := by rw [hW]; field_simp
  rw [← hM] at M1
  rw [← hW] at W1
  have P0 : 0 < P := by linarith
  have S0 : 0 < S := by
    by_contra n
    linarith [mul_nonneg (show 0 ≤ q by linarith) (show 0 ≤ -S by linarith)]
  have sum : S*(1 + q) ≥ 2*exp X := by linarith
  have ES : 0.3295 ≤ E*S := by
    have a : E*(2*exp X) ≤ E*(S*(1 + q)) := by gcongr
    have b : E*S*(1 + q) ≤ E*S*6 := by gcongr; linarith
    linarith [s1.1]
  have EP : E*P ≤ q*(E*S) := by
    calc E*P ≤ E*(q*S) := by gcongr
      _ = _ := by ring
  have EP0 : 0 < E*P := by positivity
  have M2 : |M - E*S| ≤ 0.7605*q/2^48*(E*S) := by
    refine M1.trans ?_
    calc _ ≤ 0.7605/2^48*(q*(E*S)) := by gcongr
      _ = _ := by ring
  have M3 : 1/4 ≤ M := by
    have a := (abs_le.mp M1).1
    have b : E*P ≤ 5*(E*S) := EP.trans (by gcongr)
    norm_num at a b ES ⊢; linarith
  have W2 : 0 < W := by
    have := (abs_le.mp W1).1
    norm_num at this; linarith
  refine ⟨?_, ?_, ?_⟩
  · have : (0:ℝ) < ((Poly.eval (AsIf.Quot.plus c) Y : ℤ) : ℝ) := by rw [hD]; positivity
    exact_mod_cast this
  · have : (((2^546 : ℕ) : ℤ) : ℝ) ≤ ((Poly.eval (AsIf.Quot.minus c) Y : ℤ) : ℝ) := by
      rw [hN, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, show (2:ℝ)^548 = 4*2^546 by
        rw [show (4:ℝ) = 2^2 by norm_num, ← pow_add]]
      have : (0:ℝ) < 2^546 := by positivity
      generalize (2:ℝ)^546 = t at *
      calc t = 1/4*(4*t) := by ring
        _ ≤ M*(4*t) := by gcongr
    exact_mod_cast this
  · rw [hN, hD]
    have shape : (2:ℝ)^(0:ℤ)*(((2^100 : ℕ) : ℝ)/2^100*(M*2^548/(W*2^548))) = M/W := by
      rw [show ((2^100 : ℕ) : ℝ)/2^100 = 1 by norm_num, one_mul]
      generalize (2:ℝ)^548 = t at *
      field_simp
    have r := rel_div M2 W1 (by positivity) EP0 (by positivity) (by norm_num) (by norm_num)
    rw [show E*S/(E*P) = S/P by field_simp] at r
    rw [shape]
    refine r.trans ?_
    have F0 : 0 ≤ S/P := by positivity
    gcongr
    norm_num; linarith

/-- **The polynomials near 0.** -/
theorem patch_near {g : ℕ} {lo s : ℤ} {X : ℝ} (X0 : 0 < X) (X4 : X ≤ 1/4) (hX : X*2^g = s) (l0 : 0 ≤ lo) (l1 : lo ≤ s) :
    Patchwise tanhKind tanh g lo s X (1/2^60) := by
  have n := AsIfReal.Quot.series_near (m := ⟨1, -1, 0⟩) (g := g) (s := s) (by rwa [abs_of_pos X0]) hX
  have d := AsIfReal.Quot.series_near (m := ⟨1, 1, 0⟩) (g := g) (s := s) (by rwa [abs_of_pos X0]) hX
  rw [abs_of_pos X0] at n d
  have G0 : (0:ℝ) < 2^g := by positivity
  have T0 : (0:ℝ) < 2^(100 + 14*g) := by positivity
  unfold Patchwise
  have num : tanhKind.pnum g = Mix.series ⟨1, -1, 0⟩ g 0 inverse := rfl
  have den : tanhKind.pden g = Mix.series ⟨1, 1, 0⟩ g 0 inverse := rfl
  have fl : tanhKind.pfloor g lo = lo.toNat*2^(100 + 13*g) := rfl
  rw [num, den, fl]
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((Poly.eval (Mix.series ⟨1, -1, 0⟩ g 0 inverse) s : ℤ) : ℝ)/2^(100 + 14*g) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ((Poly.eval (Mix.series ⟨1, 1, 0⟩ g 0 inverse) s : ℤ) : ℝ)/2^(100 + 14*g) := ⟨_, rfl⟩
  have eN : ((Poly.eval (Mix.series ⟨1, -1, 0⟩ g 0 inverse) s : ℤ) : ℝ) = A*2^(100 + 14*g) := by rw [hA]; field_simp
  have eD : ((Poly.eval (Mix.series ⟨1, 1, 0⟩ g 0 inverse) s : ℤ) : ℝ) = B*2^(100 + 14*g) := by rw [hB]; field_simp
  rw [← hA] at n
  rw [← hB] at d
  have x := exp_pos X
  have y := exp_pos (-X)
  have m1 : mixAt ⟨1, -1, 0⟩ X = exp X - exp (-X) := by unfold mixAt; push_cast; ring
  have m2 : mixAt ⟨1, 1, 0⟩ X = exp X + exp (-X) := by unfold mixAt; push_cast; ring
  rw [m1] at n
  rw [m2] at d
  norm_num at n d
  have S2 : 2*X ≤ exp X - exp (-X) := by
    have := Sinh.sinh_line X0.le
    rw [sinh_eq] at this; linarith
  have P2 : 2 ≤ exp X + exp (-X) := by linarith [add_one_le_exp X, add_one_le_exp (-X)]
  rw [of_exp]
  generalize exp X - exp (-X) = S at *
  generalize exp X + exp (-X) = P at *
  have x2 : X^2 ≤ (1/4)^2 := by gcongr
  have n' : |A - S| ≤ 1/2^64*S := by
    refine n.trans ?_
    have a : X^2*X ≤ (1/4)^2*X := by gcongr
    norm_num at a ⊢; linarith
  have d' : |B - P| ≤ 1/2^64*P := by
    refine d.trans ?_
    have a : X^2*X ≤ (1/4)^2*(1/4) := by gcongr
    norm_num at a ⊢; linarith
  have r := rel_div n' d' (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have B0 : 0 < B := by have := (abs_le.mp d').1; norm_num at this; linarith
  have A1 : X ≤ A := by have := (abs_le.mp n').1; norm_num at this; linarith
  refine ⟨?_, ?_, ?_⟩
  · have : (0:ℝ) < ((Poly.eval (Mix.series ⟨1, 1, 0⟩ g 0 inverse) s : ℤ) : ℝ) := by rw [eD]; positivity
    exact_mod_cast this
  · have : (((lo.toNat*2^(100 + 13*g) : ℕ) : ℤ) : ℝ) ≤ ((Poly.eval (Mix.series ⟨1, -1, 0⟩ g 0 inverse) s : ℤ) : ℝ) := by
      have e : ((lo.toNat : ℤ) : ℝ) ≤ X*2^g := by rw [hX, Int.toNat_of_nonneg l0]; exact_mod_cast l1
      rw [eN, Nat.cast_mul, Nat.cast_pow, Int.cast_mul, Int.cast_pow]
      push_cast at e ⊢
      calc _ ≤ X*2^g*2^(100 + 13*g) := by gcongr
        _ = X*2^(100 + 14*g) := by rw [mul_assoc, ← pow_add]; congr 2; ring
        _ ≤ _ := by gcongr
    exact_mod_cast this
  · rw [eD, eN, mul_div_mul_right _ _ T0.ne']
    refine r.trans ?_
    have : 0 ≤ S/P := div_nonneg (by linarith) (by linarith)
    gcongr; norm_num

/-! The computed values. -/

/-- The first 8 terms of `tanh x/x`, where `y` is `x^2`. -/
noncomputable def head (y : ℝ) : ℝ := 1 - y/3 + 2*y^2/15 - 17*y^3/315 + 62*y^4/2835 - 1382*y^5/155925 +
  21844*y^6/6081075 - 929569*y^7/638512875

/-- The coefficients of the program in the same form. -/
theorem tail_code {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1/16) : |1 - y*poly AsIf.Tanhf.coeffs (-y) - head y| ≤ 1/2^90 := by
  have p (n : ℕ) : 0 ≤ y^n ∧ y^n ≤ 1 := ⟨by positivity, pow_le_one₀ h0 (by linarith)⟩
  have p2 := p 2
  have p3 := p 3
  have p4 := p 4
  have p5 := p 5
  have p6 := p 6
  have p7 := p 7
  have e : 1 - y*poly AsIf.Tanhf.coeffs (-y) - head y = (422550200076076467165567735125/2^100 - 1/3)*(-y) +
      (169020080030430586866227094050/2^100 - 2/15)*y^2 + (68412889536126666112520490449/2^100 - 17/315)*(-y^3) +
      (27722870269541524829910264103/2^100 - 62/2835)*y^4 + (11235485839444688362151315247/2^100 - 1382/155925)*(-y^5) +
      (4553563261657756736480636206/2^100 - 21844/6081075)*y^6 +
      (1845489334578500044372462970/2^100 - 929569/638512875)*(-y^7) := by
    unfold head
    simp only [AsIf.Tanhf.coeffs, poly]
    push_cast; ring
  rw [e, abs_le]
  norm_num
  constructor <;> linarith [p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2, p6.1, p6.2, p7.1, p7.2]

/-- The terms that are left out. The first one is `0.00059*y^8`. -/
theorem tanh_head {x : ℝ} (x0 : 0 < x) (x4 : x ≤ 1/4) : |x*head (x*x) - tanh x| ≤ x*(0.000595*(x*x)^8) := by
  have ax : |x| = x := abs_of_pos x0
  have E1 := Real.exp_bound (x := x) (by rw [ax]; linarith) (n := 18) (by norm_num)
  have E2 := Real.exp_bound (x := -x) (by rw [abs_neg, ax]; linarith) (n := 18) (by norm_num)
  rw [abs_neg] at E2
  rw [ax] at E1 E2
  obtain ⟨y, hy⟩ : ∃ y, y = x*x := ⟨_, rfl⟩
  have y0 : 0 < y := by rw [hy]; positivity
  have y1 : y ≤ 1/16 := by rw [hy]; nlinarith
  obtain ⟨S, hS⟩ : ∃ S, S = 1 + y/6 + y^2/120 + y^3/5040 + y^4/362880 + y^5/39916800 + y^6/6227020800 +
    y^7/1307674368000 + y^8/355687428096000 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 1 + y/2 + y^2/24 + y^3/720 + y^4/40320 + y^5/3628800 + y^6/479001600 +
    y^7/87178291200 + y^8/20922789888000 := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = x^18*(((Nat.succ 18 : ℕ) : ℝ)/((Nat.factorial 18 : ℕ)*(18 : ℕ))) := ⟨_, rfl⟩
  rw [← hε] at E1 E2
  have sc : |cosh x - C| ≤ ε := by
    have e : cosh x - C = ((exp x - ∑ m ∈ Finset.range 18, x^m/(m.factorial : ℝ)) +
        (exp (-x) - ∑ m ∈ Finset.range 18, (-x)^m/(m.factorial : ℝ)))/2 := by
      rw [cosh_eq, hC, hy]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast; ring
    have a1 := abs_le.mp E1
    have a2 := abs_le.mp E2
    rw [e, abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have ss : |sinh x - x*S| ≤ ε := by
    have e : sinh x - x*S = ((exp x - ∑ m ∈ Finset.range 18, x^m/(m.factorial : ℝ)) -
        (exp (-x) - ∑ m ∈ Finset.range 18, (-x)^m/(m.factorial : ℝ)))/2 := by
      rw [sinh_eq, hS, hy]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast; ring
    have a1 := abs_le.mp E1
    have a2 := abs_le.mp E2
    rw [e, abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have e0 : 0 ≤ ε := (abs_nonneg _).trans sc
  have e1 : ε ≤ 1/2^50*(x*y^8) := by
    have : x^18 = x*(x*y^8) := by rw [hy]; ring
    rw [hε, this]
    have : (((Nat.succ 18 : ℕ) : ℝ)/((Nat.factorial 18 : ℕ)*(18 : ℕ))) ≤ 1/2^50 := by norm_num [Nat.factorial]
    calc x*(x*y^8)*(((Nat.succ 18 : ℕ) : ℝ)/((Nat.factorial 18 : ℕ)*(18 : ℕ))) ≤ 1*(x*y^8)*(1/2^50) := by
          gcongr; linarith
      _ = _ := by ring
  -- The product of the polynomials.
  have prod : head y*C - S = y^8*(-6404582/10854718875 - 10523356867/188305108992000*y - 19132402697/9886018222080000*y^2 -
      587821141/16730184683520000*y^3 - 642348071/1631193006643200000*y^4 - 190756021/63616527259084800000*y^5 -
      1226683/74219281802265600000*y^6 - 929569/13359470724407808000000*y^7) := by
    unfold head; rw [hC, hS]; ring
  have pw (n : ℕ) : 0 ≤ y^n ∧ y^n ≤ 1 := ⟨by positivity, pow_le_one₀ y0.le (by linarith)⟩
  have p2 := pw 2
  have p3 := pw 3
  have p4 := pw 4
  have p5 := pw 5
  have p6 := pw 6
  have p7 := pw 7
  have q2 : y^2 ≤ 1/256 := by nlinarith
  have pr : |head y*C - S| ≤ 0.0005945*y^8 := by
    rw [prod, abs_mul, abs_of_pos (show 0 < y^8 by positivity), mul_comm]
    gcongr
    rw [abs_le]
    norm_num
    constructor <;> linarith [p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2, p6.1, p6.2, p7.1, p7.2]
  have h1 : |head y| ≤ 1 := by
    have q3 : y^3 ≤ 1/16*y^2 := by rw [show y^3 = y*y^2 by ring]; gcongr
    have q5 : y^5 ≤ 1/16*y^4 := by rw [show y^5 = y*y^4 by ring]; gcongr
    have q7 : y^7 ≤ 1/16*y^6 := by rw [show y^7 = y*y^6 by ring]; gcongr
    have r2 : y^2 ≤ 1/16*y := by nlinarith
    have r4 : y^4 ≤ 1/16*y^3 := by rw [show y^4 = y*y^3 by ring]; gcongr
    have r6 : y^6 ≤ 1/16*y^5 := by rw [show y^6 = y*y^5 by ring]; gcongr
    unfold head
    rw [abs_le]
    constructor <;> linarith [p2.1, p3.1, p4.1, p5.1, p6.1, p7.1]
  have c1 := one_le_cosh x
  have c0 : 0 < cosh x := by linarith
  have shape : x*head y - tanh x = (x*(head y*C - S) + x*head y*(cosh x - C) - (sinh x - x*S))/cosh x := by
    rw [tanh_eq_sinh_div_cosh]; field_simp; ring
  rw [← hy, shape, abs_div, abs_of_pos c0, div_le_iff₀ c0]
  have t1 : |x*(head y*C - S)| ≤ x*(0.0005945*y^8) := by rw [abs_mul, ax]; gcongr
  have t2 : |x*head y*(cosh x - C)| ≤ 1*1*ε := by
    rw [abs_mul, abs_mul, ax]
    have : x ≤ 1 := by linarith
    gcongr
  have b := abs_le.mp t1
  have c := abs_le.mp t2
  have d := abs_le.mp ss
  have big : x*(0.000595*y^8)*1 ≤ x*(0.000595*y^8)*cosh x := by gcongr
  refine le_trans ?_ big
  have z : 0 ≤ x*y^8 := by positivity
  norm_num at e1 b
  rw [abs_le]; constructor <;> norm_num <;> linarith [b.1, b.2, c.1, c.2, d.1, d.2]

/-- From below, near 0. -/
theorem above {x : ℝ} (x0 : 0 < x) (x4 : x ≤ 1/4) : x*(1 - x*x/3) ≤ tanh x := by
  have h := (abs_le.mp (tanh_head x0 x4)).2
  have y0 : 0 < x*x := by positivity
  have y1 : x*x ≤ 1/16 := by nlinarith
  have key : 1 - x*x/3 ≤ head (x*x) - 0.000595*(x*x)^8 := by
    generalize x*x = y at *
    have q3 : y^3 ≤ 1/16*y^2 := by rw [show y^3 = y*y^2 by ring]; gcongr
    have q5 : y^5 ≤ 1/16*y^4 := by rw [show y^5 = y*y^4 by ring]; gcongr
    have q7 : y^7 ≤ 1/16*y^6 := by rw [show y^7 = y*y^6 by ring]; gcongr
    have q8 : y^8 ≤ 1*y^2 := by
      rw [show y^8 = y^6*y^2 by ring]; gcongr; exact pow_le_one₀ y0.le (by linarith)
    have p2 : 0 < y^2 := by positivity
    have p4 : 0 < y^4 := by positivity
    have p6 : 0 < y^6 := by positivity
    unfold head
    linarith
  have := mul_le_mul_of_nonneg_left key x0.le
  linarith

/-- The computed value for `2^-12 ≤ x < 1/8`. -/
theorem near_value {a : W} (fa : finite a) (lo : 2^137 ≤ (val a).natAbs) (hi : (val a).natAbs ≤ 2^146)
    (pos : 0 < real a) (eighth : real a ≤ 1/8) :
    ∃ V : ℝ, Nearest V (near a) ∧ |V - tanh (real a)| ≤ 2.32/2^48*tanh (real a) := by
  have ra : ((Real32.rv a : ℚ) : ℝ) = real a := real_rv a
  obtain ⟨pair, near⟩ := sum_near fa lo hi (by
    have : ((0:ℚ):ℝ) ≤ ((Real32.rv a : ℚ) : ℝ) := by rw [ra]; push_cast; exact pos.le
    exact_mod_cast this)
  have near := cast_within near
  push_cast at near
  rw [real_rv, real_rv, poly_cast] at near
  push_cast at near
  rw [ra] at near
  have y0 : 0 ≤ real a*real a := by positivity
  have y1 : real a*real a ≤ 1/64 := by nlinarith
  have c := tail_code y0 (by linarith)
  have s := tanh_head pos (by linarith)
  have F := above pos (by linarith)
  have small : real a*(0.000595*(real a*real a)^8) ≤ real a*(0.0006/2^48) := by
    gcongr
    calc 0.000595*(real a*real a)^8 ≤ 0.000595*(1/64)^8 := by gcongr
      _ ≤ _ := by norm_num
  have F2 : 0.9947*real a ≤ tanh (real a) := by
    refine le_trans ?_ F
    rw [mul_comm]; gcongr; linarith
  have c' : |real a - real a*real a*real a*poly AsIf.Tanhf.coeffs (-(real a*real a)) - real a*head (real a*real a)| ≤
      real a*(1/2^90) := by
    rw [show real a - real a*real a*real a*poly AsIf.Tanhf.coeffs (-(real a*real a)) - real a*head (real a*real a) =
      real a*(1 - real a*real a*poly AsIf.Tanhf.coeffs (-(real a*real a)) - head (real a*real a)) by ring, abs_mul, abs_of_pos pos]
    gcongr
  have total : |realPair (sum a) - tanh (real a)| ≤ 2.301/2^48*real a := by
    have a1 := abs_le.mp near
    have a2 := abs_le.mp s
    have a3 := abs_le.mp c'
    unfold realPair
    norm_num at a1 a2 a3 small ⊢
    rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  have V0 : 0 < realPair (sum a) := by
    have := (abs_le.mp total).1
    norm_num at this ⊢; linarith
  refine ⟨_, sum_nearest pair.hi pair.lo V0, total.trans ?_⟩
  norm_num at F2 ⊢; linarith

/-- The exponent of the core for the arguments from `1/4` to 18.1. -/
theorem core_up {X : ℝ} {k : ℤ} (lo : 1/4 ≤ X) (hi : X ≤ 18.1) (low : 0.98 ≤ exp X*(2:ℝ)^(-k))
    (high : exp X*(2:ℝ)^(-k) ≤ 2.02) : 0 ≤ k ∧ k ≤ 26 := by
  have l := ln2_bounds
  have two (n : ℤ) : (2:ℝ)^n = exp (log 2*n) := by rw [exp_mul, exp_log (by norm_num), rpow_intCast]
  rw [two, ← exp_add] at low high
  constructor <;> by_contra n
  · have c : (k:ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    have a : 0.9431 ≤ X + log 2*((-k : ℤ) : ℝ) := by push_cast; nlinarith [l.1]
    have b := quadratic_le_exp_of_nonneg (show 0 ≤ X + log 2*((-k : ℤ) : ℝ) by linarith)
    have d : (0.9431:ℝ)^2 ≤ (X + log 2*((-k : ℤ) : ℝ))^2 := by gcongr
    norm_num at a b d high; linarith
  · have c : (27:ℝ) ≤ k := by exact_mod_cast (by omega : 27 ≤ k)
    have a : X + log 2*((-k : ℤ) : ℝ) ≤ -0.6 := by push_cast; nlinarith [l.1]
    have b := add_one_le_exp (0.6:ℝ)
    have d := inverse_exp 0.6
    have e := exp_le_exp.mpr a
    have f := exp_pos (-0.6:ℝ)
    have : exp (-0.6)*1.6 ≤ 1 := by rw [← d, mul_comm]; gcongr; linarith
    linarith [low.trans e]

/-- The error of `e^2x` in `(r-1)/(r+1)`. `κ` bounds `2t/(t^2-1)`. -/
theorem perturbed {t r q κ : ℝ} (t1 : 1 < t) (h : |r - t| ≤ q*t) (q0 : 0 ≤ q) (q1 : q ≤ 1/2)
    (hκ : 2*t ≤ κ*((t - 1)*(t + 1))) :
    |(r - 1)/(r + 1) - (t - 1)/(t + 1)| ≤ q*κ*(1 + 2*q)*((t - 1)/(t + 1)) := by
  have b := abs_le.mp h
  have T : 0 < t + 1 := by linarith
  have U : 0 < t - 1 := by linarith
  have low : (1 - q)*(t + 1) ≤ r + 1 := by nlinarith [b.1]
  have R : 0 < r + 1 := lt_of_lt_of_le (mul_pos (by linarith) T) low
  have κ0 : 0 ≤ κ := by
    by_contra n
    linarith [mul_neg_of_neg_of_pos (not_le.mp n) (mul_pos U T)]
  have e : (r - 1)/(r + 1) - (t - 1)/(t + 1) = 2*(r - t)/((r + 1)*(t + 1)) := by field_simp; ring
  rw [e, abs_div, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num), abs_of_pos (mul_pos R T), ← mul_div_assoc,
    div_le_div_iff₀ (mul_pos R T) T]
  have up : t + 1 ≤ (1 + 2*q)*(r + 1) := by
    calc t + 1 ≤ (1 + 2*q)*((1 - q)*(t + 1)) := by nlinarith [mul_nonneg q0 (show 0 ≤ 1 - 2*q by linarith)]
      _ ≤ _ := by gcongr
  calc 2*|r - t| * (t + 1) ≤ 2*(q*t)*(t + 1) := by gcongr
    _ = q*(2*t)*(t + 1) := by ring
    _ ≤ q*(κ*((t - 1)*(t + 1)))*((1 + 2*q)*(r + 1)) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- **The computed value from `1/8` on.** `τ` bounds `e^-2a`. -/
theorem middle_value {a : W} (fa : finite a) {d : ℕ} (he : d ≤ 7) (size : (val a).natAbs ≤ 2^(148+d))
    (lo : 1/8 ≤ real a) (hi : real a ≤ 9.05) {τ : ℝ} (ht : exp (-(2*real a)) + 1/2^30 ≤ τ) (τ1 : τ ≤ 0.7789) :
    ∃ V : ℝ, Nearest V (middle a) ∧ |V - tanh (real a)| ≤
      ((17 + 5*2^d)*(2*τ/(1 - τ^2)) + (2.042 - 1.02*τ)/(1 - τ) + 18.1)/2^48*tanh (real a) := by
  obtain ⟨fn, vn⟩ := double fa (size.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have rn : real (fmul 0x40000000#32 a) = 2*real a := by unfold real; rw [vn]; push_cast; ring
  have C := computed fn he (by
    rw [vn, Int.natAbs_mul, show 149 + d = (148 + d) + 1 by omega, pow_succ, mul_comm]
    exact Nat.mul_le_mul size (by decide))
  rw [rn] at C
  unfold middle core
  generalize asif_exp_df_scaled ⟨fmul 0x40000000#32 a, 0#32⟩ = r at *
  obtain ⟨v, k⟩ := r
  dsimp only at *
  obtain ⟨v1, v2, v3, v4⟩ := core_words C
  have q1 := tiny_error he
  obtain ⟨pair, small, -, err, low, high⟩ := C
  obtain ⟨k1, k2⟩ := core_up (show 1/4 ≤ 2*real a by linarith) (by norm_num at hi ⊢; linarith) low high
  -- `P = 2^k` as a rational number.
  obtain ⟨P, hP⟩ : ∃ P : ℚ, P = 2^k.toInt.toNat := ⟨_, rfl⟩
  have cP : (P:ℝ) = (2:ℝ)^k.toInt := by
    rw [hP]; push_cast; rw [← zpow_natCast, Int.toNat_of_nonneg k1]
  have P0 : (0:ℝ) < P := by rw [cP]; positivity
  have inv : (2:ℝ)^(-k.toInt)*P = 1 := by rw [cP, ← zpow_add₀ (by norm_num)]; simp
  rw [of_square]
  have it := inverse_exp (2*real a)
  obtain ⟨t, hT⟩ : ∃ t, t = exp (2*real a) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [hT]; exact exp_pos _
  obtain ⟨z, hz⟩ : ∃ z, z = exp (-(2*real a)) := ⟨_, rfl⟩
  have z0 : 0 < z := by rw [hz]; exact exp_pos _
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (17 + 5*2^d)/2^48 := ⟨_, rfl⟩
  rw [← hq] at err q1
  rw [← hT] at err it ⊢
  rw [← hz] at ht it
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
  have τ0 : 0 < τ := by norm_num at ht; linarith
  -- `r*τ` is at least 1.
  have tτ : 1 + t/2^30 ≤ t*τ := by
    calc 1 + t/2^30 = t*(z + 1/2^30) := by rw [mul_add, it]; ring
      _ ≤ _ := by gcongr
  have t1 : 1.2838 ≤ t := by
    have a : t*τ ≤ t*0.7789 := by gcongr
    have b : 0 < t/2^30 := by positivity
    norm_num at a b tτ ⊢; linarith
  have qt : q*t ≤ 1/2^38*t := by gcongr
  have r1 : 1.28379 ≤ r := by norm_num at qt t1 ⊢; linarith [rb.1]
  have rτ : 1 ≤ r*τ := by
    have a1 : (t - 1/2^38*t)*τ ≤ r*τ := by gcongr; linarith [rb.1]
    have a2 : (t - 1/2^38*t)*τ = (1 - 1/2^38)*(t*τ) := by ring
    have a3 : (1 - 1/2^38)*(1 + t/2^30) ≤ (1 - 1/2^38)*(t*τ) := by
      apply mul_le_mul_of_nonneg_left tτ; norm_num
    norm_num at a1 a2 a3 t1 ⊢; linarith
  have rv1 : ((Real32.rv v.hi : ℚ) : ℝ) = real v.hi := real_rv _
  have rv2 : ((Real32.rv v.lo : ℚ) : ℝ) = real v.lo := real_rv _
  have H : real v.hi*P ≤ 1.000001*r ∧ 0.999999*r ≤ real v.hi*P := by
    have := abs_le.mp v3
    rw [hr, ← mul_assoc, ← mul_assoc]
    constructor <;> gcongr <;> norm_num at this v1 ⊢ <;> linarith [this.1, this.2]
  have cast_le {x : ℚ} {y : ℚ} (h : (x:ℝ) ≤ y) : x ≤ y := by exact_mod_cast h
  obtain ⟨qp, N, D, near0, near1, near2⟩ := ratio_near pair k1 k2
    (cast_le (by rw [rv1]; push_cast; norm_num at v1 ⊢; linarith))
    (cast_le (by rw [rv1]; push_cast; norm_num at v2 ⊢; linarith)) hP
    (cast_le (by push_cast; rw [rv1]; norm_num at H r1 ⊢; linarith [H.2]))
  have near0 := cast_within near0
  have near1 := cast_within near1
  have near2 := cast_within near2
  push_cast at near0 near1 near2
  rw [rv1, rv2] at near0 near1
  rw [real_rv, real_rv, rv1] at near2
  have whole : (real v.hi + real v.lo)*(P:ℝ) = r := by rw [hr]; rfl
  rw [whole] at near0 near1
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = realPair (ratio v k) := ⟨_, rfl⟩
  have near2 : |Q*D - N| ≤ (1 + 1/2^19)*(real v.hi*P - 1)/2^44 := by rw [hQ]; exact near2
  obtain ⟨h, hh⟩ : ∃ h, h = real v.hi*(P:ℝ) := ⟨_, rfl⟩
  rw [← hh] at near0 near1 near2 H
  have T0 : 0 < 1 - τ := by norm_num at τ1 ⊢; linarith
  have R1 : 0 < r - 1 := by norm_num at r1; linarith
  have R0 : 0 < r + 1 := by linarith
  -- The numerator.
  obtain ⟨β, hβ⟩ : ∃ β, β = (2.042 - 1.02*τ)/(1 - τ) := ⟨_, rfl⟩
  have eβ : β*(1 - τ) = 2.042 - 1.02*τ := by rw [hβ]; field_simp
  have β0 : 0 ≤ β := by rw [hβ]; apply div_nonneg _ T0.le; norm_num at τ1 ⊢; linarith
  have β6 : β ≤ 6 := by
    rw [hβ, div_le_iff₀ T0]; norm_num at τ1 ⊢; linarith
  have B : 1.02*(2*1.000001*r - 1) ≤ β*(r - 1) := by
    have : 1.02*(2*1.000001*r - 1)*(1 - τ) ≤ β*(r - 1)*(1 - τ) := by
      rw [show β*(r - 1)*(1 - τ) = β*(1 - τ)*(r - 1) by ring, eβ]
      norm_num at r1 rτ ⊢; linarith
    exact le_of_mul_le_mul_right this T0
  have near0 : |N - (r - 1)| ≤ β/2^48*(r - 1) := by
    refine near0.trans ?_
    rw [show β/2^48*(r - 1) = β*(r - 1)/2^48 by ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    norm_num at H B ⊢; linarith [H.1]
  have near1 : |D - (r + 1)| ≤ 2.041/2^48*(r + 1) := by
    refine near1.trans ?_
    rw [show (2.041:ℝ)/2^48*(r + 1) = 2.041*(r + 1)/2^48 by ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    norm_num at H ⊢; linarith [H.1]
  have near2 : |Q*D - N| ≤ 16.001/2^48*(r - 1) := by
    refine near2.trans ?_
    norm_num at H r1 ⊢; linarith [H.1]
  have D0 : (0:ℝ) < D := by
    have := (abs_le.mp near1).1
    norm_num at this; linarith
  have near3 : |Q*D - (r - 1)| ≤ (16.001 + β)/2^48*(r - 1) := by
    rw [show Q*D - (r - 1) = (Q*D - N) + (N - (r - 1)) by ring]
    refine (abs_add_le _ _).trans (le_of_le_of_eq (add_le_add near2 near0) ?_)
    ring
  have part := rel_div near3 near1 R1.le R0 (by positivity) (by norm_num) (by norm_num)
  rw [mul_div_cancel_right₀ _ D0.ne'] at part
  -- The error of the core.
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 2*τ/(1 - τ^2) := ⟨_, rfl⟩
  have K0 : 0 < 1 - τ^2 := by linarith [mul_pos T0 (show 0 < 1 + τ by linarith), show (1 - τ)*(1 + τ) = 1 - τ^2 by ring]
  have eκ : κ*(1 - τ^2) = 2*τ := by rw [hκ]; field_simp
  have κ0 : 0 ≤ κ := by rw [hκ]; exact div_nonneg (by linarith) K0.le
  have κ4 : κ ≤ 4 := by
    have τ2 : τ^2 ≤ 0.7789^2 := by gcongr
    rw [hκ, div_le_iff₀ K0]; norm_num at τ1 τ2 ⊢; linarith
  have tτ1 : 1 ≤ t*τ := le_trans (by linarith [show 0 < t/2^30 by positivity]) tτ
  have bend : 2*t ≤ κ*((t - 1)*(t + 1)) := by
    have : 2*t*(1 - τ^2) ≤ κ*((t - 1)*(t + 1))*(1 - τ^2) := by
      rw [show κ*((t - 1)*(t + 1))*(1 - τ^2) = κ*(1 - τ^2)*(t^2 - 1) by ring, eκ]
      have : (t + τ)*1 ≤ (t + τ)*(t*τ) := by gcongr
      linarith
    exact le_of_mul_le_mul_right this K0
  have pert := perturbed (by norm_num at t1; linarith) near q0 (q1.trans (by norm_num)) bend
  have all := rel_trans part pert (by positivity)
  have G0 : 0 ≤ (t - 1)/(t + 1) := div_nonneg (by norm_num at t1; linarith) (by linarith)
  have qκ : q*κ ≤ 1/2^38*4 := by gcongr
  have qq : q*κ*q ≤ 1/2^38*4*(1/2^38) := by gcongr
  have total : |Q - (t - 1)/(t + 1)| ≤
      ((17 + 5*2^d)*(2*τ/(1 - τ^2)) + (2.042 - 1.02*τ)/(1 - τ) + 18.1)/2^48*((t - 1)/(t + 1)) := by
    refine all.trans ?_
    gcongr
    rw [← hκ, ← hβ, show ((17 + 5*2^d)*κ + β + 18.1)/2^48 = q*κ + (β + 18.1)/2^48 by rw [hq]; ring]
    have e1 : ((16.001 + β)/2^48 + 2.041/2^48)*(1 + 2*(2.041/2^48)) ≤ (β + 18.05)/2^48 := by
      norm_num at β6 ⊢; linarith
    have e2 : q*κ*(1 + 2*q) ≤ q*κ + 0.001/2^48 := by norm_num at qq ⊢; linarith
    have e3 : (β + 18.05)/2^48*(q*κ + 0.001/2^48) ≤ 0.001/2^48 := by
      refine le_trans (b := (6 + 18.05)/2^48*(1/2^38*4 + 0.001/2^48)) ?_ (by norm_num)
      gcongr
    have e4 : 0 ≤ q*κ*(1 + 2*q) := by positivity
    have e5 : ((16.001 + β)/2^48 + 2.041/2^48)*(1 + 2*(2.041/2^48))*(q*κ*(1 + 2*q)) ≤ 0.001/2^48 := by
      refine le_trans ?_ e3; gcongr
    norm_num at e1 e2 e5 ⊢; linarith
  have Q0 : 0 < Q := by
    have F0 : 0 < (r - 1)/(r + 1) := div_pos R1 R0
    have := (abs_le.mp part).1
    have c : ((16.001 + β)/2^48 + 2.041/2^48)*(1 + 2*(2.041/2^48)) ≤ 1/2 := by norm_num at β6 ⊢; linarith
    have : ((16.001 + β)/2^48 + 2.041/2^48)*(1 + 2*(2.041/2^48))*((r - 1)/(r + 1)) ≤ 1/2*((r - 1)/(r + 1)) := by gcongr
    linarith
  rw [hQ] at Q0
  refine ⟨Q, ?_, total⟩
  rw [hQ]
  exact sum_nearest qp.hi qp.lo Q0

/-! Ranges. -/

/-- A bound of `e^-2x` for the inputs of each span. -/
noncomputable def fall (g : ℕ) : ℝ :=
  if g = 26 then 0.7789 else if g = 25 then 0.6068 else if g = 24 then 0.368 else if g = 23 then 0.1354 else if g = 22 then 0.0185 else 0.0004

theorem fall_ok {g : ℕ} {X : ℝ} (g1 : 19 ≤ g) (g2 : g ≤ 26) (h : 2^23/2^g ≤ X) :
    exp (-(2*X)) + 1/2^30 ≤ fall g ∧ fall g ≤ 0.7789 ∧ (g ≤ 25 → fall g ≤ 0.61) := by
  have quarter : (1.284:ℝ) ≤ exp (1/4) := by
    have := sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1/4 by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith
  have half : (1.6487:ℝ) ≤ exp (1/2) := by
    have := sum_le_exp_of_nonneg (show (0:ℝ) ≤ 1/2 by norm_num) 7
    norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith
  have step {n : ℕ} {B c : ℝ} (hn : (n:ℝ)/2 ≤ 2*X) (B0 : 0 < B) (b : B ≤ 1.6487^n) (c1 : 1/B + 1/2^30 ≤ c) :
      exp (-(2*X)) + 1/2^30 ≤ c := by
    have a : (1.6487:ℝ)^n ≤ exp (2*X) := by
      calc (1.6487:ℝ)^n ≤ exp (1/2)^n := by gcongr
        _ = exp ((n:ℝ)/2) := by rw [← exp_natCast_mul]; congr 1; ring
        _ ≤ _ := exp_le_exp.mpr hn
    have : exp (-(2*X)) ≤ 1/B := by
      rw [exp_neg, ← one_div]; exact one_div_le_one_div_of_le B0 (b.trans a)
    linarith
  unfold fall
  split
  · rename_i e; subst e
    refine ⟨?_, by norm_num, by norm_num⟩
    have a : (1.284:ℝ) ≤ exp (2*X) := quarter.trans (exp_le_exp.mpr (by norm_num at h ⊢; linarith))
    have : exp (-(2*X)) ≤ 1/1.284 := by rw [exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) a
    norm_num at this ⊢; linarith
  split
  · rename_i e; subst e
    exact ⟨step (n := 1) (B := 1.6487) (by norm_num at h ⊢; linarith) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
  split
  · rename_i e; subst e
    exact ⟨step (n := 2) (B := 2.718) (by norm_num at h ⊢; linarith) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
  split
  · rename_i e; subst e
    exact ⟨step (n := 4) (B := 7.388) (by norm_num at h ⊢; linarith) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
  split
  · rename_i e; subst e
    exact ⟨step (n := 8) (B := 54.5) (by norm_num at h ⊢; linarith) (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
  · refine ⟨step (n := 16) (B := 2900) ?_ (by norm_num) (by norm_num) (by norm_num), by norm_num, by norm_num⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num))
    have : (2:ℝ)^g ≤ 2^21 := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc ((16:ℕ):ℝ)/2*2^g ≤ ((16:ℕ):ℝ)/2*2^21 := by gcongr
      _ = _ := by norm_num

/-- The bound of `coth x` that belongs to it. -/
noncomputable def coth (g : ℕ) : ℝ := (1 + fall g)/(1 - fall g)

theorem coth_ok {g : ℕ} {X : ℝ} (g1 : 19 ≤ g) (g2 : g ≤ 25) (h : 2^23/2^g ≤ X) :
    1 ≤ coth g ∧ coth g ≤ 5 ∧ exp X + exp (-X) ≤ coth g*(exp X - exp (-X)) := by
  obtain ⟨t, -, τ⟩ := fall_ok g1 (by omega) h
  have τ := τ g2
  have e0 := exp_pos (-(2*X))
  have low : 0 < fall g := by norm_num at t; linarith
  have T : 0 < 1 - fall g := by norm_num at τ ⊢; linarith
  unfold coth
  refine ⟨by rw [le_div_iff₀ T]; linarith, by rw [div_le_iff₀ T]; norm_num at τ ⊢; linarith, ?_⟩
  have e : exp (-X) = exp X*exp (-(2*X)) := by rw [← exp_add]; congr 1; ring
  have x0 := exp_pos X
  rw [e, div_mul_eq_mul_div, le_div_iff₀ T]
  have : exp X*exp (-(2*X)) ≤ exp X*fall g := by gcongr; norm_num at t; linarith
  linarith

/-- The binade of the values between two inputs of the same binade. -/
theorem binade {g : ℕ} {K lo hi s : ℤ} {X : ℝ} (g1 : 17 ≤ g) (hX : X*2^g = s) (l0 : 0 < lo) (h24 : hi ≤ 2^24)
    (h1 : lo ≤ s) (h2 : s < hi) (o1 : tanhKind.sits K g lo = true) (o2 : tanhKind.sits K g (hi-1) = true) :
    2^K*(1 - 1/2^27) ≤ tanh X ∧ tanh X ≤ 2^K*(2*(1 + 1/2^27)) := by
  have G : (0:ℝ) < 2^g := by positivity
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
  exact ⟨(Quot.sits_real means l.1 l.2.1 l.2.2 o1).1.trans (grows X1),
    (grows X2).trans (Quot.sits_real means u.1 u.2.1 u.2.2 o2).2⟩

/-- The error of the computation from `1/8` on. -/
noncomputable def error (g : ℕ) : ℝ := (17 + 5*2^(25-g))*(2*fall g/(1 - fall g^2)) + (2.042 - 1.02*fall g)/(1 - fall g) + 18.1

/-- The room of the spans. -/
theorem rooms {g : ℕ} (g1 : 20 ≤ g) (g2 : g ≤ 25) :
    0.761*(1 + coth g)/2^48 + error g/2^48 ≤ (1:ℝ)/2^32 ∧
    0.761*(1 + coth g)/2^48 + 1.01/2^(if g ≤ 20 then 46 else 52) + error g/2^48 < (0.999*rate g/2^50 : ℝ) := by
  interval_cases g <;> norm_num [coth, error, fall, rate]

theorem rate_low {g : ℕ} (g1 : 27 ≤ g) (g2 : g ≤ 35) : rate g = 16 := by interval_cases g <;> rfl

/-- What a span proves about a computed value. -/
theorem of_span {a y : W} {g : ℕ} {s : ℤ} {V e2 : ℝ} (g1 : 20 ≤ g) (g2 : g ≤ 25) (s1 : 2^23 ≤ s) (s2 : s < last g)
    (e : val a = s*2^(149-g)) (w : wordOf g s = a) (soft : a ∉ hardWords) (o : outcome a = y)
    (hV : |V - tanh (real a)| ≤ e2*tanh (real a))
    (small : 0.761*(1 + coth g)/2^48 + e2 ≤ 1/2^32)
    (room : 0.761*(1 + coth g)/2^48 + 1.01/2^(if g ≤ 20 then 46 else 52) + e2 < 0.999*rate g/2^50)
    (N : Nearest V y) : Nearest (tanh (real a)) y := by
  have s24 : s < 2^24 := by unfold last at s2; split at s2 <;> omega
  obtain ⟨r, mem, rg, lo, hi⟩ := find_span g1 g2 s1 s2
  obtain ⟨swept, points, ok⟩ := all_spans r mem
  have fit := List.all_eq_true.mp spans_fit r mem
  simp only [spanFits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fit
  obtain ⟨⟨⟨r1, rp⟩, l0⟩, h24⟩ := fit
  simp only [Quot.Span.ok, Bool.and_eq_true] at ok
  obtain ⟨⟨sound, o1⟩, o2⟩ := ok
  have hX := word_real (by omega) e
  obtain ⟨X0, X1, X2⟩ := SinhOver.inputs hX s1 s24.le
  obtain ⟨q1, q5, C⟩ := coth_ok (by omega) g2 X1
  subst rg
  obtain ⟨b1, b2⟩ := binade (by omega) hX l0 h24 lo hi o1 o2
  refine Quot.span_nearest means den_ne X0 (SinhOver.below_128 (by omega) X2) hX (by omega) (by rw [rp]; split <;> omega) swept
    points sound lo hi w soft (fun p h => by rw [← o]; exact fast_sound h) (positive X0) b1 b2 (cell_near q1 q5 C) hV
    small ?_ N
  rw [r1, rp]; exact room

/-- What a patch proves about a computed value. -/
theorem of_patch {a y : W} {g : ℕ} {s : ℤ} {V e2 : ℝ} (g1 : 26 ≤ g) (g2 : g ≤ 35) (s1 : 2^23 ≤ s) (s2 : s < 2^24)
    (e : val a = s*2^(149-g)) (w : wordOf g s = a) (soft : a ∉ hardWords) (o : outcome a = y)
    (hV : |V - tanh (real a)| ≤ e2*tanh (real a)) (small : 1/2^60 + e2 ≤ 1/2^32)
    (room : 1/2^60 + 1.01/2^52 + e2 < 0.999*rate g/2^50) (N : Nearest V y) : Nearest (tanh (real a)) y := by
  obtain ⟨r, mem, rg, lo, hi⟩ := find_patch g1 g2 s1 s2
  obtain ⟨swept, points, ok⟩ := all_patches r mem
  have fit := List.all_eq_true.mp patches_fit r mem
  simp only [patchFits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fit
  obtain ⟨⟨⟨r1, rp⟩, l0⟩, h24⟩ := fit
  simp only [Quot.Patch.ok, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨K0, o1⟩, o2⟩ := ok
  have hX := word_real (by omega) e
  obtain ⟨X0, X1, X2⟩ := SinhOver.inputs hX s1 s2.le
  subst rg
  obtain ⟨b1, b2⟩ := binade (by omega) hX l0 h24 lo hi o1 o2
  have X4 : real a ≤ 1/4 := by
    refine X2.trans ?_
    rw [div_le_iff₀ (by positivity)]
    calc (2:ℝ)^24 = 1/4*2^26 := by norm_num
      _ ≤ _ := by gcongr; norm_num
  refine Quot.patch_nearest means (by simp [tanhKind, Mix.series, inverse]) X0 (X4.trans (by norm_num)) hX (by rw [rp]; norm_num) K0 swept
    points lo hi w soft (fun p h => by rw [← o]; exact fast_sound h) (positive X0) b1 b2 (patch_near X0 X4 hX l0.le lo) hV small ?_ N
  rw [r1, rp]; exact room

/-- **Every magnitude with an ordinary result.** -/
theorem ordinary_rounds {a : W} (fa : finite a) (h1 : 0x39800000 ≤ a.toNat) (h2 : a.toNat < 0x41102cb4)
    (soft : a ∉ hardWords) : Nearest (tanh (real a)) (outcome a) := by
  obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := Exp.word_at (x := a) (by omega) (by omega)
  rw [Nat.mod_eq_of_lt (show a.toNat < 2^31 by omega)] at hg hs
  have o : outcome a = if a.toNat < 0x3e000000 then near a else middle a := by
    unfold outcome
    by_cases p : a.toNat < 0x3e000000
    · rw [BitVec.ult, decide_eq_true (by exact p), cond_t, ite_eq_left p]
    · rw [BitVec.ult, decide_eq_false (by exact p), cond_f, ite_eq_right p]
  have hX := word_real (by omega) e
  obtain ⟨X0, X1, X2⟩ := SinhOver.inputs hX (by omega) (by omega)
  have g20 : 20 ≤ g := by omega
  have sl : s < last g := by unfold last; split <;> omega
  have v := val_code a
  rw [Nat.mod_eq_of_lt (by omega)] at v
  have down {n m : ℕ} (hn : n ≤ g) (e : (2:ℝ)^24 = 1/2^m*2^n) : real a ≤ 1/2^m := by
    refine X2.trans ?_
    rw [div_le_iff₀ (by positivity), e]
    gcongr; norm_num
  by_cases n : a.toNat < 0x3e000000
  · rw [ite_eq_left n] at o
    have g27 : 27 ≤ g := by omega
    have eighth : real a ≤ 1/8 := (down (m := 3) g27 (by norm_num)).trans (by norm_num)
    obtain ⟨V, N, hV⟩ := near_value fa
      (by rw [v.1, show 2^137 = value F.n 0x39800000 by decide +kernel]; exact value_le.mpr h1)
      (by rw [v.1, show 2^146 = value F.n 0x3e000000 by decide +kernel]; exact value_le.mpr n.le) X0 eighth
    rw [o]
    have r : rate g = 16 := rate_low g27 (by omega)
    exact of_patch (by omega) (by omega) (by omega) (by omega) e w soft o hV (by norm_num) (by rw [r]; norm_num) N
  rw [ite_eq_right n] at o
  have g26 : g ≤ 26 := by omega
  have lo : 1/8 ≤ real a := by
    refine le_trans ?_ X1
    rw [le_div_iff₀ (by positivity)]
    calc 1/8*(2:ℝ)^g ≤ 1/8*2^26 := by gcongr; norm_num
      _ = _ := by norm_num
  have ra : real a = (value F.n a.toNat : ℝ)/2^149 := by
    unfold real; rw [show val a = ((value F.n a.toNat : ℕ) : ℤ) by have := v.2.1 (by omega); omega, Int.cast_natCast]
  have hi : real a ≤ 9.05 := by
    rw [ra, div_le_iff₀ (by positivity)]
    have : value F.n a.toNat ≤ 9489612*2^129 := by
      rw [show 9489612*2^129 = value F.n 0x4110cccc by decide +kernel]; exact value_le.mpr (by omega)
    have : (value F.n a.toNat : ℝ) ≤ ((9489612*2^129 : ℕ) : ℝ) := by exact_mod_cast this
    refine this.trans ?_
    push_cast; norm_num
  obtain ⟨t, τ, -⟩ := fall_ok (by omega) g26 X1
  obtain ⟨V, N, hV⟩ := middle_value fa (d := 25-g) (by omega) (by
    rw [e, Int.natAbs_mul, Int.natAbs_pow]
    calc s.natAbs*2^(149-g) ≤ 2^24*2^(149-g) := by gcongr
      _ = 2^(173-g) := by rw [← pow_add]; congr 1; omega
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)) lo hi t τ
  rw [o]
  by_cases c : g = 26
  · subst c
    exact of_patch le_rfl (by norm_num) (by omega) (by omega) e w soft o hV (by norm_num [fall]) (by norm_num [fall, rate]) N
  · obtain ⟨r1, r2⟩ := rooms g20 (show g ≤ 25 by omega)
    exact of_span g20 (by omega) (by omega) sl e w soft o hV r1 r2 N

/-- `0 < |x| < 2^-12`: the result is the input. -/
theorem tiny_rounds {x : W} (n0 : x.toNat % 2^31 ≠ 0) (h : x.toNat % 2^31 < 0x39800000) :
    Rounds (tanh (real x)) x := by
  have c := (val_code x).1
  have T : (0:ℝ) < 2^149 := by positivity
  have code : |real x| = ((val x).natAbs : ℝ)/2^149 := by
    unfold real; rw [abs_div, abs_of_pos T, Nat.cast_natAbs, Int.cast_abs]
  have up : (val x).natAbs < 2^137 := by
    rw [c, show 2^137 = value F.n 0x39800000 by decide +kernel]
    by_contra m
    have := value_le.mp (not_lt.mp m); omega
  have dn : 0 < (val x).natAbs := by
    rw [c]
    by_contra m
    have : x.toNat % 2^31 ≤ 0 := value_le.mp (by rw [show value F.n 0 = 0 by decide +kernel]; omega)
    omega
  have x1 : |real x| < 1/2^12 := by
    rw [code, div_lt_iff₀ T]
    have : ((val x).natAbs : ℝ) < ((2^137 : ℕ) : ℝ) := by exact_mod_cast up
    refine this.trans_le ?_
    norm_num
  have x0 : 0 < |real x| := by
    rw [code]; have : (0:ℝ) < (val x).natAbs := by exact_mod_cast dn
    positivity
  refine rounds_self (by omega) (by omega) ?_
  have odd : |tanh (real x) - real x| = abs (tanh |real x| - |real x|) := by
    rcases abs_choice (real x) with e | e
    · rw [e]
    · rw [e, tanh_neg, ← abs_neg (tanh (real x) - real x)]; congr 1; ring
  rw [odd]
  have a1 := below x0.le
  have a2 := above x0 (x1.le.trans (by norm_num))
  generalize |real x| = X at *
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  have sq : X*X ≤ 1/2^12*(1/2^12) := by gcongr
  have : X*(X*X/3) ≤ X*(1/2^12*(1/2^12)/3) := by gcongr
  have pos : X*(1/2^12*(1/2^12)/3) < X/2^25 := by
    rw [div_eq_mul_inv X]; gcongr; norm_num
  linarith

/-- `x ≥ 9.0109`: the result is 1. The bound is sharp. -/
theorem high_rounds {a : W} (h : 0x41102cb4 ≤ a.toNat) (h' : a.toNat < 2^31) :
    Nearest (tanh (real a)) 0x3f800000#32 := by
  have T : (0:ℝ) < 2^149 := by positivity
  have v : 0x902cb4*2^129 ≤ val a := by
    have c := (val_code a).1
    have d := (val_code a).2.1 h'
    have : value F.n 0x41102cb4 ≤ value F.n (a.toNat % 2^31) := value_le.mpr (by omega)
    rw [show value F.n 0x41102cb4 = 0x902cb4*2^129 by decide +kernel, ← c] at this
    omega
  have X : (0x902cb4/2^20 : ℝ) ≤ real a := by
    unfold real
    rw [le_div_iff₀ T]
    have : ((0x902cb4*2^129 : ℤ) : ℝ) ≤ (val a : ℝ) := by exact_mod_cast v
    refine le_trans (le_of_eq ?_) this
    push_cast; norm_num
  have l := abs_le.mp ln2_near
  have n : 26*(ln2 + 1/2^99) ≤ 2*(0x902cb4/2^20) := by unfold ln2; norm_num
  have e : (2:ℝ)^26 ≤ exp (2*real a) := by
    have p : (2:ℝ)^26 = exp (log 2*(26:ℕ)) := by rw [exp_mul, exp_log (by norm_num), rpow_natCast]
    rw [p]
    exact exp_le_exp.mpr (by push_cast; linarith [l.2])
  rw [of_square]
  have p := exp_pos (2*real a)
  generalize exp (2*real a) = t at *
  refine nearest_one ?_ ?_
  · rw [lt_div_iff₀ (by linarith)]; norm_num at e ⊢; linarith
  · rw [div_lt_iff₀ (by linarith)]; norm_num at e ⊢; linarith

/-- The inputs of the table. -/
theorem hard_rounds {a : W} (h : a ∈ hardWords) : Nearest (tanh (real a)) (as_if_tanhf_cr a) ∧
    as_if_tanhf_cr (0x80000000#32 ||| a) = 0x80000000#32 ||| as_if_tanhf_cr a := by
  have ok := List.all_eq_true.mp entries_ok a h
  rw [Bool.and_eq_true, beq_iff_eq] at ok
  refine ⟨?_, ok.2⟩
  have ok := ok.1
  unfold hardOk at ok
  extract_lets g s at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨e, g17, hg⟩, b⟩ := ok
  have hX := word_real hg e
  obtain ⟨X0, -, X2⟩ := SinhOver.inputs hX (by omega) (by omega)
  exact AsIfReal.Quot.nearest_of_right means X0 hX (SinhOver.below_128 g17 X2) b

end AsIfReal.Tanhf

namespace AsIfReal
open AsIf AsIf.Hyp AsIf.Tanhf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Hyp AsIfReal.Tanhf

set_option maxRecDepth 10000
set_option exponentiation.threshold 600
set_option linter.constructorNameAsVariable false

/-- **`as_if_tanhf_cr` is correctly rounded.** For every finite input other than a zero, subnormals
included, the result is the binary32 number nearest to `tanh x`, ties to even, with the sign of the
exact value. A zero gives itself, with its sign. -/
theorem tanhf_correct {x : BitVec 32} (fx : finite x) :
    (real x = 0 ∧ as_if_tanhf_cr x = x) ∨ Rounds (tanh (real x)) (as_if_tanhf_cr x) := by
  have f := Exp.fields fx
  by_cases z : x.toNat % 2^31 = 0
  · left; refine ⟨?_, of_tiny (by omega)⟩
    have c := (val_code x).1
    rw [z, show value F.n 0 = 0 by decide +kernel, Int.natAbs_eq_zero] at c
    unfold real; rw [c]; simp
  right
  by_cases tiny : x.toNat % 2^31 < 0x39800000
  · rw [of_tiny tiny]; exact tiny_rounds z tiny
  have fa := mag_finite fx
  have ra := mag_real x
  have ma : (x &&& 0x7fffffff#32).toNat = x.toNat % 2^31 := mag_eq x
  have pos : 0 < tanh |real x| := by
    have c := (val_code x).1
    have : 0 < (val x).natAbs := by
      rw [c]
      by_contra m
      have : x.toNat % 2^31 ≤ 0 := value_le.mp (by rw [show value F.n 0 = 0 by decide +kernel]; omega)
      omega
    have : real x ≠ 0 := by
      unfold real
      have : (val x : ℝ) ≠ 0 := by exact_mod_cast (show val x ≠ 0 by omega)
      exact div_ne_zero this (by positivity)
    exact positive (abs_pos.mpr this)
  by_cases high : 0x41102cb4 ≤ x.toNat % 2^31
  · rw [of_high high (by omega)]
    exact signed_rounds tanh_neg pos (by rw [← ra]; exact high_rounds (by omega) (by omega))
  by_cases hard : (x &&& 0x7fffffff#32) ∈ hardWords
  · obtain ⟨N, S⟩ := hard_rounds hard
    have e : as_if_tanhf_cr x = (x &&& 0x80000000#32) ||| as_if_tanhf_cr (x &&& 0x7fffffff#32) := by
      have se := sign_eq x
      have lt := x.isLt
      by_cases s : x.toNat < 2^31
      · have a : x &&& 0x7fffffff#32 = x := BitVec.eq_of_toNat_eq (by omega)
        have b : x &&& 0x80000000#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [se]; change _ = 0; omega)
        rw [a, b, BitVec.zero_or]
      · have b : x &&& 0x80000000#32 = 0x80000000#32 :=
          BitVec.eq_of_toNat_eq (by rw [se]; change _ = 2^31; omega)
        have a : x = 0x80000000#32 ||| (x &&& 0x7fffffff#32) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_or, ma, show (0x80000000#32).toNat = 2^31*1 from rfl,
            ← Nat.two_pow_add_eq_or_of_lt (by omega)]
          omega
        rw [b, ← S, ← a]
    rw [e]
    exact signed_rounds tanh_neg pos (by rw [← ra]; exact N)
  · rw [AsIf.Tanhf.ordinary (by omega) (by omega) hard]
    exact signed_rounds tanh_neg pos (by rw [← ra]; exact ordinary_rounds fa (by omega) (by omega) hard)

/-- The remaining inputs: an infinity gives 1 with its sign, and a NaN gives a NaN. -/
theorem tanhf_special : as_if_tanhf_cr 0x7f800000#32 = 0x3f800000#32 ∧
    as_if_tanhf_cr 0xff800000#32 = 0xbf800000#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_tanhf_cr x).toNat % 2^31 := by
  refine ⟨of_high (by decide) (by decide), of_high (by decide) (by decide), fun x h => ?_⟩
  rw [AsIf.Tanhf.of_nan h]
  change 0x7f800000 < (add x x).toNat % 2^31
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  unfold add
  rw [nan]
  decide +kernel

end AsIfReal
