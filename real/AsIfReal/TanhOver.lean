import AsIfReal.Tanhf
import AsIf.MathCore.TanhOverNear
import AsIf.MathCore.TanhOverFar
import AsIf.MathCore.TanhOverTop
import AsIf.MathCore.TanhOverBranch
import AsIf.MathCore.TanhOverTable
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Convex.Deriv

/-! **The C function `as_if_tanh_over_xf_cr` rounds `tanh x/x` correctly for every binary32 input.** -/

namespace AsIfReal

/-- `tanh x/x`, with its limit 1 at 0. -/
noncomputable def tanhc (x : ℝ) : ℝ := if x = 0 then 1 else Real.tanh x/x

end AsIfReal

namespace AsIfReal.TanhOver
open AsIf AsIf.Hyp AsIf.Quot AsIf.TanhOver AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Hyp AsIfReal.Quot
open AsIf.SigmoidDeriv (under under_near)
open AsIfReal.Tanhf (head tanh_head above fall fall_ok coth_ok)
open AsIfReal.SigmoidDeriv (bell bell_anti rel_trans rel_div slope_bound core_down)
open AsIf.Exp (LN taylor wordOf gapOf)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600
set_option linter.constructorNameAsVariable false

/-! The function. -/

theorem tanhc_zero : tanhc 0 = 1 := by unfold tanhc; rw [ite_eq_left rfl]

theorem of_ne {x : ℝ} (h : x ≠ 0) : tanhc x = tanh x/x := by unfold tanhc; rw [ite_eq_right h]

/-- The definition is the slope of `tanh` at 0, with the derivative in the place of `0/0`. It is continuous. -/
theorem tanhc_slope : tanhc = dslope Real.tanh 0 := by
  funext x
  by_cases h : x = 0
  · rw [h, tanhc_zero, dslope_same, TanhDeriv.deriv_eq]
    unfold bell; norm_num
  · rw [of_ne h, dslope_of_ne _ h, slope_def_field, tanh_zero, _root_.sub_zero, _root_.sub_zero]

/-- `tanh x/x` times `cosh x` is `sinh x/x`, also at 0. -/
theorem tanhc_cosh (x : ℝ) : tanhc x*cosh x = sinhc x := by
  by_cases h : x = 0
  · rw [h, tanhc_zero, cosh_zero, SinhOver.sinhc_zero, one_mul]
  · have c := (cosh_pos x).ne'
    unfold sinhc
    rw [of_ne h, ite_eq_right h, tanh_eq_sinh_div_cosh]; field_simp

theorem tanhc_abs (x : ℝ) : tanhc |x| = tanhc x := by
  rcases abs_choice x with h | h
  · rw [h]
  · rw [h]
    by_cases z : x = 0
    · rw [z]; simp
    · rw [of_ne (by simpa using z), of_ne z, tanh_neg, neg_div_neg_eq]

/-- With exponentials. -/
theorem of_exp {x : ℝ} (h : 0 < x) : tanhc x = (exp x - exp (-x))/(exp x + exp (-x))/x := by
  have a := exp_pos x
  have b := exp_pos (-x)
  rw [of_ne h.ne', tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq]; field_simp

/-- With `e^-2x`. -/
theorem of_fall {x : ℝ} (h : 0 < x) : tanhc x = (1 - exp (-(2*x)))/(1 + exp (-(2*x)))/x := by
  have b := exp_pos (-x)
  have e : exp (-(2*x)) = exp (-x)*exp (-x) := by rw [← exp_add]; congr 1; ring
  have i := inverse_exp x
  have a := exp_pos x
  rw [of_exp h, e]
  congr 1
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (2*exp (-x))*i

theorem tanhc_pos (x : ℝ) : 0 < tanhc x := by
  by_cases h : x = 0
  · rw [h, tanhc_zero]; norm_num
  · rw [← tanhc_abs]
    have p := abs_pos.mpr h
    have f : exp (-(2*|x|)) < 1 := exp_lt_one_iff.mpr (by linarith)
    have g := exp_pos (-(2*|x|))
    rw [of_fall p]
    exact div_pos (div_pos (by linarith) (by linarith)) p

theorem le_one {x : ℝ} (h : 0 ≤ x) : tanhc x ≤ 1 := by
  rcases h.eq_or_lt with z | p
  · rw [← z, tanhc_zero]
  · have g := exp_pos (-(2*x))
    have s := slope_bound (show 0 ≤ 2*x by linarith)
    rw [of_fall p, div_le_one p, div_le_iff₀ (by linarith)]
    linarith

/-- `tanh` is concave from 0 on. -/
theorem concave : ConcaveOn ℝ (Set.Ici 0) Real.tanh := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
    (fun x _ => (TanhDeriv.tanh_has x).continuousAt.continuousWithinAt)
    (fun x _ => (TanhDeriv.tanh_has x).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Ici]
  intro x hx y hy h
  rw [TanhDeriv.deriv_eq, TanhDeriv.deriv_eq]
  have x0 : 0 < x := hx
  have := bell_anti (show 0 ≤ 2*x by linarith) (show 2*x ≤ 2*y by linarith)
  linarith

theorem tanhc_anti {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) : tanhc y ≤ tanhc x := by
  rcases h0.eq_or_lt with z | p
  · rw [← z, tanhc_zero]; exact le_one (h0.trans h)
  · have q : 0 < y := lt_of_lt_of_le p h
    have r : x/y ≤ 1 := (div_le_one q).mpr h
    have c := concave.2 (show (0:ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl) (show y ∈ Set.Ici 0 from q.le)
      (show 0 ≤ 1 - x/y by linarith) (show 0 ≤ x/y by positivity) (by ring)
    simp only [smul_eq_mul, tanh_zero, mul_zero, zero_add] at c
    rw [div_mul_cancel₀ x q.ne'] at c
    rw [of_ne q.ne', of_ne p.ne', div_le_div_iff₀ q p]
    calc tanh y*x = x/y*tanh y*y := by field_simp
      _ ≤ tanh x*y := by gcongr

theorem means : Means tanhOver tanhc := by
  intro g s X X0 hX m w
  have G0 : (0:ℝ) < 2^g := by positivity
  have W0 : (0:ℝ) < 2^w := by positivity
  have p := exp_pos X
  have n := exp_pos (-X)
  have e : mixAt (tanhOver.mix g s m w) X = 2^w*2^g*X*(exp X + exp (-X))*(tanhc X - m/2^w) := by
    rw [of_exp X0]
    show ((((2^(w+g) : ℕ) : ℤ) - m*s : ℤ) : ℝ)*exp X + ((-(((2^(w+g) : ℕ) : ℤ) + m*s) : ℤ) : ℝ)*exp (-X) +
      ((0:ℤ) : ℝ) = _
    push_cast
    rw [← hX, pow_add]; field_simp; ring
  rw [e]
  have k : 0 < 2^w*2^g*X*(exp X + exp (-X)) := by positivity
  constructor
  · intro h; linarith [pos_of_mul_pos_right h k.le]
  · intro h
    by_contra n
    linarith [mul_nonneg k.le (show 0 ≤ tanhc X - m/2^w by linarith)]

theorem den_ne (c : ℤ) : tanhOver.den c ≠ [] := by
  show AsIf.Quot.times _ (AsIf.Quot.plus c) ≠ []; exact List.cons_ne_nil _ _

/-! The polynomials. -/

/-- **A cell.** `q` bounds `coth X`. -/
theorem cell_near {X q : ℝ} (X0 : 0 < X) (hq : 1 ≤ q) (q5 : q ≤ 5)
    (C : exp X + exp (-X) ≤ q*(exp X - exp (-X))) : Cellwise tanhOver tanhc X (0.761*(1 + q)/2^48) := by
  intro c Y c0 inside hY near whole
  obtain ⟨M1, W1, e1⟩ := sums_near c0 inside hY near
  have s1 := exp_inside inside
  have T : (0:ℝ) < 2^548 := by positivity
  have den : ((Poly.eval (tanhOver.den c) Y : ℤ) : ℝ) = X*2^80*((Poly.eval (AsIf.Quot.plus c) Y : ℤ) : ℝ) := by
    have : Poly.eval (tanhOver.den c) Y = ((2*c+1)*LN + Y)*Poly.eval (AsIf.Quot.plus c) Y := eval_times _ _ _
    rw [this, Int.cast_mul, ← whole]; field_simp
  have num : tanhOver.num c = AsIf.Quot.minus c := rfl
  have up : tanhOver.up c = 80 := rfl
  have root : tanhOver.root c = 2^100 := rfl
  have fl : tanhOver.floor c = 2^546 := rfl
  rw [num, up, root, den, fl, of_exp X0]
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
  · have : (0:ℝ) < ((Poly.eval (tanhOver.den c) Y : ℤ) : ℝ) := by rw [den, hD]; positivity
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
    have shape : (2:ℝ)^(80:ℤ)*(((2^100 : ℕ) : ℝ)/2^100*(M*2^548/(X*2^80*(W*2^548)))) - S/P/X = (M/W - E*S/(E*P))/X := by
      rw [show (2:ℝ)^(80:ℤ) = 2^80 by norm_cast]
      rw [show ((2^100 : ℕ) : ℝ)/2^100 = 1 by norm_num, one_mul]
      generalize (2:ℝ)^548 = t at *
      field_simp
    have r := rel_div M2 W1 (by positivity) EP0 (by positivity) (by norm_num) (by norm_num)
    rw [shape, abs_div, abs_of_pos X0, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right (r.trans ?_) X0.le
    rw [show E*S/(E*P) = S/P by field_simp]
    have F0 : 0 ≤ S/P := by positivity
    gcongr
    norm_num; linarith

/-- **The polynomials near 0.** -/
theorem patch_near {g : ℕ} {lo s : ℤ} {X : ℝ} (X0 : 0 < X) (X4 : X ≤ 1/4) (hX : X*2^g = s) :
    Patchwise tanhOver tanhc g lo s X (1/2^60) := by
  have n := AsIfReal.Quot.series_near (m := ⟨1, -1, 0⟩) (g := g) (s := s) (by rwa [abs_of_pos X0]) hX
  have d := AsIfReal.Quot.series_near (m := ⟨1, 1, 0⟩) (g := g) (s := s) (by rwa [abs_of_pos X0]) hX
  rw [abs_of_pos X0] at n d
  have G0 : (0:ℝ) < 2^g := by positivity
  have T0 : (0:ℝ) < 2^(100 + 14*g) := by positivity
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ((Poly.eval (tanhOver.pnum g) s : ℤ) : ℝ) := ⟨_, rfl⟩
  have head : X*N = ((Poly.eval (Mix.series ⟨1, -1, 0⟩ g 0 inverse) s : ℤ) : ℝ) := by
    have a : Poly.eval (tanhOver.pnum g) s = Poly.eval (Mix.series ⟨1, -1, 0⟩ g 0 inverse).tail s*((2^g : ℕ) : ℤ) :=
      eval_scale _ _ _
    have b : Poly.eval (Mix.series ⟨1, -1, 0⟩ g 0 inverse) s = s*Poly.eval (Mix.series ⟨1, -1, 0⟩ g 0 inverse).tail s := by
      show (Mix.sign ⟨1, -1, 0⟩ 0*_ + s*Poly.eval (Mix.series ⟨1, -1, 0⟩ g 0 inverse).tail s : ℤ) = _
      rw [show Mix.sign ⟨1, -1, 0⟩ 0 = 0 from rfl, zero_mul, zero_add]
    rw [hN, a, b]; push_cast; rw [← hX]; ring
  have den : tanhOver.pden g = Mix.series ⟨1, 1, 0⟩ g 0 inverse := rfl
  rw [← head] at n
  unfold Patchwise
  rw [den]
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = N/2^(100 + 14*g) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ((Poly.eval (Mix.series ⟨1, 1, 0⟩ g 0 inverse) s : ℤ) : ℝ)/2^(100 + 14*g) := ⟨_, rfl⟩
  have eN : N = A*2^(100 + 14*g) := by rw [hA]; field_simp
  have eD : ((Poly.eval (Mix.series ⟨1, 1, 0⟩ g 0 inverse) s : ℤ) : ℝ) = B*2^(100 + 14*g) := by rw [hB]; field_simp
  rw [mul_div_assoc, ← hA] at n
  rw [← hB] at d
  have x := exp_pos X
  have y := exp_pos (-X)
  have m1 : mixAt ⟨1, -1, 0⟩ X = exp X - exp (-X) := by unfold mixAt; push_cast; ring
  have m2 : mixAt ⟨1, 1, 0⟩ X = exp X + exp (-X) := by unfold mixAt; push_cast; ring
  rw [m1] at n
  rw [m2] at d
  norm_num at n d
  have S2 : 2*X ≤ exp X - exp (-X) := by
    have := SinhOver.one_le X0.le
    rwa [SinhOver.of_exp X0, le_div_iff₀ (by linarith), one_mul] at this
  have P2 : 2 ≤ exp X + exp (-X) := by linarith [add_one_le_exp X, add_one_le_exp (-X)]
  rw [of_exp X0]
  generalize exp X - exp (-X) = S at *
  generalize exp X + exp (-X) = P at *
  have Pp : 0 < P := by linarith
  have x2 : X^2 ≤ (1/4)^2 := by gcongr
  have n' : |X*A - S| ≤ 1/2^64*S := by
    refine n.trans ?_
    have a : X^2*X ≤ (1/4)^2*X := by gcongr
    norm_num at a ⊢; linarith
  have d' : |B - P| ≤ 1/2^64*P := by
    refine d.trans ?_
    have a : X^2*X ≤ (1/4)^2*(1/4) := by gcongr
    norm_num at a ⊢; linarith
  have r := rel_div n' d' (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have B0 : 0 < B := by have := (abs_le.mp d').1; norm_num at this; linarith
  have A1 : 1 ≤ A := by
    have a := (abs_le.mp n').1
    by_contra l
    have b : X*A ≤ X := mul_le_of_le_one_right X0.le (not_le.mp l).le
    norm_num at a; linarith
  refine ⟨?_, ?_, ?_⟩
  · have : (0:ℝ) < ((Poly.eval (Mix.series ⟨1, 1, 0⟩ g 0 inverse) s : ℤ) : ℝ) := by rw [eD]; positivity
    exact_mod_cast this
  · show ((2^(100 + 14*g) : ℕ) : ℤ) ≤ _
    have : (((2^(100 + 14*g) : ℕ) : ℤ) : ℝ) ≤ ((Poly.eval (tanhOver.pnum g) s : ℤ) : ℝ) := by
      rw [← hN, eN]; push_cast
      exact le_mul_of_one_le_left T0.le A1
    exact_mod_cast this
  · rw [eD, ← hN, eN, show A*2^(100 + 14*g)/(B*2^(100 + 14*g)) - S/P/X = (X*A/B - S/P)/X by field_simp, abs_div,
      abs_of_pos X0, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right (r.trans ?_) X0.le
    have : 0 ≤ S/P := div_nonneg (by linarith) (by linarith)
    gcongr; norm_num

/-! The computed values. -/

theorem head_code {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1/16) : |poly AsIf.TanhOver.coeffs (-y) - head y| ≤ 1/2^90 := by
  have p (n : ℕ) : 0 ≤ y^n ∧ y^n ≤ 1 := ⟨by positivity, pow_le_one₀ h0 (by linarith)⟩
  have p2 := p 2
  have p3 := p 3
  have p4 := p 4
  have p5 := p 5
  have p6 := p 6
  have p7 := p 7
  have e : poly AsIf.TanhOver.coeffs (-y) - head y = (422550200076076467165567735125/2^100 - 1/3)*(-y) +
      (169020080030430586866227094050/2^100 - 2/15)*y^2 + (68412889536126666112520490449/2^100 - 17/315)*(-y^3) +
      (27722870269541524829910264103/2^100 - 62/2835)*y^4 + (11235485839444688362151315247/2^100 - 1382/155925)*(-y^5) +
      (4553563261657756736480636206/2^100 - 21844/6081075)*y^6 +
      (1845489334578500044372462970/2^100 - 929569/638512875)*(-y^7) := by
    unfold head
    simp only [AsIf.TanhOver.coeffs, poly]
    push_cast; ring
  rw [e, abs_le]
  norm_num
  constructor <;> linarith [p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2, p6.1, p6.2, p7.1, p7.2]

/-- The terms that are left out. The first one is `0.00059*y^8`. -/
theorem head_near {x : ℝ} (x0 : 0 < x) (x4 : x ≤ 1/4) : |head (x*x) - tanhc x| ≤ 0.000595*(x*x)^8 := by
  have h := tanh_head x0 x4
  rw [of_ne x0.ne', show head (x*x) - tanh x/x = (x*head (x*x) - tanh x)/x by field_simp, abs_div, abs_of_pos x0,
    div_le_iff₀ x0]
  linarith

/-- From below, near 0. -/
theorem one_sub {x : ℝ} (x0 : 0 < x) (x4 : x ≤ 1/4) : 1 - x*x/3 ≤ tanhc x := by
  rw [of_ne x0.ne', le_div_iff₀ x0, mul_comm]; exact above x0 x4

/-- From the error of the polynomial to that of the function. -/
theorem near_total {a : W} {d : ℚ} (pos : 0 < real a) (quarter : real a ≤ 1/4)
    (near : Model.Within (Real32.rv (series (asif_df_2prod a a)).hi + Real32.rv (series (asif_df_2prod a a)).lo -
      Exp2.series AsIf.TanhOver.coeffs (-(Real32.rv a*Real32.rv a))) d) :
    |realPair (series (asif_df_2prod a a)) - tanhc (real a)| ≤ d + 0.0001/2^48 + 0.000595*(real a*real a)^8 := by
  have ra : ((Real32.rv a : ℚ) : ℝ) = real a := real_rv a
  have near := cast_within near
  push_cast at near
  rw [real_rv, real_rv, poly_cast] at near
  push_cast at near
  rw [ra] at near
  have y0 : 0 ≤ real a*real a := by positivity
  have y1 : real a*real a ≤ 1/16 := by nlinarith
  have a1 := abs_le.mp near
  have a2 := abs_le.mp (head_near pos quarter)
  have a3 := abs_le.mp (head_code y0 y1)
  unfold realPair
  norm_num at a1 a2 a3 ⊢
  rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-- The computed value for `2^-13 ≤ x ≤ 1/4`. -/
theorem near_value {a : W} (fa : finite a) (lo : 2^136 ≤ (val a).natAbs) (hi : (val a).natAbs ≤ 2^147)
    (pos : 0 < real a) (quarter : real a ≤ 1/4) :
    ∃ V : ℝ, Nearest V (near a) ∧ |V - tanhc (real a)| ≤ 71.8/2^48*tanhc (real a) ∧
      ((val a).natAbs ≤ 2^146 → real a ≤ 1/8 → |V - tanhc (real a)| ≤ 3.2/2^48*tanhc (real a)) := by
  obtain ⟨pair, near⟩ := near_pair fa lo hi
  have total := near_total pos quarter near
  have y1 : real a*real a ≤ 1/16 := by nlinarith
  have F1 := one_sub pos quarter
  have wide : 0.000595*(real a*real a)^8 ≤ 38.995/2^48 := by
    calc 0.000595*(real a*real a)^8 ≤ 0.000595*(1/16)^8 := by gcongr
      _ ≤ _ := by norm_num
  have F2 : 0.979 ≤ tanhc (real a) := by linarith
  have total' : |realPair (series (asif_df_2prod a a)) - tanhc (real a)| ≤ 70.25/2^48 := by
    push_cast at total
    norm_num [-abs_nonneg] at total wide ⊢; linarith
  have V0 : 0 < realPair (series (asif_df_2prod a a)) := by
    have := (abs_le.mp total').1
    norm_num at this ⊢; linarith
  refine ⟨_, sum_nearest pair.hi pair.lo V0, total'.trans ?_, fun hi' small => ?_⟩
  · calc (70.25:ℝ)/2^48 ≤ 71.8/2^48*0.979 := by norm_num
      _ ≤ _ := by gcongr
  · have total := near_total pos quarter (near_small fa lo hi')
    have y2 : real a*real a ≤ 1/64 := by nlinarith
    have F3 : 0.9947 ≤ tanhc (real a) := by linarith
    have thin : 0.000595*(real a*real a)^8 ≤ 0.0006/2^48 := by
      calc 0.000595*(real a*real a)^8 ≤ 0.000595*(1/64)^8 := by gcongr
        _ ≤ _ := by norm_num
    refine le_trans ?_ (show 3.2/2^48*0.9947 ≤ 3.2/2^48*tanhc (real a) by gcongr)
    push_cast at total
    norm_num [-abs_nonneg] at total thin ⊢; linarith

/-- The error of `e^-2x` in `(1-t)/(1+t)`. `κ` bounds `2t/(1-t^2)`. -/
theorem perturbed {t r q κ : ℝ} (t0 : 0 < t) (t1 : t < 1) (h : |r - t| ≤ q*t) (q0 : 0 ≤ q) (q1 : q ≤ 1/2)
    (hκ : 2*t ≤ κ*((1 - t)*(1 + t))) :
    |(1 - r)/(1 + r) - (1 - t)/(1 + t)| ≤ q*κ*(1 + 2*q)*((1 - t)/(1 + t)) := by
  have b := abs_le.mp h
  have T : 0 < 1 + t := by linarith
  have U : 0 < 1 - t := by linarith
  have low : (1 - q)*(1 + t) ≤ 1 + r := by nlinarith [b.1]
  have R : 0 < 1 + r := lt_of_lt_of_le (mul_pos (by linarith) T) low
  have κ0 : 0 ≤ κ := by
    by_contra n
    linarith [mul_neg_of_neg_of_pos (not_le.mp n) (mul_pos U T)]
  have e : (1 - r)/(1 + r) - (1 - t)/(1 + t) = -(2*(r - t))/((1 + r)*(1 + t)) := by field_simp; ring
  rw [e, abs_div, abs_neg, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num), abs_of_pos (mul_pos R T), ← mul_div_assoc,
    div_le_div_iff₀ (mul_pos R T) T]
  have up : 1 + t ≤ (1 + 2*q)*(1 + r) := by
    calc 1 + t ≤ (1 + 2*q)*((1 - q)*(1 + t)) := by nlinarith [mul_nonneg q0 (show 0 ≤ 1 - 2*q by linarith)]
      _ ≤ _ := by gcongr
  calc 2*|r - t| * (1 + t) ≤ 2*(q*t)*(1 + t) := by gcongr
    _ = q*(2*t)*(1 + t) := by ring
    _ ≤ q*(κ*((1 - t)*(1 + t)))*((1 + 2*q)*(1 + r)) := by gcongr
    _ = _ := by ring

/-- The exact argument `-2a` of the core. -/
theorem minus_two {a : W} (fa : finite a) {g : ℕ} {s : ℤ} (hg : g ≤ 60) (e : val a = s*2^(149-g)) (s2 : s.natAbs ≤ 2^24) :
    finite (fmul (fneg 0x40000000#32) a) ∧ val (fmul (fneg 0x40000000#32) a) = -(2*val a) := by
  have two : finite (fneg 0x40000000#32) ∧ val (fneg 0x40000000#32) = -(2*2^149) :=
    ⟨by unfold finite; decide, by decide +kernel⟩
  refine mul_exact two.1 fa (by rw [two.2]; ring) (fits_of s.natAbs (150-g) ?_ s2 (by omega))
  rw [Int.natAbs_neg, Int.natAbs_mul, e, Int.natAbs_mul, Int.natAbs_pow, show 150 - g = (149-g) + 1 by omega, pow_succ]
  norm_num; ring

set_option maxHeartbeats 1000000 in
/-- **The computed value for `1/4 < a ≤ 20`.** `τ` bounds `e^-2a`. -/
theorem middle_value {a : W} (fa : finite a) {g : ℕ} {s : ℤ} (hg : g ≤ 60) (e : val a = s*2^(149-g))
    (s2 : s.natAbs ≤ 2^24) {d : ℕ} (he : d ≤ 7) (gd : 25 ≤ g + d)
    (lo : 1/4 ≤ real a) (hi : real a ≤ 20) {τ : ℝ} (ht : exp (-(2*real a)) + 1/2^30 ≤ τ) (τ1 : τ ≤ 0.61) :
    ∃ V : ℝ, Nearest V (middle a) ∧ |V - tanhc (real a)| ≤
      ((17 + 5*2^d)*(2*τ/(1 - τ^2)) + (1.021 + 2.041*τ)/(1 - τ) + 20.1)/2^48*tanhc (real a) := by
  obtain ⟨fn, vn⟩ := minus_two fa hg e s2
  have rn : real (fmul (fneg 0x40000000#32) a) = -(2*real a) := by unfold real; rw [vn]; push_cast; ring
  have C := computed fn he (by
    rw [vn, Int.natAbs_neg, Int.natAbs_mul, e, Int.natAbs_mul, Int.natAbs_pow]
    calc 2*(s.natAbs*2^(149-g)) ≤ 2*(2^24*2^(149-g)) := by gcongr
      _ = 2^(174-g) := by rw [← pow_add, ← pow_succ']; congr 1; omega
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [rn] at C
  unfold middle core
  generalize asif_exp_df_scaled ⟨fmul (fneg 0x40000000#32) a, 0#32⟩ = r at *
  obtain ⟨v, k⟩ := r
  dsimp only at *
  obtain ⟨v1, v2, v3, v4⟩ := core_words C
  have q1 := tiny_error he
  obtain ⟨pair, small, -, err, low, high⟩ := C
  obtain ⟨k1, k2⟩ := core_down (show 0 ≤ 2*real a by linarith) (by linarith) low high
  -- `P = 2^k` as a rational number.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = -k.toInt := ⟨(-k.toInt).toNat, by omega⟩
  have en : (-k.toInt).toNat = n := by omega
  obtain ⟨P, hP⟩ : ∃ P : ℚ, P = 1/2^n := ⟨_, rfl⟩
  have cP : (P:ℝ) = (2:ℝ)^k.toInt := by
    rw [hP, show k.toInt = -(n:ℤ) by omega, zpow_neg, zpow_natCast]; push_cast; rw [one_div]
  have P0 : (0:ℝ) < P := by rw [cP]; positivity
  have inv : (2:ℝ)^(-k.toInt)*P = 1 := by rw [cP, ← zpow_add₀ (by norm_num)]; simp
  rw [of_fall (show 0 < real a by linarith)]
  obtain ⟨t, hT⟩ : ∃ t, t = exp (-(2*real a)) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [hT]; exact exp_pos _
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (17 + 5*2^d)/2^48 := ⟨_, rfl⟩
  rw [← hq] at err q1
  rw [← hT] at err ht ⊢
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
  have t1 : t ≤ 0.61 := by norm_num at ht ⊢; linarith
  have qt : q*t ≤ 1/2^38*1 := by gcongr; linarith
  have r0 : 0 < r := by
    have : q*t ≤ 1/2^38*t := by gcongr
    norm_num at this; linarith [rb.1]
  have rτ : r ≤ τ := by norm_num at qt ht; linarith [rb.2]
  have rv1 : ((Real32.rv v.hi : ℚ) : ℝ) = real v.hi := real_rv _
  have rv2 : ((Real32.rv v.lo : ℚ) : ℝ) = real v.lo := real_rv _
  have rva : ((Real32.rv a : ℚ) : ℝ) = real a := real_rv _
  have H : real v.hi*P ≤ 1.000001*r := by
    rw [hr, ← mul_assoc]; gcongr
    have := abs_le.mp v3
    norm_num at this ⊢; linarith [this.1]
  have cast_le {x : ℚ} {y : ℚ} (h : (x:ℝ) ≤ y) : x ≤ y := by exact_mod_cast h
  have a1 : (97/100 : ℚ) ≤ Real32.rv v.hi := cast_le (by rw [rv1]; push_cast; norm_num at v1 ⊢; linarith)
  have a2 : Real32.rv v.hi ≤ 203/100 := cast_le (by rw [rv1]; push_cast; norm_num at v2 ⊢; linarith)
  have unit : P*2^(-k.toInt).toNat = 1 := by rw [en, hP]; field_simp
  obtain ⟨np, n1, n2, near0⟩ := less_near (P := P) pair k1 k2 a1 a2 unit
    (cast_le (by push_cast; rw [rv1]; norm_num at H rτ τ1 ⊢; linarith))
  obtain ⟨dp, d1, d2, near1⟩ := under_near (P := P) pair k1 k2 a1 a2 unit
    (cast_le (by push_cast; rw [rv1]; norm_num at H rτ τ1 ⊢; linarith))
  obtain ⟨qp, E, near2, near3⟩ := ratio_near np n1 n2 dp d1 d2 fa
    (cast_le (by rw [rva]; push_cast; norm_num; linarith)) (cast_le (by rw [rva]; push_cast; norm_num; linarith))
  have near0 := cast_within near0
  have near1 := cast_within near1
  have near2 := cast_within near2
  have near3 := cast_within near3
  have nh : ((Real32.rv (less v k).hi : ℚ) : ℝ) = real (less v k).hi := real_rv _
  have dh : ((Real32.rv (under v k).hi : ℚ) : ℝ) = real (under v k).hi := real_rv _
  push_cast at near0 near1 near2 near3
  simp only [real_rv] at near0 near1
  simp only [real_rv] at near2
  simp only [real_rv] at near3
  obtain ⟨N, hN⟩ : ∃ N, N = realPair (less v k) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = realPair (under v k) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = realPair (ratio v k a) := ⟨_, rfl⟩
  have A0 : 0 < real a := by linarith
  have T0 : 0 < 1 - τ := by norm_num at τ1 ⊢; linarith
  have R1 : 0 < 1 - r := by linarith
  have R0 : 0 < 1 + r := by linarith
  -- The numerator.
  obtain ⟨β, hβ⟩ : ∃ β, β = (1.021 + 2.041*τ)/(1 - τ) := ⟨_, rfl⟩
  have eβ : β*(1 - τ) = 1.021 + 2.041*τ := by rw [hβ]; field_simp
  have τ0 : 0 < τ := lt_of_lt_of_le r0 rτ
  have β0 : 0 ≤ β := by rw [hβ]; exact div_nonneg (by positivity) T0.le
  have β6 : β ≤ 6 := by
    rw [hβ, div_le_iff₀ T0]; norm_num at τ1 ⊢; linarith
  have near0 : |N - (1 - r)| ≤ β/2^48*(1 - r) := by
    refine le_trans (le_of_eq (by rw [hN, hr]; unfold realPair; rfl)) (near0.trans ?_)
    rw [show β/2^48*(1 - r) = β*(1 - r)/2^48 by ring]
    have : β*(1 - τ) ≤ β*(1 - r) := by gcongr
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    norm_num at H rτ eβ ⊢; linarith
  -- The denominator.
  have near1 : |D - (1 + r)| ≤ 2.041/2^48*(1 + r) := by
    refine le_trans (le_of_eq (by rw [hD, hr]; unfold realPair; rfl)) (near1.trans ?_)
    rw [show (2.041:ℝ)/2^48*(1 + r) = 2.041*(1 + r)/2^48 by ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    norm_num at H rτ τ1 ⊢; linarith
  have ratio := abs_le.mp (pair_ratio dp)
  have d9 : (0.99:ℝ) ≤ real (under v k).hi := by
    have : ((99/100 : ℚ) : ℝ) ≤ ((Real32.rv (under v k).hi : ℚ) : ℝ) := by exact_mod_cast d1
    rw [dh] at this; push_cast at this; norm_num at this ⊢; linarith
  rw [abs_of_pos (by linarith)] at ratio
  have Dh : real (under v k).hi ≤ 1.000001*D := by
    rw [hD]; unfold realPair; norm_num at ratio d9 ⊢; linarith [ratio.1]
  have near2 : |(E:ℝ) - D*real a| ≤ 2.0201/2^48*(D*real a) := by
    refine le_trans (le_of_eq (by rw [hD]; unfold realPair; rfl)) (near2.trans ?_)
    have D0 : 0 ≤ D := by linarith
    calc _ ≤ 202/100*(1.000001*D*real a)/2^48 := by gcongr
      _ = 2.02*1.000001/2^48*(D*real a) := by ring
      _ ≤ _ := by
        have : 0 ≤ D*real a := mul_nonneg (by linarith) A0.le
        gcongr; norm_num
  have near1' : |D*real a - (1 + r)*real a| ≤ 2.041/2^48*((1 + r)*real a) := by
    rw [← sub_mul, abs_mul, abs_of_pos A0, ← mul_assoc]; gcongr
  have near2 := rel_trans near2 near1' (by norm_num)
  have near2 : |(E:ℝ) - (1 + r)*real a| ≤ 4.0612/2^48*((1 + r)*real a) := by
    refine near2.trans ?_
    gcongr; norm_num
  have E0 : (0:ℝ) < E := by
    have := (abs_le.mp near2).1
    have s : 0 < (1 + r)*real a := by positivity
    norm_num at this; linarith
  -- The quotient.
  have ratio := abs_le.mp (pair_ratio np)
  have n9 : (0.29:ℝ) ≤ real (less v k).hi := by
    have : ((29/100 : ℚ) : ℝ) ≤ ((Real32.rv (less v k).hi : ℚ) : ℝ) := by exact_mod_cast n1
    rw [nh] at this; push_cast at this; norm_num at this ⊢; linarith
  rw [abs_of_pos (by linarith)] at ratio
  have near3 : |Q*E - N| ≤ 16.001/2^48*N := by
    refine le_trans (le_of_eq (by rw [hQ, hN]; unfold realPair; rfl)) (near3.trans ?_)
    rw [hN]; unfold realPair; norm_num at ratio n9 ⊢; linarith [ratio.1]
  have near3 := rel_trans near3 near0 (by norm_num)
  have near3 : |Q*E - (1 - r)| ≤ (16.002 + β)/2^48*(1 - r) := by
    refine near3.trans ?_
    gcongr
    norm_num at β6 ⊢; linarith
  have part := rel_div near3 near2 R1.le (by positivity) (by positivity) (by norm_num) (by norm_num)
  rw [mul_div_cancel_right₀ _ E0.ne'] at part
  -- The error of the core.
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 2*τ/(1 - τ^2) := ⟨_, rfl⟩
  have K0 : 0 < 1 - τ^2 := by linarith [mul_pos T0 (show 0 < 1 + τ by linarith), show (1 - τ)*(1 + τ) = 1 - τ^2 by ring]
  have eκ : κ*(1 - τ^2) = 2*τ := by rw [hκ]; field_simp
  have κ0 : 0 ≤ κ := by rw [hκ]; exact div_nonneg (by positivity) K0.le
  have κ2 : κ ≤ 2 := by
    have τ2 : τ^2 ≤ 0.61^2 := by gcongr
    rw [hκ, div_le_iff₀ K0]; norm_num at τ1 τ2 ⊢; linarith
  have tτ : t ≤ τ := by norm_num at ht; linarith
  have bend : 2*t ≤ κ*((1 - t)*(1 + t)) := by
    have : t*(1 - τ^2) ≤ τ*(1 - t^2) := by linarith [show (τ - t)*(1 + t*τ) = τ*(1 - t^2) - t*(1 - τ^2) by ring, mul_nonneg (show 0 ≤ τ - t by linarith) (show 0 ≤ 1 + t*τ by positivity)]
    have : 2*t*(1 - τ^2) ≤ κ*((1 - t)*(1 + t))*(1 - τ^2) := by
      calc 2*t*(1 - τ^2) ≤ 2*(τ*(1 - t^2)) := by linarith
        _ = _ := by rw [show κ*((1 - t)*(1 + t))*(1 - τ^2) = κ*(1 - τ^2)*(1 - t^2) by ring, eκ]; ring
    exact le_of_mul_le_mul_right this K0
  have pert := perturbed t0 (by linarith) near q0 (q1.trans (by norm_num)) bend
  have pert : |(1 - r)/((1 + r)*real a) - (1 - t)/(1 + t)/real a| ≤ q*κ*(1 + 2*q)*((1 - t)/(1 + t)/real a) := by
    rw [← div_div, ← sub_div, abs_div, abs_of_pos A0, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right pert A0.le
  have all := rel_trans part pert (by positivity)
  have G0 : 0 ≤ (1 - t)/(1 + t)/real a := by
    have : 0 ≤ 1 - t := by linarith
    positivity
  have qκ : q*κ ≤ 1/2^38*2 := by gcongr
  have qq : q*κ*q ≤ 1/2^38*2*(1/2^38) := by gcongr
  have total : |Q - (1 - t)/(1 + t)/real a| ≤
      ((17 + 5*2^d)*(2*τ/(1 - τ^2)) + (1.021 + 2.041*τ)/(1 - τ) + 20.1)/2^48*((1 - t)/(1 + t)/real a) := by
    refine all.trans ?_
    gcongr
    rw [← hκ, ← hβ, show ((17 + 5*2^d)*κ + β + 20.1)/2^48 = q*κ + (β + 20.1)/2^48 by rw [hq]; ring]
    have e1 : ((16.002 + β)/2^48 + 4.0612/2^48)*(1 + 2*(4.0612/2^48)) ≤ (β + 20.07)/2^48 := by
      norm_num at β6 ⊢; linarith
    have e2 : q*κ*(1 + 2*q) ≤ q*κ + 0.001/2^48 := by norm_num at qq ⊢; linarith
    have e3 : (β + 20.07)/2^48*(q*κ + 0.001/2^48) ≤ 0.001/2^48 := by
      refine le_trans (b := (6 + 20.07)/2^48*(1/2^38*2 + 0.001/2^48)) ?_ (by norm_num)
      gcongr
    have e4 : 0 ≤ q*κ*(1 + 2*q) := by positivity
    have e5 : ((16.002 + β)/2^48 + 4.0612/2^48)*(1 + 2*(4.0612/2^48))*(q*κ*(1 + 2*q)) ≤ 0.001/2^48 := by
      refine le_trans ?_ e3; gcongr
    norm_num at e1 e2 e5 ⊢; linarith
  have Q0 : 0 < Q := by
    have F0 : 0 < (1 - r)/((1 + r)*real a) := div_pos R1 (mul_pos R0 A0)
    have := (abs_le.mp part).1
    have c : ((16.002 + β)/2^48 + 4.0612/2^48)*(1 + 2*(4.0612/2^48)) ≤ 1/2 := by norm_num at β6 ⊢; linarith
    have : ((16.002 + β)/2^48 + 4.0612/2^48)*(1 + 2*(4.0612/2^48))*((1 - r)/((1 + r)*real a)) ≤
      1/2*((1 - r)/((1 + r)*real a)) := by gcongr
    linarith
  rw [hQ] at Q0
  refine ⟨Q, ?_, total⟩
  rw [hQ]
  exact sum_nearest qp.hi qp.lo Q0

/-! From 20 on the result is `1/x`. -/

/-- The word that division returns for `1/a`. -/
theorem nearest_reciprocal {a : W} (h1 : 0 < a.toNat) (h2 : a.toNat < 0x7f800000) :
    Nearest (1/real a) (fdiv 0x3f800000#32 a) := by
  have d0 : 0 < value F.n a.toNat := lt_of_lt_of_le (show 0 < value F.n 1 by decide +kernel) (value_le.mpr h1)
  have one : value F.n 0x3f800000 = 2^149 := by decide +kernel
  have m : a.toNat % F.sign = a.toNat := Nat.mod_eq_of_lt (by rw [F_sign]; omega)
  have o : (0x3f800000#32 : W).toNat % F.sign = 0x3f800000 := by decide
  have c := round_correct F d0 (2^149*2^149)
  have code : (fdiv 0x3f800000#32 a).toNat = round F (value F.n a.toNat) (2^149*2^149) := by
    rw [Alg.fdiv_form (by decide) (by rw [m, F_inf]; exact h2) (by rw [m]; omega), m, o, one,
      decide_eq_false (show ¬F.sign ≤ a.toNat by rw [F_sign]; omega), show decide (F.sign ≤ (0x3f800000#32 : W).toNat) = false by decide,
      show F.q = 149 by decide]
    simp only [Bool.xor_false, Format.pack, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    have := c.1
    rw [F_inf] at this; omega
  have v := val_code a
  rw [Nat.mod_eq_of_lt (by omega)] at v
  have ra : real a = (value F.n a.toNat : ℝ)/2^149 := by
    unfold real; rw [show val a = ((value F.n a.toNat : ℕ) : ℤ) by have := v.2.1 (by omega); omega, Int.cast_natCast]
  refine ⟨by rw [code, ← F_inf]; exact c.1, fun i hi => ?_⟩
  rw [code, c.2 i (by rwa [F_inf]), ra]
  have D : (0:ℝ) < value F.n a.toNat := by exact_mod_cast d0
  unfold Above cut mid
  rw [← Nat.mul_add]
  generalize value F.n i + value F.n (i+1) = M
  generalize value F.n a.toNat = d at *
  have big : ((2*(2^149*2^149) : ℕ) : ℝ) = 2^149*2^150 := by push_cast; ring
  have lt : (M:ℝ)/2^150 < 1/((d:ℝ)/2^149) ↔ d*M < 2*(2^149*2^149) := by
    rw [one_div_div, div_lt_div_iff₀ (by positivity) D, ← big, mul_comm (M:ℝ)]
    exact_mod_cast Iff.rfl
  have eq : (M:ℝ)/2^150 = 1/((d:ℝ)/2^149) ↔ d*M = 2*(2^149*2^149) := by
    rw [one_div_div, div_eq_div_iff (by positivity) D.ne', ← big, mul_comm (M:ℝ)]
    exact_mod_cast Iff.rfl
  rw [lt, eq]

/-- **No midpoint is close to `1/a`**: the product of `a` with a midpoint is an odd number above 1 times a power of 2. -/
theorem apart {a : ℝ} {n s : ℕ} (n0 : 0 < n) (n24 : n < 2^24) (ha : a = n*2^s/2^149) (small : a < 2^149) (i : ℕ) :
    1/2^49 ≤ |cut i*a - 1| ∧ (252 ≤ s → 1/2^47 ≤ |cut i*a - 1|) := by
  obtain ⟨M, E, em, m24, -, M2⟩ := mid_spec i
  by_cases z : M = 0
  · -- The first midpoint.
    have E0 : E = 0 := by omega
    subst z E0
    have e : cut i*a ≤ 1/2 := by
      unfold cut; rw [em]
      norm_num at small ⊢; linarith
    have f : 1/2 ≤ |cut i*a - 1| := by
      rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
    exact ⟨le_trans (by norm_num) f, fun _ => le_trans (by norm_num) f⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (2*M+1)*n := ⟨_, rfl⟩
  have N49 : N < 2^49 := by
    rw [hN]
    calc (2*M+1)*n < (2*M+1)*2^24 := by gcongr
      _ ≤ (2^25)*2^24 := by gcongr; omega
      _ = _ := by norm_num
  have N3 : 3 ≤ N := by rw [hN]; nlinarith [Nat.mul_le_mul (show 3 ≤ 2*M+1 by omega) (show 1 ≤ n by omega)]
  have e : cut i*a = N*2^(E+s)/2^299 := by
    unfold cut
    rw [em, ha, hN, show (2:ℝ)^299 = 2^150*2^149 by rw [← pow_add], pow_add]
    push_cast; field_simp
  by_cases k : E + s < 299
  · obtain ⟨j, hj⟩ : ∃ j, j = 299 - (E+s) := ⟨_, rfl⟩
    have e : cut i*a = N/2^j := by
      rw [e, show 299 = (E+s) + j by omega, pow_add (2:ℝ) (E+s) j]; field_simp
    have J : (0:ℝ) < 2^j := by positivity
    have ne : N ≠ 2^j := by
      intro h
      have d : 2*M+1 ∣ 2^j := ⟨n, by rw [← h, hN]⟩
      obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
      rcases r with _ | r
      · rw [pow_zero] at hr; omega
      · rw [pow_succ] at hr; omega
    have far : 1/2^j ≤ |cut i*a - 1| := by
      rw [e]
      rcases lt_or_gt_of_ne ne with l | l
      · have : (N:ℝ) + 1 ≤ 2^j := by exact_mod_cast l
        rw [abs_sub_comm]
        refine le_trans ?_ (le_abs_self _)
        rw [show 1 - (N:ℝ)/2^j = (2^j - N)/2^j by field_simp]
        gcongr; linarith
      · have : (2:ℝ)^j + 1 ≤ N := by exact_mod_cast l
        refine le_trans ?_ (le_abs_self _)
        rw [show (N:ℝ)/2^j - 1 = (N - 2^j)/2^j by field_simp]
        gcongr; linarith
    refine ⟨?_, fun h => le_trans ?_ far⟩
    · by_cases j49 : j ≤ 49
      · refine le_trans ?_ far
        exact one_div_le_one_div_of_le J (pow_le_pow_right₀ (by norm_num) j49)
      · -- `cut i*a` is below 1/2.
        have : (N:ℝ)/2^j ≤ 1/2 := by
          rw [div_le_iff₀ J]
          have a1 : (N:ℝ) ≤ 2^49 := by exact_mod_cast N49.le
          have a2 : (2:ℝ)^50 ≤ 2^j := pow_le_pow_right₀ (by norm_num) (by omega)
          calc (N:ℝ) ≤ 2^49 := a1
            _ = 1/2*2^50 := by norm_num
            _ ≤ _ := by gcongr
        rw [e, abs_sub_comm]
        exact le_trans (by norm_num; linarith) (le_abs_self _)
    · exact one_div_le_one_div_of_le J (pow_le_pow_right₀ (by norm_num) (by omega))
  · have f : 1 ≤ |cut i*a - 1| := by
      have a1 : (3:ℝ) ≤ N := by exact_mod_cast N3
      have a2 : (2:ℝ)^299 ≤ 2^(E+s) := pow_le_pow_right₀ (by norm_num) (by omega)
      have : 3 ≤ cut i*a := by
        rw [e, le_div_iff₀ (by positivity)]; gcongr
      exact le_trans (by linarith) (le_abs_self _)
    exact ⟨le_trans (by norm_num) f, fun _ => le_trans (by norm_num) f⟩

/-- Values so close to `1/a` round alike. -/
theorem transfer {a V U δ : ℝ} {y : W} (a0 : 0 < a) (hV : |V*a - 1| ≤ δ) (hU : |U*a - 1| ≤ δ)
    (far : ∀ i, δ < |cut i*a - 1|) (N : Nearest U y) : Nearest V y := by
  refine ⟨N.1, fun i hi => (N.2 i hi).trans ?_⟩
  have f := far i
  have v := abs_le.mp hV
  have w := abs_le.mp hU
  have lt {x y : ℝ} (h : x*a < y*a) : x < y := lt_of_mul_lt_mul_right h a0.le
  rcases lt_or_ge (cut i*a) 1 with c | c
  · rw [abs_of_neg (by linarith)] at f
    have p : cut i < U := lt (by linarith [w.1])
    have q : cut i < V := lt (by linarith [v.1])
    exact ⟨fun _ => .inl q, fun _ => .inl p⟩
  · rw [abs_of_nonneg (by linarith)] at f
    have p : U < cut i := lt (by linarith [w.2])
    have q : V < cut i := lt (by linarith [v.2])
    constructor
    · rintro (h | ⟨h, -⟩) <;> linarith
    · rintro (h | ⟨h, -⟩) <;> linarith

/-- `tanh x` is nearly 1 from 20 on. -/
theorem flat {x : ℝ} (h : 20 ≤ x) : |tanhc x*x - 1| ≤ 1/2^56 := by
  have x0 : 0 < x := by linarith
  rw [of_fall x0, div_mul_cancel₀ _ x0.ne']
  have small : exp (-(2*x)) ≤ 1/2^57 := by
    have a := SinhOver.exp_nat 40
    have b : exp ((40:ℕ):ℝ) ≤ exp (2*x) := exp_le_exp.mpr (by push_cast; linarith)
    have c := inverse_exp (2*x)
    have d := exp_pos (-(2*x))
    have big : (2:ℝ)^57 ≤ exp (2*x) := le_trans (by norm_num) (a.trans b)
    rw [le_div_iff₀ (by positivity)]
    calc exp (-(2*x))*2^57 ≤ exp (-(2*x))*exp (2*x) := by gcongr
      _ = 1 := by rw [mul_comm]; exact c
  have t0 := exp_pos (-(2*x))
  generalize exp (-(2*x)) = t at *
  rw [show (1 - t)/(1 + t) - 1 = -(2*t)/(1 + t) by field_simp; ring, abs_div, abs_neg, abs_of_pos (show 0 < 1 + t by linarith),
    abs_of_pos (show 0 < 2*t by linarith), div_le_iff₀ (by linarith)]
  norm_num at small ⊢; linarith

theorem significand_word (a : W) : (significand a).toNat = 0x3f800000 + a.toNat % 2^23 := by
  unfold significand
  rw [BitVec.toNat_or, BitVec.toNat_and, show (0x7fffff#32 : W).toNat = 2^23 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (127#32 <<< 23 : W).toNat = 127 <<< 23 by decide, ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by norm_num)),
    show 127 <<< 23 = 0x3f800000 from rfl]

/-- **From 20 on.** -/
theorem top_rounds {a : W} (h1 : 0x41a00000 ≤ a.toNat) (h2 : a.toNat < 0x7f800000) : Nearest (tanhc (real a)) (TanhOver.top a) := by
  have v := val_code a
  rw [Nat.mod_eq_of_lt (by omega)] at v
  have va : val a = ((value F.n a.toNat : ℕ) : ℤ) := by have := v.2.1 (by omega); omega
  have ra : real a = (value F.n a.toNat : ℝ)/2^149 := by unfold real; rw [va, Int.cast_natCast]
  have big : 20 ≤ real a := by
    rw [ra, le_div_iff₀ (by positivity)]
    have : 20*2^149 ≤ value F.n a.toNat := by
      rw [show 20*2^149 = value F.n 0x41a00000 by decide +kernel]; exact value_le.mpr h1
    exact_mod_cast this
  have small : real a < 2^149 := by
    rw [ra, div_lt_iff₀ (by positivity)]
    have : value F.n a.toNat ≤ value F.n 0x7f800000 := value_le.mpr h2.le
    have : value F.n a.toNat < 2^149*2^149 := lt_of_le_of_lt this (by decide +kernel)
    exact_mod_cast this
  have shape : real a = ((2^23 + a.toNat % 2^23 : ℕ) : ℝ)*2^(a.toNat/2^23 - 1)/2^149 := by
    rw [ra, value_fields (by omega)]; push_cast; ring
  have far := apart (by omega) (by omega) shape small
  have a0 : 0 < real a := by linarith
  have f := flat big
  unfold TanhOver.top
  by_cases c : a.toNat < 0x7e800000
  · rw [BitVec.ult, decide_eq_true (by exact c), cond_t]
    refine transfer (δ := 1/2^56) a0 f ?_ (fun i => lt_of_lt_of_le (by norm_num) (far i).1)
      (nearest_reciprocal (by omega) h2)
    rw [div_mul_cancel₀ _ a0.ne', _root_.sub_self, abs_zero]; positivity
  · rw [BitVec.ult, decide_eq_false (by exact c), cond_f]
    -- The significand.
    have sw := significand_word a
    have sv := val_code (significand a)
    rw [sw, Nat.mod_eq_of_lt (by omega)] at sv
    have sf := value_fields (c := 0x3f800000 + a.toNat % 2^23) (by omega)
    rw [show (0x3f800000 + a.toNat % 2^23) % 2^23 = a.toNat % 2^23 by omega,
      show (0x3f800000 + a.toNat % 2^23)/2^23 - 1 = 126 by omega] at sf
    have rs : real (significand a) = ((2^23 + a.toNat % 2^23 : ℕ) : ℝ)*2^126/2^149 := by
      unfold real
      rw [show val (significand a) = (((2^23 + a.toNat % 2^23)*2^126 : ℕ) : ℤ) by have := sv.2.1 (by omega); omega,
        Int.cast_natCast]
      push_cast; ring
    have fs : finite (significand a) := by unfold finite; rw [sw, F_sign, F_inf]; omega
    have m1 : 1 ≤ real (significand a) := by
      rw [rs, le_div_iff₀ (by positivity)]
      have : ((2^23 : ℕ) : ℝ) ≤ ((2^23 + a.toNat % 2^23 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      calc (1:ℝ)*2^149 = ((2^23 : ℕ) : ℝ)*2^126 := by norm_num
        _ ≤ _ := by gcongr
    have m2 : real (significand a) ≤ 2 := by
      rw [rs, div_le_iff₀ (by positivity)]
      have : ((2^23 + a.toNat % 2^23 : ℕ) : ℝ) ≤ ((2^24 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      calc _ ≤ ((2^24 : ℕ) : ℝ)*2^126 := by gcongr
        _ = _ := by norm_num
    have rr : ((Real32.rv (significand a) : ℚ) : ℝ) = real (significand a) := real_rv _
    obtain ⟨p, near⟩ := reciprocal_near fs (by
        have : ((1:ℚ):ℝ) ≤ ((Real32.rv (significand a) : ℚ) : ℝ) := by rw [rr]; push_cast; exact m1
        exact_mod_cast this) (by
        have : ((Real32.rv (significand a) : ℚ) : ℝ) ≤ ((2:ℚ):ℝ) := by rw [rr]; push_cast; exact m2
        exact_mod_cast this)
    have near := cast_within near
    push_cast at near
    rw [real_rv, real_rv, rr] at near
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = realPair (asif_df_div ⟨0x3f800000#32, 0#32⟩ ⟨significand a, 0#32⟩) := ⟨_, rfl⟩
    have near : |Q*real (significand a) - 1| ≤ 11/10/2^48 := by rw [hQ]; exact near
    have nb := abs_le.mp near
    have Q1 : 1/4 ≤ Q := by
      by_contra l
      have : Q*real (significand a) ≤ 1/4*real (significand a) := by gcongr; exact (not_le.mp l).le
      norm_num at nb; linarith [nb.1]
    have Q2 : Q ≤ 2 := by
      have : Q*1 ≤ Q*real (significand a) := by gcongr
      norm_num at nb; linarith [nb.2]
    -- The exponent.
    obtain ⟨n, hn, k⟩ : ∃ n : ℕ, a.toNat/2^23 - 1 = 126 + n ∧ (-((a >>> 23) - 127#32) : W).toInt = -(n:ℤ) ∧ 126 ≤ n ∧ n ≤ 127 := by
      have e : (a >>> 23).toNat = a.toNat/2^23 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      rcases (by omega : a.toNat/2^23 = 253 ∨ a.toNat/2^23 = 254) with h | h
      · have : a >>> 23 = 253#32 := BitVec.eq_of_toNat_eq (by rw [e, h]; rfl)
        exact ⟨126, by omega, by rw [this]; decide, by norm_num, by norm_num⟩
      · have : a >>> 23 = 254#32 := BitVec.eq_of_toNat_eq (by rw [e, h]; rfl)
        exact ⟨127, by omega, by rw [this]; decide, by norm_num, by norm_num⟩
    have N := scale_wide (k := -((a >>> 23) - 127#32)) p (by rw [← hQ]; exact le_trans (by norm_num) Q1)
      (by rw [← hQ]; exact Q2.trans (by norm_num)) (by rw [k.1]; omega)
    rw [← hQ, k.1] at N
    refine transfer (δ := 11/10/2^48) a0 (f.trans (by norm_num)) ?_
      (fun i => lt_of_lt_of_le (by norm_num) ((far i).2 (by omega))) N
    have e : Q*(2:ℝ)^(-(n:ℤ))*real a = Q*real (significand a) := by
      rw [shape, rs, hn, pow_add, zpow_neg, zpow_natCast]; field_simp
    rw [e]; exact near

/-! Ranges. -/

/-- The binade of the values between two inputs of the same binade. The function falls. -/
theorem binade {g : ℕ} {K lo hi s : ℤ} {X : ℝ} (g1 : 17 ≤ g) (hX : X*2^g = s) (l0 : 0 < lo) (h24 : hi ≤ 2^24)
    (h1 : lo ≤ s) (h2 : s < hi) (o1 : tanhOver.sits K g lo = true) (o2 : tanhOver.sits K g (hi-1) = true) :
    2^K*(1 - 1/2^27) ≤ tanhc X ∧ tanhc X ≤ 2^K*(2*(1 + 1/2^27)) := by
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
  exact ⟨(Quot.sits_real means u.1 u.2.1 u.2.2 o2).1.trans (tanhc_anti (l.1.le.trans X1) X2),
    (tanhc_anti l.1.le X1).trans (Quot.sits_real means l.1 l.2.1 l.2.2 o1).2⟩

/-- The error of the computation above `1/4`. -/
noncomputable def error (g : ℕ) : ℝ := (17 + 5*2^(25-g))*(2*fall g/(1 - fall g^2)) + (1.021 + 2.041*fall g)/(1 - fall g) + 20.1

/-- The room of the spans. The second bound is for `1/4` itself. -/
theorem rooms {g : ℕ} (g1 : 19 ≤ g) (g2 : g ≤ 25) :
    0.761*(1 + Tanhf.coth g)/2^48 + error g/2^48 ≤ (1:ℝ)/2^32 ∧
    0.761*(1 + Tanhf.coth g)/2^48 + 1.01/2^(if g ≤ 20 then 46 else 52) + error g/2^48 < (0.999*rate g/2^50 : ℝ) := by
  interval_cases g <;> norm_num [Tanhf.coth, error, fall, rate]

theorem rate_low {g : ℕ} (g1 : 27 ≤ g) (g2 : g ≤ 36) : rate g = 16 := by interval_cases g <;> rfl

/-- What a span proves about a computed value. -/
theorem of_span {a y : W} {g : ℕ} {s : ℤ} {V e2 : ℝ} (g1 : 19 ≤ g) (g2 : g ≤ 25) (s1 : 2^23 ≤ s) (s2 : s < last g)
    (e : val a = s*2^(149-g)) (w : wordOf g s = a) (soft : a ∉ hardWords) (o : outcome a = y)
    (hV : |V - tanhc (real a)| ≤ e2*tanhc (real a))
    (small : 0.761*(1 + Tanhf.coth g)/2^48 + e2 ≤ 1/2^32)
    (room : 0.761*(1 + Tanhf.coth g)/2^48 + 1.01/2^(if g ≤ 20 then 46 else 52) + e2 < 0.999*rate g/2^50)
    (N : Nearest V y) : Nearest (tanhc (real a)) y := by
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
  obtain ⟨q1, q5, C⟩ := coth_ok g1 g2 X1
  subst rg
  obtain ⟨b1, b2⟩ := binade (by omega) hX l0 h24 lo hi o1 o2
  refine Quot.span_nearest means den_ne X0 (SinhOver.below_128 (by omega) X2) hX (by omega) (by rw [rp]; split <;> omega) swept
    points sound lo hi w soft (fun p h => by rw [← o]; exact fast_sound h) (tanhc_pos _) b1 b2 (cell_near X0 q1 q5 C) hV
    small ?_ N
  rw [r1, rp]; exact room

/-- What a patch proves about a computed value. -/
theorem of_patch {a y : W} {g : ℕ} {s : ℤ} {V e2 : ℝ} (g1 : 26 ≤ g) (g2 : g ≤ 36) (s1 : 2^23 ≤ s) (s2 : s < 2^24)
    (e : val a = s*2^(149-g)) (w : wordOf g s = a) (soft : a ∉ hardWords) (o : outcome a = y)
    (hV : |V - tanhc (real a)| ≤ e2*tanhc (real a)) (small : 1/2^60 + e2 ≤ 1/2^32)
    (room : 1/2^60 + 1.01/2^52 + e2 < 0.999*rate g/2^50) (N : Nearest V y) : Nearest (tanhc (real a)) y := by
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
  refine Quot.patch_nearest means (by simp [tanhOver, Mix.series, inverse]) X0 (X4.trans (by norm_num)) hX (by rw [rp]; norm_num) K0 swept
    points lo hi w soft (fun p h => by rw [← o]; exact fast_sound h) (tanhc_pos _) b1 b2 (patch_near X0 X4 hX) hV small ?_ N
  rw [r1, rp]; exact room

/-- **Every magnitude with an ordinary result.** -/
theorem ordinary_rounds {a : W} (fa : finite a) (h1 : 0x39000000 ≤ a.toNat) (h2 : a.toNat < 0x41a00000)
    (soft : a ∉ hardWords) : Nearest (tanhc (real a)) (outcome a) := by
  obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := Exp.word_at (x := a) (by omega) (by omega)
  rw [Nat.mod_eq_of_lt (show a.toNat < 2^31 by omega)] at hg hs
  have o : outcome a = if a.toNat ≤ 0x3e800000 then near a else middle a := by
    unfold outcome
    rw [SinhOver.fle_nat (by omega) (by decide), show (0x3e800000#32 : W).toNat = 0x3e800000 from rfl]
    by_cases p : a.toNat ≤ 0x3e800000
    · rw [decide_eq_true p, cond_t, ite_eq_left p]
    · rw [decide_eq_false p, cond_f, ite_eq_right p]
  have hX := word_real (by omega) e
  obtain ⟨X0, X1, X2⟩ := SinhOver.inputs hX (by omega) (by omega)
  have g19 : 19 ≤ g := by omega
  have sl : s < last g := by unfold last; split <;> omega
  by_cases n : a.toNat ≤ 0x3e800000
  · rw [ite_eq_left n] at o
    have quarter : real a ≤ 1/4 := by
      by_cases g25 : g = 25
      · have : s = 2^23 := by omega
        subst g25 this
        have : real a*2^25 = 2^23 := by rw [hX]; norm_num
        norm_num at this ⊢; linarith
      · refine X2.trans ?_
        have : (2:ℝ)^26 ≤ 2^g := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [div_le_iff₀ (by positivity)]; norm_num at this ⊢; linarith
    have v := val_code a
    rw [Nat.mod_eq_of_lt (by omega)] at v
    obtain ⟨V, N, hV, hV'⟩ := near_value fa
      (by rw [v.1, show 2^136 = value F.n 0x39000000 by decide +kernel]; exact value_le.mpr h1)
      (by rw [v.1, show 2^147 = value F.n 0x3e800000 by decide +kernel]; exact value_le.mpr n) X0 quarter
    rw [o]
    by_cases g26 : 26 ≤ g
    · by_cases g27 : g = 26
      · exact of_patch g26 (by omega) (by omega) (by omega) e w soft o hV (by norm_num) (by rw [g27]; norm_num [rate]) N
      · have eighth : real a ≤ 1/8 := by
          refine X2.trans ?_
          have : (2:ℝ)^27 ≤ 2^g := pow_le_pow_right₀ (by norm_num) (by omega)
          rw [div_le_iff₀ (by positivity)]; norm_num at this ⊢; linarith
        have r : rate g = 16 := rate_low (by omega) (by omega)
        have tiny : (val a).natAbs ≤ 2^146 := by
          rw [e, Int.natAbs_mul, Int.natAbs_pow]
          calc s.natAbs*2^(149-g) ≤ 2^24*2^(149-g) := by gcongr
            _ = 2^(173-g) := by rw [← pow_add]; congr 1; omega
            _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact of_patch g26 (by omega) (by omega) (by omega) e w soft o (hV' tiny eighth) (by norm_num) (by rw [r]; norm_num) N
    · have g25 : g = 25 := by omega
      subst g25
      exact of_span (by omega) (by omega) (by omega) sl e w soft o hV (by norm_num [Tanhf.coth, fall])
        (by norm_num [Tanhf.coth, fall, rate]) N
  rw [ite_eq_right n] at o
  have g25 : g ≤ 25 := by omega
  have lo : 1/4 ≤ real a := by
    refine le_trans ?_ X1
    rw [le_div_iff₀ (by positivity)]
    calc 1/4*(2:ℝ)^g ≤ 1/4*2^25 := by gcongr; norm_num
      _ = _ := by norm_num
  have hi : real a ≤ 20 := by
    have v := val_code a
    rw [Nat.mod_eq_of_lt (by omega)] at v
    have ra : real a = (value F.n a.toNat : ℝ)/2^149 := by
      unfold real; rw [show val a = ((value F.n a.toNat : ℕ) : ℤ) by have := v.2.1 (by omega); omega, Int.cast_natCast]
    rw [ra, div_le_iff₀ (by positivity)]
    have : value F.n a.toNat ≤ 20*2^149 := by
      rw [show 20*2^149 = value F.n 0x41a00000 by decide +kernel]; exact value_le.mpr (by omega)
    exact_mod_cast this
  obtain ⟨t, -, τ⟩ := fall_ok g19 (by omega) X1
  obtain ⟨r1, r2⟩ := rooms g19 g25
  obtain ⟨V, N, hV⟩ := middle_value fa (by omega) e (by omega) (d := 25-g) (by omega) (by omega) lo hi t (τ g25)
  rw [o]
  exact of_span g19 g25 (by omega) sl e w soft o hV r1 r2 N

/-- `|x| < 2^-13`: the result is 1. -/
theorem tiny_rounds {x : W} (h : x.toNat % 2^31 < 0x39000000) : Nearest (tanhc (real x)) 0x3f800000#32 := by
  have x1 := SigmoidDeriv.tiny_size h
  rw [← tanhc_abs]
  have up := le_one (abs_nonneg (real x))
  have low := (one_sub (x := 1/2^13) (by norm_num) (by norm_num)).trans (tanhc_anti (abs_nonneg _) x1)
  exact nearest_one (by norm_num at low ⊢; linarith) (by norm_num; linarith)

/-- The inputs of the table. -/
theorem hard_rounds {x : W} (h : x ∈ hardWords) : Nearest (tanhc |real x|) (as_if_tanh_over_xf_cr x) := by
  have m := hard_mag h
  have ok := List.all_eq_true.mp entries_ok _ m
  rw [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨ok, even⟩ := ok
  have same : as_if_tanh_over_xf_cr x = as_if_tanh_over_xf_cr (x &&& 0x7fffffff#32) := by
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
  exact AsIfReal.Quot.nearest_of_right means X0 hX (SinhOver.below_128 g17 X2) b

end AsIfReal.TanhOver

namespace AsIfReal
open AsIf AsIf.Hyp AsIf.TanhOver AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Hyp AsIfReal.TanhOver

set_option maxRecDepth 10000
set_option exponentiation.threshold 600
set_option linter.constructorNameAsVariable false

/-- **`as_if_tanh_over_xf_cr` is correctly rounded.** For every finite input, zeros and subnormals included, the
result is the binary32 number nearest to `tanh x/x`, ties to even. At 0 the function is 1. -/
theorem tanh_over_xf_correct {x : BitVec 32} (fx : finite x) : Nearest (tanhc (real x)) (as_if_tanh_over_xf_cr x) := by
  have f := Exp.fields fx
  have fa := mag_finite fx
  have ra := mag_real x
  have ma : (x &&& 0x7fffffff#32).toNat = x.toNat % 2^31 := mag_eq x
  rw [of_number (by omega)]
  by_cases tiny : x.toNat % 2^31 < 0x39000000
  · rw [of_tiny (by omega)]; exact tiny_rounds tiny
  rw [← tanhc_abs]
  by_cases high : 0x41a00000 ≤ x.toNat % 2^31
  · rw [of_high (by omega) (by omega), ← ra]; exact top_rounds (by omega) (by omega)
  by_cases hard : x ∈ hardWords
  · rw [← of_number (by omega)]; exact hard_rounds hard
  rw [AsIf.TanhOver.ordinary (by omega) (by omega) hard, ← ra]
  exact ordinary_rounds fa (by omega) (by omega) fun h => hard (hard_both h)

/-- The remaining inputs: both infinities give 0, and a NaN gives a NaN. -/
theorem tanh_over_xf_special : as_if_tanh_over_xf_cr 0x7f800000#32 = 0#32 ∧
    as_if_tanh_over_xf_cr 0xff800000#32 = 0#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_tanh_over_xf_cr x).toNat % 2^31 := by
  refine ⟨?_, ?_, fun x h => ?_⟩
  · rw [of_number (by decide), show (0x7f800000#32 &&& 0x7fffffff#32 : W) = 0x7f800000#32 by decide, of_infinity]
  · rw [of_number (by decide), show (0xff800000#32 &&& 0x7fffffff#32 : W) = 0x7f800000#32 by decide, of_infinity]
  rw [AsIf.TanhOver.of_nan h]
  change 0x7f800000 < (add x x).toNat % 2^31
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  unfold add
  rw [nan]
  decide +kernel

end AsIfReal
