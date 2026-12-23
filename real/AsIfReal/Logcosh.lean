import AsIfReal.Softplus
import AsIfReal.Logf
import AsIfReal.Tanhf
import AsIfReal.Coshm1
import AsIf.MathCore.LogcoshAll
import AsIf.MathCore.LogcoshTable
import AsIf.MathCore.LogcoshLow
import AsIf.MathCore.LogcoshNear
import AsIf.MathCore.LogcoshFar
import AsIf.MathCore.LogcoshLog

/-! **The C function `as_if_logcoshf_cr` rounds `log (cosh x)` correctly for every binary32 input.** -/

namespace AsIfReal.Logcosh
open AsIf AsIf.Sigmoid1 AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Sigmoid1 AsIfReal.Expm1
open AsIf.Softplus (shift)
open AsIf.Sweep (forceNat_eq)
open AsIfReal.Hyp (inverse_exp)
open AsIfReal.Softsign (dv abs_int)
open AsIfReal.Softplus (Rel size_of log_is log_series_near fields_of times_one reduced_real rel_word ln2_words exp_part to_log
  fast_ok unit_real within_real)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600
set_option linter.constructorNameAsVariable false

/-! ### The function -/

noncomputable def logcosh (x : ℝ) : ℝ := log (cosh x)

theorem logcosh_abs (x : ℝ) : logcosh |x| = logcosh x := by unfold logcosh; rw [cosh_abs]

theorem logcosh_zero : logcosh 0 = 0 := by unfold logcosh; rw [cosh_zero, log_one]

theorem split (x : ℝ) : logcosh x = x - log 2 + log (1 + exp (-(2*x))) := by
  have e : cosh x = exp x*(1 + exp (-(2*x)))/2 := by
    rw [cosh_eq, mul_add, mul_one, ← exp_add, show x + -(2*x) = -x by ring]
  have p : 0 < 1 + exp (-(2*x)) := by have := exp_pos (-(2*x)); linarith
  unfold logcosh
  rw [e, log_div (mul_pos (exp_pos x) p).ne' (by norm_num), log_mul (exp_pos x).ne' p.ne', log_exp]; ring

theorem grows {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) : logcosh x ≤ logcosh y := by
  unfold logcosh
  exact log_le_log (cosh_pos x) (cosh_le_cosh.mpr (by rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h)]; exact h))

theorem above_line (x : ℝ) : x - log 2 ≤ logcosh x := by
  have := log_nonneg (show 1 ≤ 1 + exp (-(2*x)) by have := exp_pos (-(2*x)); linarith)
  rw [split]; linarith

/-- A function with a nonnegative derivative on `[0, b]`. -/
theorem climb {f f' : ℝ → ℝ} {b : ℝ} (h : ∀ x, HasDerivAt f (f' x) x) (p : ∀ x, 0 < x → x < b → 0 ≤ f' x) {x : ℝ}
    (h0 : 0 ≤ x) (h1 : x ≤ b) : f 0 ≤ f x := by
  have m : MonotoneOn f (Set.Icc 0 b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 b) (fun y _ => (h y).continuousAt.continuousWithinAt)
      (fun y _ => (h y).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
    rw [interior_Icc] at hy
    rw [(h y).deriv]; exact p y hy.1 hy.2
  exact m ⟨le_rfl, h0.trans h1⟩ ⟨h0, h1⟩ h0

theorem logcosh_has (x : ℝ) : HasDerivAt logcosh (tanh x) x := by
  have h := (hasDerivAt_cosh x).log (cosh_pos x).ne'
  rw [← tanh_eq_sinh_div_cosh] at h; exact h

theorem tanh_has (x : ℝ) : HasDerivAt tanh (1 - tanh x^2) x := by
  refine (TanhDeriv.tanh_has x).congr_deriv ?_
  have a := exp_pos (2*x)
  have b := exp_pos (-(2*x))
  have i := inverse_exp (2*x)
  rw [Tanhf.of_square]
  unfold SigmoidDeriv.bell
  rw [show exp (-(2*x)) = 1/exp (2*x) by rw [eq_div_iff a.ne']; linarith]
  field_simp; ring

theorem tanh_sizes {x : ℝ} (h : 0 < x) : 0 < tanh x ∧ tanh x ≤ x ∧ tanh x^2 ≤ x^2 := by
  have a := Tanhf.positive h
  have b := Tanhf.below h.le
  exact ⟨a, b, by gcongr⟩

theorem tanh_low {x : ℝ} (h : 0 ≤ x) : x - x^3/3 ≤ tanh x := by
  have d (y : ℝ) : HasDerivAt (fun x => tanh x - x + x^3/3) (y^2 - tanh y^2) y := by
    have a : HasDerivAt (fun x : ℝ => tanh x - x + x^3/3) _ y :=
      ((tanh_has y).sub (hasDerivAt_id y)).add ((hasDerivAt_pow 3 y).div_const 3)
    exact a.congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub]; ring)
  have c := climb d (b := x) (fun y y0 _ => by linarith [(tanh_sizes y0).2.2]) h le_rfl
  rw [tanh_zero] at c
  norm_num at c; linarith

/-- `x^2/2 - x^4/12 ≤ log (cosh x) ≤ x^2/2`. -/
theorem above_square {x : ℝ} (h : 0 ≤ x) : x^2/2 - x^4/12 ≤ logcosh x := by
  have d (y : ℝ) : HasDerivAt (fun x => logcosh x - x^2/2 + x^4/12) (tanh y - (y - y^3/3)) y := by
    have a : HasDerivAt (fun x : ℝ => logcosh x - x^2/2 + x^4/12) _ y :=
      ((logcosh_has y).sub ((hasDerivAt_pow 2 y).div_const 2)).add ((hasDerivAt_pow 4 y).div_const 12)
    exact a.congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
  have c := climb d (b := x) (fun y y0 _ => by linarith [tanh_low y0.le]) h le_rfl
  rw [logcosh_zero] at c
  norm_num at c; linarith

theorem below_square {x : ℝ} (h : 0 ≤ x) : logcosh x ≤ x^2/2 := by
  have d (y : ℝ) : HasDerivAt (fun x => x^2/2 - logcosh x) (y - tanh y) y := by
    have a : HasDerivAt (fun x : ℝ => x^2/2 - logcosh x) _ y := ((hasDerivAt_pow 2 y).div_const 2).sub (logcosh_has y)
    exact a.congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
  have c := climb d (b := x) (fun y y0 _ => by linarith [(tanh_sizes y0).2.1]) h le_rfl
  rw [logcosh_zero] at c
  norm_num at c; linarith

/-! ### The series -/

/-- The first 8 terms of `log (cosh x)/x^2`, where `y` is `x^2`. -/
noncomputable def shape (y : ℝ) : ℝ := 1/2 - y/12 + y^2/45 - 17*y^3/2520 + 31*y^4/14175 - 691*y^5/935550 +
  10922*y^6/42567525 - 929569*y^7/10216206000

theorem shape_has (x : ℝ) : HasDerivAt (fun x => x*x*shape (x*x)) (x*Tanhf.head (x*x)) x := by
  have a : HasDerivAt (fun x : ℝ => x^2/2 - x^4/12 + x^6/45 - 17*x^8/2520 + 31*x^10/14175 - 691*x^12/935550 +
      10922*x^14/42567525 - 929569*x^16/10216206000) _ x :=
    ((((((((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 4 x).div_const 12)).add
      ((hasDerivAt_pow 6 x).div_const 45)).sub (((hasDerivAt_pow 8 x).const_mul 17).div_const 2520)).add
      (((hasDerivAt_pow 10 x).const_mul 31).div_const 14175)).sub
      (((hasDerivAt_pow 12 x).const_mul 691).div_const 935550)).add
      (((hasDerivAt_pow 14 x).const_mul 10922).div_const 42567525)).sub
      (((hasDerivAt_pow 16 x).const_mul 929569).div_const 10216206000)
  have e : (fun x : ℝ => x*x*shape (x*x)) = fun x : ℝ => x^2/2 - x^4/12 + x^6/45 - 17*x^8/2520 + 31*x^10/14175 -
      691*x^12/935550 + 10922*x^14/42567525 - 929569*x^16/10216206000 := by
    funext x; unfold shape; ring
  rw [e]
  refine a.congr_deriv ?_
  unfold Tanhf.head
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring

theorem shape_near {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/4) : |x*x*shape (x*x) - logcosh x| ≤ 0.000034*x^18 := by
  have go (σ : ℝ) (hσ : |σ| = 1) : σ*(x*x*shape (x*x) - logcosh x) ≤ 0.000034*x^18 := by
    have d (y : ℝ) : HasDerivAt (fun x => 0.000034*x^18 - σ*(x*x*shape (x*x) - logcosh x))
        (0.000612*y^17 - σ*(y*Tanhf.head (y*y) - tanh y)) y := by
      have a : HasDerivAt (fun x : ℝ => 0.000034*x^18 - σ*(x*x*shape (x*x) - logcosh x)) _ y :=
        ((hasDerivAt_pow 18 y).const_mul 0.000034).sub (((shape_has y).sub (logcosh_has y)).const_mul σ)
      exact a.congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub]; ring)
    have c := climb d (b := 1/4) (fun y y0 y1 => by
      have t := Tanhf.tanh_head y0 y1.le
      have b := le_abs_self (σ*(y*Tanhf.head (y*y) - tanh y))
      rw [abs_mul, hσ, one_mul] at b
      have e : y*(0.000595*(y*y)^8) = 0.000595*y^17 := by ring
      have p : 0 ≤ y^17 := by positivity
      linarith) h0 h1
    rw [logcosh_zero] at c
    norm_num at c ⊢; linarith
  have a := go 1 abs_one
  have b := go (-1) (by rw [abs_neg, abs_one])
  rw [abs_le]; constructor <;> linarith

/-- Two terms, with the third one as the error. -/
theorem two_terms {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1/4) : logcosh x ≤ x^2/2 - x^4/12 + x^6/45 := by
  have s := (abs_le.mp (shape_near h0 h1)).1
  obtain ⟨y, hy⟩ : ∃ y, y = x*x := ⟨_, rfl⟩
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have y1 : y ≤ 1/16 := by rw [hy]; calc x*x ≤ 1/4*(1/4) := by gcongr
                                     _ = _ := by norm_num
  have p (n : ℕ) : 0 ≤ y^n ∧ y^n ≤ 1 := ⟨by positivity, pow_le_one₀ y0 (by linarith)⟩
  have e : x*x*shape (x*x) + 0.000034*x^18 = x^2/2 - x^4/12 + x^6/45 -
      y^4*(17/2520 - 31*y/14175 + 691*y^2/935550 - 10922*y^3/42567525 + 929569*y^4/10216206000 - 0.000034*y^5) := by
    rw [← hy, show x^2 = y by rw [hy]; ring, show x^4 = y^2 by rw [hy]; ring, show x^6 = y^3 by rw [hy]; ring,
      show x^18 = y^9 by rw [hy]; ring]
    unfold shape; ring
  have q : 0 ≤ y^4*(17/2520 - 31*y/14175 + 691*y^2/935550 - 10922*y^3/42567525 + 929569*y^4/10216206000 - 0.000034*y^5) := by
    refine mul_nonneg (p 4).1 ?_
    norm_num
    linarith [(p 2).1, (p 3).2, (p 4).1, (p 5).2]
  linarith

/-! ### The makers -/

/-- Horner's scheme. -/
noncomputable def horner : List ℝ → ℝ → ℝ
  | [], _ => 0
  | a::l, v => a + v*horner l v

/-- The exact coefficients of `AsIf.Logcosh.coeffs`. -/
noncomputable def rats : List ℝ := [1/2, -1/12, 1/45, -17/2520, 31/14175, -691/935550]

theorem rats_near : List.Forall₂ (fun (c : ℤ) (r : ℝ) => |r*2^100 - c| ≤ 1) AsIf.Logcosh.coeffs rats := by
  unfold AsIf.Logcosh.coeffs rats
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))))) <;> norm_num [abs_le]

theorem truncated {X : ℝ} (h : |X| ≤ 1/8) : |X*X*horner rats (X*X) - logcosh X| ≤ X*X*(X*X)^6 := by
  have s := shape_near (abs_nonneg X) (h.trans (by norm_num))
  rw [logcosh_abs, abs_mul_abs_self, show |X|^18 = (|X| * |X|)^9 by ring, abs_mul_abs_self] at s
  have y0 : 0 ≤ X*X := mul_self_nonneg X
  have y1 : X*X ≤ 1/64 := by
    rw [← abs_mul_abs_self]
    calc |X| * |X| ≤ 1/8*(1/8) := by gcongr
      _ = _ := by norm_num
  generalize logcosh X = L at *
  generalize X*X = y at *
  have e : y*horner rats y - L = (y*shape y - L) - y*y^6*(10922/42567525 - 929569*y/10216206000) := by
    unfold rats shape; simp only [horner]; ring
  have p : 0 ≤ y*y^6 := by positivity
  have q : |y*y^6*(10922/42567525 - 929569*y/10216206000)| ≤ y*y^6*0.0004 := by
    rw [abs_mul, abs_of_nonneg p]; gcongr
    rw [abs_le]; norm_num; constructor <;> linarith
  have r : 0.000034*y^9 ≤ 0.001*(y*y^6) := by
    have : y^2 ≤ 1 := pow_le_one₀ y0 (by linarith)
    calc 0.000034*y^9 = 0.000034*(y*y^6)*y^2 := by ring
      _ ≤ 0.001*(y*y^6)*1 := by gcongr; norm_num
      _ = _ := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  norm_num at s q r ⊢; linarith

section Makers
variable {R n : ℕ} {y v : ℝ}

theorem series_is {q : Near} (h : |y| ≤ R/2^80) (hR : R ≤ 2^79) (hq : Is y q v) {l : List ℤ} {a : List ℝ}
    (near : List.Forall₂ (fun (c : ℤ) (r : ℝ) => |r*2^100 - c| ≤ 1) l a) :
    ∀ {f : Near → Bool}, AsIf.Logcosh.series R n q l f = true → ∃ p, Is y p (horner a v) ∧ f p = true := by
  induction near with
  | nil =>
    intro f ok
    exact ⟨⟨[], 0⟩, by unfold Is; simp [line, horner], ok⟩
  | @cons c r l a e _ ih =>
    intro f ok
    rw [AsIf.Logcosh.series] at ok
    obtain ⟨p, hp, ok⟩ := ih ok
    obtain ⟨t, ht, ok⟩ := mul_is h hR hq hp ok
    rw [hold_eq] at ok
    refine ⟨_, ?_, ok⟩
    have e := abs_le.mp e
    unfold Is at ht ⊢
    have ht := abs_le.mp ht
    dsimp only
    rw [line_add, horner, abs_le]
    simp only [line, mul_zero, add_zero]
    push_cast
    rw [add_mul]
    constructor <;> linarith [e.1, e.2, ht.1, ht.2]

/-- The maker below `2^-8`. -/
theorem small_makes (n h : ℕ) : Makes (AsIf.Logcosh.smallAt n h) (fun _ => True) logcosh := by
  intro R z f hR ok y hy _
  have y1 : |y| ≤ 1 := (small_of hy hR).trans (by norm_num)
  unfold AsIf.Logcosh.smallAt at ok
  rw [hold_eq] at ok
  obtain ⟨X, hX⟩ : ∃ X, X = (z:ℝ)/2^80 + y := ⟨_, rfl⟩
  rw [← hX]
  have hw : Is y ⟨[z*((2^(20+h) : ℕ) : ℤ), ((2^(100+h) : ℕ) : ℤ)], 0⟩ (2^h*X) := by
    unfold Is
    simp only [line]
    rw [hX]; push_cast
    rw [show (2:ℝ)^h*(z/2^80 + y)*2^100 - (z*2^(20+h) + y*(2^(100+h) + y*0)) = 0 by rw [pow_add, pow_add]; ring]
    simp
  obtain ⟨s, hs, ok⟩ := mul_is hy hR hw hw ok
  rw [hold_eq, forceNat_eq, Bool.and_eq_true, Nat.ble_eq] at ok
  obtain ⟨room, ok⟩ := ok
  have H : (0:ℝ) < 2^h := by positivity
  have P : (2:ℝ)^(-((2*h : ℕ) : ℤ)) = 1/(2^h*2^h) := by rw [zpow_neg, zpow_natCast, one_div, two_mul, pow_add]
  have hq := shift_is (k := -((2*h : ℕ) : ℤ)) (by omega) y1 hs
  rw [show 2^h*X*(2^h*X)*(2:ℝ)^(-((2*h : ℕ) : ℤ)) = X*X by rw [P]; field_simp] at hq
  change Is y (shift (-((2*h : ℕ) : ℤ)) s) (X*X) at hq
  obtain ⟨b, hb⟩ : ∃ b, b = norm R (shift (-((2*h : ℕ) : ℤ)) s).p + (shift (-((2*h : ℕ) : ℤ)) s).e := ⟨_, rfl⟩
  rw [← hb] at room ok
  have qs := size_of hy hq hb
  have ss := size_of hy hs rfl
  obtain ⟨p, hp, ok⟩ := series_is hy hR hq rats_near ok
  obtain ⟨r, hr, ok⟩ := mul_is hy hR hs hp ok
  rw [hold_eq] at ok
  refine ⟨_, _, ?_, ok⟩
  have y0 : 0 ≤ X*X := mul_self_nonneg X
  rw [abs_of_nonneg y0] at qs
  have x8 : |X| ≤ 1/8 := by
    have c : (b:ℝ) ≤ ((2^94 : ℕ) : ℝ) := by exact_mod_cast room
    have c : |X| * |X| ≤ 1/8*(1/8) := by
      rw [abs_mul_abs_self]
      refine qs.trans ?_
      rw [div_le_iff₀ (by positivity)]; exact c.trans (by norm_num)
    by_contra m
    have := mul_lt_mul'' (not_le.mp m) (not_le.mp m) (by norm_num) (by norm_num)
    linarith
  have t := truncated x8
  have g := floor_div (a := (norm R s.p + s.e)*b^6) (b := 2^600) (Nat.pow_pos (by decide))
  obtain ⟨N, hN⟩ : ∃ N, N = norm R s.p + s.e := ⟨_, rfl⟩
  rw [← hN] at ss g ⊢
  have e : logcosh X/(2:ℝ)^(-((2*h : ℕ) : ℤ)) = logcosh X*(2^h*2^h) := by rw [P]; field_simp
  have w0 : 0 ≤ 2^h*X*(2^h*X) := mul_self_nonneg _
  rw [abs_of_nonneg w0] at ss
  have rem : |(2^h*X*(2^h*X)*horner rats (X*X) - logcosh X*(2^h*2^h))*2^100| ≤ ((N*b^6 : ℕ) : ℝ)/((2^600 : ℕ) : ℝ) := by
    rw [show (2^h*X*(2^h*X)*horner rats (X*X) - logcosh X*(2^h*2^h))*2^100 =
      2^h*2^h*(X*X*horner rats (X*X) - logcosh X)*2^100 by ring, abs_mul, abs_mul,
      abs_of_pos (show (0:ℝ) < 2^h*2^h by positivity), abs_of_pos (show (0:ℝ) < 2^100 by positivity)]
    calc 2^h*2^h*|X*X*horner rats (X*X) - logcosh X| * 2^100 ≤ 2^h*2^h*(X*X*(X*X)^6)*2^100 := by gcongr
      _ = 2^h*X*(2^h*X)*(X*X)^6*2^100 := by ring
      _ ≤ (N:ℝ)/2^100*((b:ℝ)/2^100)^6*2^100 := by gcongr
      _ = _ := by
        push_cast
        rw [div_pow, ← pow_mul]
        field_simp; norm_num
  have rem := abs_le.mp (rem.trans g)
  unfold Is at hr ⊢
  have hr := abs_le.mp hr
  dsimp only
  rw [e, abs_le]
  push_cast at rem ⊢
  constructor <;> linarith [rem.1, rem.2, hr.1, hr.2]

theorem double_argument (z : ℤ) (y : ℝ) :
    Is y ⟨[-(z*((2^21 : ℕ) : ℤ)), -((2^101 : ℕ) : ℤ)], 0⟩ (-(2*(z/2^80 + y))) := by
  unfold Is
  simp only [line]
  push_cast
  exact (abs_eq_zero.mpr (by ring)).le

theorem less_is (z : ℤ) (y : ℝ) : Is y ⟨[z*((2^20 : ℕ) : ℤ) - ln2N, ((2^100 : ℕ) : ℤ)], 2⟩ (z/2^80 + y - log 2) := by
  have l := ln2N_near
  unfold Is
  simp only [line]
  push_cast at l ⊢
  rw [abs_le] at l ⊢
  constructor <;> linarith [l.1, l.2]

/-- The maker from `2^-8` on. -/
theorem wide_makes (n d l : ℕ) : Makes (AsIf.Logcosh.wideAt n d l) (fun _ => True) logcosh := by
  intro R z f hR h y hy _
  have y1 : |y| ≤ 1 := (small_of hy hR).trans (by norm_num)
  unfold AsIf.Logcosh.wideAt at h
  obtain ⟨U, k, hU, h⟩ := exp_is hy hR (double_argument z y) h
  rw [Bool.and_eq_true, decide_eq_true_eq, hold_eq] at h
  obtain ⟨k0, h⟩ := h
  have sh := shift_is k0 y1 hU
  rw [show exp (-(2*(z/2^80 + y)))/2^k*2^k = exp (-(2*(z/2^80 + y))) by field_simp] at sh
  obtain ⟨u, hu, h⟩ := add_is (one_is y) sh h
  obtain ⟨-, L, hL, h⟩ := log_is hy hR hu h
  obtain ⟨F, hF, h⟩ := add_is (less_is z y) hL h
  refine ⟨F, 0, ?_, h⟩
  rw [zpow_zero, div_one, split]; exact hF

theorem make_makes (g n d l : ℕ) : Makes (AsIf.Logcosh.makeAt g n d l) (fun _ => True) logcosh := by
  unfold AsIf.Logcosh.makeAt
  cases Nat.ble 32 g
  · exact wide_makes n d l
  · exact small_makes n (g-23)

/-- The maker for single inputs. -/
theorem point_makes (g : ℕ) : Makes (AsIf.Logcosh.pointAt g) (fun _ => True) logcosh := by
  intro R z f hR h y hy d
  obtain ⟨m, k, hm, ok⟩ := make_makes g 1 12 14 R z _ hR h y hy d
  have a : |logcosh (z/2^80 + y)/2^k*2^200 - line (scaleP ((2^100 : ℕ) : ℤ) m.p) y| ≤ (m.e:ℝ)*2^100 := by
    rw [line_scale, show logcosh (z/2^80 + y)/2^k*2^200 - (((2^100 : ℕ) : ℤ) : ℝ)*line m.p y =
      (logcosh (z/2^80 + y)/2^k*2^100 - line m.p y)*2^100 by push_cast; ring, abs_mul, abs_of_pos (show (0:ℝ) < 2^100 by positivity)]
    exact mul_le_mul_of_nonneg_right hm (by positivity)
  obtain ⟨m', hm', ok⟩ := trim_is hy hR a ok
  exact ⟨m', k, hm', ok⟩

end Makers

/-! ### Below `2^-13` -/

/-- The computed value is `a^2/2 - a^4/12` with a small error in the second term. -/
theorem low_value {a : W} (h1 : 0x34000000 ≤ a.toNat) (h2 : a.toNat < 0x39000000) : ∃ V : ℝ, Nearest V (AsIf.Logcosh.low a) ∧
    |V - logcosh (real a)| ≤ 4.6/2^24*(real a^4/12) + real a^6/45 := by
  obtain ⟨pos, square, up⟩ := Coshm1.small_word (a := a) (by omega) (by omega) h2
  have x13 : real a ≤ 1/2^13 := Coshm1.power_bound up (by omega)
  have ra : ((Real32.rv a : ℚ) : ℝ) = real a := real_rv a
  have unit := Coshm1.unit_split (e := a.toNat/2^23) (by omega)
  have lc := AsIf.Logcosh.low_code (a := a) (by omega) (by omega)
  dsimp only at lc
  obtain ⟨T, code, -, c3⟩ := lc
  have N := nearest_code code
  have w := cast_within (c3 (by omega))
  have lo := above_square pos.le
  have hi := two_terms pos.le (x13.trans (by norm_num))
  generalize (2^23 + a.toNat % 2^23)*(2^23 + a.toNat % 2^23) = S at *
  push_cast at w
  rw [ra] at w
  rw [← unit] at square
  generalize (2:ℝ)^0/2^(255-2*(a.toNat/2^23)) = K at *
  generalize real a = x at *
  refine ⟨_, N, ?_⟩
  have K0 : 0 ≤ K := by
    by_contra n
    have : (S:ℝ)*(K/2^149*2^103) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (not_le.mp n).le (by positivity)) (by positivity))
    have : 0 < x*x := by positivity
    linarith
  obtain ⟨D, hD⟩ : ∃ D, D = ((T:ℝ) - 2^103*S)/2^149 := ⟨_, rfl⟩
  have eV : (T:ℝ)/2^149*K = x*x/2 + D*K := by rw [square, hD]; ring
  have eQ : x*x*((S:ℝ)/2^46)/6*K = x^4/12 := by
    calc _ = x*x/6*(S*(K/2^149*2^103)) := by ring
      _ = x*x/6*(x*x/2) := by rw [← square]
      _ = _ := by ring
  have w' : |D*K + x^4/12| ≤ 4.6/2^24*(x^4/12) := by
    rw [← eQ, ← add_mul, abs_mul, abs_of_nonneg K0]
    calc _ ≤ 46/10/2^24*(x*x*((S:ℝ)/2^46)/6)*K := by
          gcongr; rw [hD]; exact le_trans (le_of_eq (by congr 1; ring)) w
      _ = _ := by ring
  have w' := abs_le.mp w'
  rw [eV, abs_le]
  constructor <;> linarith [w'.1, w'.2, show x^2 = x*x by ring, show 0 ≤ x^6 by positivity]

/-- `2^-75 ≤ a < 2^-23`: the computed value and the function lie between the same two midpoints. -/
theorem exact_rounds {a : W} (h1 : 0x1a000000 ≤ a.toNat) (h2 : a.toNat < 0x34000000) :
    Nearest (logcosh (real a)) (AsIf.Logcosh.low a) := by
  obtain ⟨pos, square, up⟩ := Coshm1.small_word (a := a) (by omega) h1 (by omega)
  have x23 : real a ≤ 1/2^23 := Coshm1.power_bound up (by omega)
  have unit := Coshm1.unit_split (e := a.toNat/2^23) (by omega)
  have lc := AsIf.Logcosh.low_code (a := a) (by omega) (by omega)
  dsimp only at lc
  obtain ⟨T, code, c1, -⟩ := lc
  have N := nearest_code code
  obtain ⟨t1, t2⟩ := c1 (by omega)
  have s1 : 2^46 ≤ (2^23 + a.toNat % 2^23)*(2^23 + a.toNat % 2^23) := by
    calc 2^46 = 2^23*2^23 := by norm_num
      _ ≤ _ := Nat.mul_le_mul (by omega) (by omega)
  have s2 : (2^23 + a.toNat % 2^23)*(2^23 + a.toNat % 2^23) ≤ 2^48 := by
    calc _ ≤ 2^24*2^24 := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by norm_num
  have e2 : a.toNat/2^23 < 104 := by omega
  -- The midpoints, in units of `2U`.
  have lat (i : ℕ) : (∃ n : ℕ, cut i = ((2*n : ℕ) : ℝ)*(2^(2*(a.toNat/2^23))/2^301)) ∨
      cut i < 2^25*(2^(2*(a.toNat/2^23))/2^301) := by
    have c : cut i = ((mid i*2^151 : ℕ) : ℝ)/2^301 := by
      unfold cut
      rw [show (2:ℝ)^301 = 2^150*2^151 by rw [← pow_add]]; push_cast; field_simp; norm_num
    rcases AsIf.Logcosh.small_lattice i (a.toNat/2^23) with ⟨n, h⟩ | h
    · left; refine ⟨n, ?_⟩; rw [c, h, pow_succ]; push_cast; ring
    · right
      rw [c, ← mul_div_assoc]
      refine div_lt_div_of_pos_right ?_ (by positivity)
      exact_mod_cast h
  have lo := above_square pos.le
  have hi := two_terms pos.le (x23.trans (by norm_num))
  generalize (2^23 + a.toNat % 2^23)*(2^23 + a.toNat % 2^23) = S at *
  generalize a.toNat/2^23 = e at *
  have hT : (T:ℝ)/2^149*(2^0/2^(255-2*e)) = (T:ℝ)/2^103*(2^(2*e)/2^301) := by rw [← unit]; field_simp
  rw [hT] at N
  have U0 : (0:ℝ) < 2^(2*e)/2^301 := by positivity
  generalize (2:ℝ)^(2*e)/2^301 = U at *
  generalize AsIf.Logcosh.low a = w at *
  have Sr1 : (2^46:ℝ) ≤ S := by exact_mod_cast s1
  have Sr2 : (S:ℝ) ≤ 2^48 := by exact_mod_cast s2
  -- The function is in the unit below `S*U`.
  have x4 : real a^4/12 < U := by
    have x46 : real a*real a ≤ 1/2^46 := by
      calc _ ≤ 1/2^23*(1/2^23 : ℝ) := by gcongr
        _ = _ := by norm_num
    calc real a^4/12 = real a*real a*(real a*real a/2)/6 := by ring
      _ ≤ 1/2^46*(S*U)/6 := by rw [square]; gcongr
      _ ≤ 1/2^46*(2^48*U)/6 := by gcongr
      _ = 4/6*U := by norm_num; ring
      _ < U := by linarith
  have L1 : (S:ℝ)*U - U < logcosh (real a) := by
    rw [← square]; linarith [show real a^2 = real a*real a by ring]
  have L2 : logcosh (real a) < S*U := by
    have p4 : 0 < real a^4 := by positivity
    have p6 : real a^6 ≤ 1*real a^4 := by
      rw [show real a^6 = real a^2*real a^4 by ring]; gcongr
      exact pow_le_one₀ pos.le (x23.trans (by norm_num))
    rw [← square]; linarith [show real a^2 = real a*real a by ring]
  have V2 : (T:ℝ)/2^103*U < S*U := by
    have : (T:ℝ) < 2^103*S := by exact_mod_cast t1
    gcongr
    rw [div_lt_iff₀ (by positivity)]; linarith
  have V1 (n : ℕ) (h : 2*n < S) : ((2*n : ℕ) : ℝ)*U < (T:ℝ)/2^103*U := by
    have a := t2 n (by
      calc n*2^104 = 2^103*(2*n) := by rw [show 2^104 = 2^103*2 by norm_num]; ring
        _ < 2^103*S := Nat.mul_lt_mul_of_pos_left h (by norm_num))
    have a : ((n*2^104 : ℕ) : ℝ) < T := by exact_mod_cast a
    gcongr
    rw [lt_div_iff₀ (by positivity)]
    refine lt_of_eq_of_lt ?_ a
    push_cast; ring
  refine ⟨N.1, fun i hi => (N.2 i hi).trans ?_⟩
  have key : (cut i < (T:ℝ)/2^103*U ∧ cut i < logcosh (real a)) ∨ ((T:ℝ)/2^103*U < cut i ∧ logcosh (real a) < cut i) := by
    have below (n : ℕ) (h : 2*n < S) : ((2*n : ℕ) : ℝ)*U < logcosh (real a) := by
      have : ((2*n : ℕ) : ℝ) + 1 ≤ S := by exact_mod_cast h
      have := mul_le_mul_of_nonneg_right this U0.le
      rw [add_mul, one_mul] at this; linarith
    rcases lat i with ⟨n, c⟩ | c
    · rcases Nat.lt_or_ge (2*n) S with h | h
      · left; rw [c]; exact ⟨V1 n h, below n h⟩
      · right
        have : (S:ℝ) ≤ ((2*n : ℕ) : ℝ) := by exact_mod_cast h
        have := mul_le_mul_of_nonneg_right this U0.le
        rw [c]; constructor <;> linarith
    · left
      have h : 2*2^24 < S := lt_of_lt_of_le (by norm_num) s1
      have e : ((2*2^24 : ℕ) : ℝ) = 2^25 := by norm_num
      have a := V1 (2^24) h
      have b := below (2^24) h
      rw [e] at a b
      exact ⟨c.trans a, c.trans b⟩
  rcases key with ⟨a, b⟩ | ⟨a, b⟩
  · simp [a, b]
  · simp [not_lt.mpr a.le, not_lt.mpr b.le, a.ne', b.ne']

/-! ### Up to `1/8` -/

theorem sizes_near {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1/16) : |poly AsIf.Logcosh.sizes (-y) - shape y| ≤ 1/2^90 := by
  have p (n : ℕ) : 0 ≤ y^n ∧ y^n ≤ 1 := ⟨by positivity, pow_le_one₀ h0 (by linarith)⟩
  have p1 := p 1
  rw [pow_one] at p1
  have p2 := p 2
  have p3 := p 3
  have p4 := p 4
  have p5 := p 5
  have p6 := p 6
  have p7 := p 7
  have e : poly AsIf.Logcosh.sizes (-y) - shape y = (633825300114114700748351602688/2^100 - 1/2) +
      (105637550019019116791391933781/2^100 - 1/12)*(-y) + (28170013338405097811037849008/2^100 - 1/45)*y^2 +
      (8551611192015833264065061306/2^100 - 17/2520)*(-y^3) + (2772287026954152482991026410/2^100 - 31/14175)*y^4 +
      (936290486620390696845942937/2^100 - 691/935550)*(-y^5) + (325254518689839766891474015/2^100 - 10922/42567525)*y^6 +
      (115343083411156252773278936/2^100 - 929569/10216206000)*(-y^7) := by
    unfold shape
    simp only [AsIf.Logcosh.sizes, poly]
    push_cast; ring
  rw [e, abs_le]
  norm_num
  constructor <;> linarith [p1.1, p1.2, p2.1, p2.2, p3.1, p3.2, p4.1, p4.2, p5.1, p5.2, p6.1, p6.2, p7.1, p7.2]

/-- The computed value for `2^-13 ≤ a ≤ 1/8`. -/
theorem near_value {a : W} (fa : finite a) (lo : 2^136 ≤ (val a).natAbs) (hi : (val a).natAbs ≤ 2^146) (pos : 0 < real a)
    (x8 : real a ≤ 1/8) : ∃ V : ℝ, Nearest V (AsIf.Logcosh.near a) ∧ |V - logcosh (real a)| ≤ 10.7/2^48*(real a*real a) := by
  have ra : ((Real32.rv a : ℚ) : ℝ) = real a := real_rv a
  obtain ⟨S, code, near⟩ := AsIf.Logcosh.near_sum fa lo hi
  have near := cast_within near
  push_cast at near
  rw [poly_cast] at near
  push_cast at near
  rw [ra] at near
  have N := nearest_code code
  rw [pow_zero, div_one, mul_one] at N
  refine ⟨_, N, ?_⟩
  have s := shape_near pos.le (x8.trans (by norm_num))
  have sq0 : 0 < real a*real a := by positivity
  have sq1 : real a*real a ≤ 1/64 := by
    calc _ ≤ 1/8*(1/8 : ℝ) := by gcongr
      _ = _ := by norm_num
  have c := sizes_near sq0.le (sq1.trans (by norm_num))
  have t : 0.000034*real a^18 ≤ 1/2^60*(real a*real a) := by
    rw [show real a^18 = (real a*real a)^8*(real a*real a) by ring, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ sq0.le
    calc 0.000034*(real a*real a)^8 ≤ 0.000034*(1/64)^8 := by gcongr
      _ ≤ _ := by norm_num
  generalize real a*real a = y at *
  have d : |y*(poly AsIf.Logcosh.sizes (-y) - shape y)| ≤ y*(1/2^90) := by
    rw [abs_mul, abs_of_pos sq0]; gcongr
  rw [mul_sub] at d
  have a1 := abs_le.mp near
  have a2 := abs_le.mp s
  have a3 := abs_le.mp d
  rw [abs_le]
  norm_num at a1 a2 a3 t ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-! ### `a - ln 2` -/

theorem ln2_parts : (finite 0xbf317218#32 ∧ real 0xbf317218#32 = -11629080/2^24) ∧
    (finite 0x3102e308#32 ∧ real 0x3102e308#32 = 8577800/2^52) ∧
    |real 0xbf317218#32 + real 0x3102e308#32 + log 2| ≤ 0.07/2^48 := by
  have c1 : real 0xbf317218#32 = -11629080/2^24 :=
    (real_const (q := -11629080/2^24) (by decide +kernel)).trans (by push_cast; norm_num)
  have c2 : real 0x3102e308#32 = 8577800/2^52 :=
    (real_const (q := 8577800/2^52) (by decide +kernel)).trans (by push_cast; norm_num)
  refine ⟨⟨by unfold finite; decide, c1⟩, ⟨by unfold finite; decide, c2⟩, ?_⟩
  have w := ln2_words.err
  have l := ln2_bounds
  have d : dv ⟨0x3f317218#32, 0xb102e308#32⟩ = -(real 0xbf317218#32 + real 0x3102e308#32) := by
    unfold dv; dsimp only
    rw [show 0xbf317218#32 = fneg 0x3f317218#32 by decide, show 0x3102e308#32 = fneg 0xb102e308#32 by decide,
      Softsign.real_neg, Softsign.real_neg]; ring
  rw [d, abs_of_pos (by linarith : 0 < log 2)] at w
  rw [show real 0xbf317218#32 + real 0x3102e308#32 + log 2 = -(-(real 0xbf317218#32 + real 0x3102e308#32) - log 2) by ring,
    abs_neg]
  refine w.trans ?_
  norm_num at l ⊢; linarith

theorem less_near {a : W} (fa : finite a) (lo : 1/8 ≤ real a) (hi : real a ≤ 2^25) : Softsign.Ok (AsIf.Logcosh.less a) ∧
    |dv (AsIf.Logcosh.less a) - (real a - log 2)| ≤ (2.01*|real a - log 2| + 0.2)/2^48 := by
  obtain ⟨⟨f1, e1⟩, ⟨f2, e2⟩, e3⟩ := ln2_parts
  have T : (0:ℝ) < 2^149 := by positivity
  have l0 := abs_nonneg (real a - log 2)
  have e3' := abs_le.mp e3
  by_cases c : 0x3f317218 - 140 ≤ a.toNat ∧ a.toNat ≤ 0x3f317218 + 140
  · have ok := AsIf.Logcosh.less_exact (i := a.toNat - (0x3f317218 - 140)) (by omega)
    rw [show BitVec.ofNat 32 (0x3f317218 - 140 + (a.toNat - (0x3f317218 - 140))) = a from
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; have := a.isLt; omega)] at ok
    simp only [AsIf.Logcosh.exactPair, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨g1, g2⟩, sm⟩, sum⟩ := ok
    refine ⟨⟨g1, g2, by unfold real; exact Softsign.natAbs_real sm⟩, ?_⟩
    have e : dv (AsIf.Logcosh.less a) = real a + real 0xbf317218#32 + real 0x3102e308#32 := by
      unfold dv real
      rw [← add_div, ← add_div, ← add_div]
      congr 1
      exact_mod_cast sum
    rw [e, show real a + real 0xbf317218#32 + real 0x3102e308#32 - (real a - log 2) =
      real 0xbf317218#32 + real 0x3102e308#32 + log 2 by ring]
    refine e3.trans ?_
    gcongr; linarith
  · -- The first difference is large enough.
    have big : 141/2^24 ≤ |real a + real 0xbf317218#32| := by
      have cd := val_code a
      have pos : 0 < val a := by
        have : 0 < real a := by linarith
        unfold real at this; rw [lt_div_iff₀ T, zero_mul] at this; exact_mod_cast this
      have s : a.toNat < 2^31 := by
        by_contra n
        have := cd.2.2 (not_lt.mp n); omega
      rw [Nat.mod_eq_of_lt s] at cd
      have v : val a = (value F.n a.toNat : ℤ) := by have := cd.2.1 s; omega
      rw [e1]
      rcases Nat.lt_or_ge a.toNat (0x3f317218 - 140) with h | h
      · have m : value F.n a.toNat ≤ value F.n (0x3f317218 - 141) := value_le.mpr (by omega)
        rw [show value F.n (0x3f317218 - 141) = (11629080 - 141)*2^125 by decide +kernel] at m
        have m : (val a : ℝ) ≤ ((((11629080 - 141)*2^125 : ℕ) : ℤ) : ℝ) := by rw [v]; exact_mod_cast m
        have : real a ≤ (11629080 - 141)/2^24 := by
          unfold real; rw [div_le_iff₀ T]; exact m.trans (by push_cast; norm_num)
        rw [abs_of_nonpos (by norm_num at this ⊢; linarith)]; norm_num at this ⊢; linarith
      · have m : value F.n (0x3f317218 + 141) ≤ value F.n a.toNat := value_le.mpr (by omega)
        rw [show value F.n (0x3f317218 + 141) = (11629080 + 141)*2^125 by decide +kernel] at m
        have m : ((((11629080 + 141)*2^125 : ℕ) : ℤ) : ℝ) ≤ val a := by rw [v]; exact_mod_cast m
        have : (11629080 + 141)/2^24 ≤ real a := by
          unfold real; rw [le_div_iff₀ T]; exact le_trans (by push_cast; norm_num) m
        rw [abs_of_nonneg (by norm_num at this ⊢; linarith)]; norm_num at this ⊢; linarith
    have z : real (0x00000000#32) = 0 := Asin.zero_word.2
    have r := Asin.df_add_real (r := ⟨a, 0x00000000#32⟩) (s := ⟨0xbf317218#32, 0x3102e308#32⟩) (L := 1.9047/10^9) fa zero_word.1 f1 f2
      (by dsimp only; rw [z, e2, abs_zero, abs_of_pos (by positivity)]; norm_num)
      (by dsimp only; norm_num [-abs_nonneg] at big ⊢; linarith)
      (by dsimp only; rw [e1, abs_of_pos (by linarith), abs_of_neg (by norm_num)]; norm_num at hi ⊢; linarith)
    obtain ⟨o, near⟩ := r
    refine ⟨o, ?_⟩
    change |dv (AsIf.Logcosh.less a) - _| ≤ _ at near
    have d1 : dv ⟨a, 0x00000000#32⟩ = real a := by unfold dv; dsimp only; rw [z, add_zero]
    have d2 : dv ⟨0xbf317218#32, 0x3102e308#32⟩ = real 0xbf317218#32 + real 0x3102e308#32 := rfl
    rw [d1, d2] at near
    dsimp only at near
    have size : |real a + real 0xbf317218#32| ≤ |real a - log 2| + 1/2^28 := by
      have t := abs_add_le (real a - log 2) (real 0xbf317218#32 + log 2)
      rw [show real a - log 2 + (real 0xbf317218#32 + log 2) = real a + real 0xbf317218#32 by ring] at t
      have : |real 0xbf317218#32 + log 2| ≤ 1/2^28 := by
        rw [e2] at e3'; rw [abs_le]; norm_num at e3' ⊢; constructor <;> linarith [e3'.1, e3'.2]
      linarith
    have near := abs_le.mp near
    rw [abs_le]
    norm_num [-abs_nonneg] at near size e3' ⊢
    constructor <;> linarith [near.1, near.2]

/-! ### `log (1 + e)` -/

theorem reduced_eq (m : DF) (c : W) : AsIf.Logcosh.reduced m c = AsIf.Softplus.reduced m c := rfl

/-- **`asif_lgamma_log_df_pos`** of a pair `y` in `[1, 2)`. -/
theorem table_value {y : DF} (o : Softsign.Ok y) (lo : 1 ≤ real y.hi) (hi : real y.hi < 2) (big : 1/2^7 ≤ log (dv y)) :
    Softsign.Ok (asif_lgamma_log_df_pos y) ∧ |dv (asif_lgamma_log_df_pos y) - log (dv y)| ≤ 12.9/2^48 := by
  have sm := o.small
  rw [abs_of_pos (by linarith : 0 < real y.hi)] at sm
  have ylo : |real y.lo| ≤ 1/2^23 := by norm_num at sm ⊢; linarith
  have ylo' := abs_le.mp ylo
  have dy : dv y = real y.hi + real y.lo := rfl
  obtain ⟨m, m23, code, hm⟩ := fields_of o.hi lo hi
  obtain ⟨fl, el⟩ := times_one o.lo
  have j65 : (m+2^16)/2^17 < 65 := by omega
  obtain ⟨fc, -, -, vc, -, -, -, -, -, -, -⟩ := AsIf.Log2.cell j65
  obtain ⟨I1, I2⟩ := Log.reciprocal_range _ j65
  have tab := Log.table_near j65
  have nc := AsIf.Softplus.near_center m23
  rw [AsIf.Logcosh.log_low code m23, reduced_eq]
  have rest := fun (z : DF) (hz : LogTools.Inside [z.hi, z.lo] AsIf.Logf.small) => AsIf.Logcosh.rest_near hz j65
  dsimp only at rest
  rw [Logf.centers_eq _ j65] at rest
  generalize (m+2^16)/2^17 = j at *
  have rc : real (ASIF_LOG2_INVC.getD j 0) = ((AsIf.Log2.reciprocals.getD j 0 : ℕ) : ℝ)/256 := by
    refine Asin.of_val vc ?_
    push_cast; norm_num; ring
  generalize ASIF_LOG2_INVC.getD j 0 = c at *
  generalize AsIf.Log2.reciprocals.getD j 0 = I at *
  have I1 : (128:ℝ) ≤ I := by exact_mod_cast I1
  have I2 : (I:ℝ) ≤ 256 := by exact_mod_cast I2
  have near : |real y.hi*((I:ℝ)/256) - 1| ≤ 77/2^13 - 1/2^19 := by
    have h : |((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)| ≤ 77*2^18 - 2^12 := by
      rw [Int.abs_eq_natAbs]; exact (Int.ofNat_le.mpr nc).trans (by norm_num)
    have h : |((((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)) : ℝ)| ≤ 77*2^18 - 2^12 := by exact_mod_cast h
    rw [show real y.hi*((I:ℝ)/256) - 1 = ((((((2^23+m)*I : ℕ) : ℤ) - 2^31 : ℤ)) : ℝ)/2^31 by
      rw [hm]; push_cast; field_simp; ring, abs_div, abs_of_pos (show (0:ℝ) < 2^31 by positivity),
      div_le_iff₀ (by positivity)]
    exact h.trans (by norm_num)
  have ol : Softsign.Ok ⟨y.hi, fmul y.lo 0x3f800000#32⟩ := ⟨o.hi, fl, by dsimp only; rw [el]; exact o.small⟩
  obtain ⟨z1, z2, z3, z4, z5⟩ := reduced_real ol rfl fc rc lo hi.le (by linarith) (by linarith) near
  generalize AsIf.Softplus.reduced ⟨y.hi, fmul y.lo 0x3f800000#32⟩ c = z at *
  rw [el, ← dy] at z5
  have C0 : (0:ℝ) < I/256 := by linarith
  have n1 := abs_le.mp near
  have lb : |real y.lo*((I:ℝ)/256)| ≤ 1/2^23 := by
    rw [abs_mul, abs_of_pos C0]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith)).trans ylo
  have lb := abs_le.mp lb
  have eX : dv y*((I:ℝ)/256) = real y.hi*(I/256) + real y.lo*(I/256) := by rw [dy, add_mul]
  have X1 : 0.9905 ≤ dv y*((I:ℝ)/256) := by
    rw [eX]; norm_num at n1 lb ⊢; linarith [n1.1, lb.1]
  have z5' := abs_le.mp z5
  have size : |dv z| ≤ 77/2^13 := by
    rw [abs_le]; norm_num at n1 lb z5' ⊢; constructor <;> linarith [z5'.1, z5'.2, n1.1, n1.2, lb.1, lb.2]
  obtain ⟨⟨S, w, eq, fS, fw, cw, cS⟩, near'⟩ := rest z (Softplus.inside_small z1 z2 z3 z4)
  generalize asif_df_add (AsIf.Logcosh.center j) (AsIf.Logcosh.logBody z) = r at *
  have U : (0:ℝ) < 2^160 := by positivity
  -- The table and the polynomial.
  have near' := within_real near'
  rw [Rat.cast_mul, unit_real, abs_mul, abs_of_pos U, Rat.cast_sub, Rat.cast_add, ← Softsign.real_rv, ← Softsign.real_rv,
    Rat.cast_add, Logf.ln_series, Rat.cast_add, ← Softsign.real_rv, ← Softsign.real_rv, Rat.cast_natCast,
    ← le_div_iff₀ U] at near'
  change |dv r - (Log.poly AsIf.Logf.coeffs (dv z) + _)| ≤ _ at near'
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat] at near'
  have g : (((107*2^108 + 5*2^108 + 10*2^108 : ℕ) : ℝ))/2^160 ≤ 7.63/2^48 := by push_cast; norm_num
  have a := abs_le.mp (near'.trans g)
  have p := abs_le.mp (Logf.ln_poly_near size)
  have t := abs_le.mp tab
  have cl := Log.log_close (B := 0.99) (by norm_num) (show 0.99 ≤ 1 + dv z by
      have := (abs_le.mp size).1; norm_num at this ⊢; linarith) (show 0.99 ≤ dv y*((I:ℝ)/256) by linarith)
    (show |1 + dv z - dv y*((I:ℝ)/256)| ≤ 104/10/2^49 by
      rwa [show 1 + dv z - dv y*((I:ℝ)/256) = dv z - (dv y*((I:ℝ)/256) - 1) by ring])
  have cl := abs_le.mp cl
  have total : log (dv y) = log (dv y*((I:ℝ)/256)) + -log ((I:ℝ)/256) := by
    rw [Real.log_mul (by rw [dy]; norm_num at ylo' ⊢; linarith [ylo'.1]) C0.ne']; ring
  have key : |dv r - log (dv y)| ≤ 12.9/2^48 := by
    rw [total, abs_le]
    norm_num at a p t cl ⊢
    constructor <;> linarith [a.1, a.2, p.1, p.2, t.1, t.2, cl.1, cl.2]
  refine ⟨?_, key⟩
  have big : 1/2^8 ≤ |dv r| := by
    refine le_trans ?_ (le_abs_self _)
    have := (abs_le.mp key).1
    norm_num at this big ⊢; linarith
  rw [eq] at big ⊢
  refine fast_ok fS fw ?_ ?_ big
  · have := within_real cw
    rw [Rat.cast_mul, unit_real, ← Softsign.real_rv, abs_mul, abs_of_pos U, ← le_div_iff₀ U] at this
    exact this.trans (by push_cast; norm_num)
  · have := within_real cS
    rw [Rat.cast_mul, unit_real, ← Softsign.real_rv, abs_mul, abs_of_pos U, ← le_div_iff₀ U] at this
    exact this.trans (by push_cast; norm_num)

/-- The slope of a polynomial with coefficients up to 1, for small arguments. -/
theorem poly_slope {l : List ℕ} (h : ∀ c ∈ l, c ≤ 2^100) {u v : ℝ} (hu : |u| ≤ 1/32) (hv : |v| ≤ 1/32) :
    |poly l v| ≤ 1.04 ∧ |poly l u - poly l v| ≤ 1.2*|u - v| := by
  induction l with
  | nil =>
    have z (w : ℝ) : poly ([] : List ℕ) w = 0 := by simp [poly]
    rw [z, z, _root_.sub_zero, abs_zero]; exact ⟨by norm_num, by positivity⟩
  | cons c l ih =>
    obtain ⟨p1, p2⟩ := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    have c1 : (c:ℝ) ≤ ((2^100 : ℕ) : ℝ) := by exact_mod_cast h c List.mem_cons_self
    have c2 : |(c:ℝ)/2^100| ≤ 1 := by
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; exact c1.trans (by norm_num)
    have d0 := abs_nonneg (u - v)
    simp only [poly]
    constructor
    · have a : |v*poly l v| ≤ 1/32*1.04 := by rw [abs_mul]; gcongr
      refine (abs_add_le _ _).trans ?_
      norm_num at a ⊢; linarith
    · rw [show (c:ℝ)/2^100 + u*poly l u - (c/2^100 + v*poly l v) =
        u*(poly l u - poly l v) + (u - v)*poly l v by ring]
      have a : |u*(poly l u - poly l v)| ≤ 1/32*(1.2*|u - v|) := by rw [abs_mul]; gcongr
      have b : |(u - v)*poly l v| ≤ |u - v| * 1.04 := by rw [abs_mul]; gcongr
      refine (abs_add_le _ _).trans ?_
      norm_num [-abs_nonneg] at a b ⊢; linarith

/-- The series of the logarithm for a small `E`. The term after the last coefficient is the largest part of the error. -/
theorem slopes_near {E : ℝ} (E0 : 0 ≤ E) (E1 : E ≤ 1/63) :
    |E*poly AsIf.Logcosh.slopes (-E) - log (1 + E)| ≤ 0.2/2^48*E := by
  have a : |(-E)| ≤ 1/63 := by rw [abs_neg, abs_of_nonneg E0]; exact E1
  have s := abs_log_sub_add_sum_range_le (show |(-E)| < 1 by linarith) 9
  rw [sub_neg_eq_add] at s
  have r : |(-E)|^(9+1)/(1 - |(-E)|) ≤ 0.02/2^48*E := by
    rw [abs_neg, abs_of_nonneg E0, div_le_iff₀ (by linarith)]
    calc E^(9+1) = E^9*E := by ring
      _ ≤ (1/63)^9*E := by gcongr
      _ ≤ 0.02/2^48*0.98*E := by gcongr; norm_num
      _ = 0.02/2^48*E*0.98 := by ring
      _ ≤ 0.02/2^48*E*(1 - E) := by gcongr; linarith
  have s := abs_le.mp (s.trans r)
  have p (n : ℕ) : 0 ≤ E*E^n ∧ E*E^n ≤ E := ⟨by positivity, mul_le_of_le_one_right E0 (pow_le_one₀ E0 (by linarith))⟩
  have p2 := p 2
  have p4 := p 4
  have p5 := p 5
  have p6 := p 6
  have p8 : 0 ≤ E*E^8 ∧ E*E^8/9 ≤ 0.127/2^48*E := by
    refine ⟨by positivity, ?_⟩
    calc E*E^8/9 ≤ E*(1/63)^8/9 := by gcongr
      _ = (1/63)^8/9*E := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) E0
  have e : E*poly AsIf.Logcosh.slopes (-E) - log (1 + E) =
      -(∑ i ∈ Finset.range 9, (-E)^(i+1)/(i+1) + log (1 + E)) - E*E^8/9 +
      ((422550200076076467165567735125/2^100 - 1/3)*(E*E^2) +
      (253530120045645880299340641075/2^100 - 1/5)*(E*E^4) + (211275100038038233582783867563/2^100 - 1/6)*(-(E*E^5)) +
      (181092942889747057356671886482/2^100 - 1/7)*(E*E^6)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, AsIf.Logcosh.slopes, poly]
    push_cast; ring
  rw [e, abs_le]
  norm_num at s p8 ⊢
  constructor <;> linarith [s.1, s.2, p2.1, p2.2, p4.1, p4.2, p5.1, p5.2, p6.1, p6.2, p8.1, p8.2]

theorem mag_test {h : W} (fh : finite h) : flt (fabsf h) 0x3c800000#32 = decide (|real h| < 1/2^6) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have fm : finite (h &&& 0x7fffffff#32) := AsIfReal.Hyp.mag_finite fh
  have c : real 0x3c800000#32 = 1/2^6 := (real_const (q := 1/2^6) (by decide +kernel)).trans (by push_cast; norm_num)
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ← Hypot1.real_mag, ← c]
  refine (AsIf.Exp.flt_iff fm (by unfold finite; decide)).trans ?_
  unfold real
  rw [div_lt_div_iff_of_pos_right T, Int.cast_lt]

/-- **The logarithm of `1 + E`**, with a relative error `ε`. -/
theorem log_value {e : DF} {E δ : ℝ} (he : Rel e E δ) (E0 : 1/2^55 ≤ E) (E1 : E ≤ 0.78) (d0 : 0 ≤ δ) (d1 : δ ≤ 100)
    (num : δ*E + 1.01*(E + 1 + E) ≤ 9.2*(E + 1)) :
    ∃ ε, Rel (AsIf.Logcosh.logPart e) (log (1 + E)) ε ∧ 0 ≤ ε ∧ ε ≤ 2^13 ∧ ε*log (1 + E) ≤ 22.12 := by
  have Ep : 0 < E := lt_of_lt_of_le (by positivity) E0
  have aE : |E| = E := abs_of_pos Ep
  have U1 := Softplus.log_lower Ep.le le_rfl
  have U2 : log (1 + E) ≤ E := by have := log_le_sub_one_of_pos (show 0 < 1 + E by linarith); linarith
  have U0 : 0 < log (1 + E) := lt_of_lt_of_le (by positivity) U1
  obtain ⟨H1, H2⟩ := he.hi (d1.trans (by norm_num))
  rw [aE] at H1 H2
  have err := he.err
  rw [aE] at err
  unfold AsIf.Logcosh.logPart
  rw [mag_test he.ok.hi]
  by_cases c : |real e.hi| < 1/2^6
  · rw [decide_eq_true c, cond_t]
    have E2 : E ≤ 1/63 := by norm_num [-abs_nonneg] at H1 c ⊢; linarith
    have lb := he.ok.small
    have within {w : W} {q : ℚ} (h : |real w| ≤ q) : Model.Within (Real32.rv w) q := by
      rw [Softsign.real_rv] at h; exact abs_le.mp (by exact_mod_cast h)
    obtain ⟨pr, sl⟩ := AsIf.Logcosh.slope_near he.ok.hi he.ok.lo (within (by push_cast; norm_num [-abs_nonneg] at c ⊢; linarith))
      (within (by push_cast; norm_num [-abs_nonneg] at c lb ⊢; linarith))
    have sl := cast_within sl
    push_cast at sl
    rw [poly_cast] at sl
    push_cast at sl
    simp only [← Softsign.real_rv] at sl
    change |dv (AsIf.Logcosh.slope e) - poly AsIf.Logcosh.slopes (-dv e)| ≤ _ at sl
    have small : ∀ c ∈ AsIf.Logcosh.slopes, c ≤ 2^100 := by decide +kernel
    have err2 : |dv e - E| ≤ 1.6/2^48 := by
      refine err.trans ?_
      calc δ/2^48*E ≤ 100/2^48*(1/63) := by gcongr
        _ ≤ _ := by norm_num
    have err2' := abs_le.mp err2
    have ps := (poly_slope small (u := -dv e) (v := -E)
      (by rw [abs_le]; norm_num at err2' ⊢; constructor <;> linarith [err2'.1, err2'.2])
      (by rw [abs_neg, aE]; linarith)).2
    rw [show -dv e - -E = -(dv e - E) by ring, abs_neg] at ps
    have sn := slopes_near Ep.le E2
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = dv (AsIf.Logcosh.slope e) := ⟨_, rfl⟩
    rw [← hQ] at sl
    have near : |log (1 + E) - Q*E| ≤ 17.9/2^48*E := by
      have t : |Q - poly AsIf.Logcosh.slopes (-E)| ≤ 17.6/2^48 := by
        have a := abs_add_le (Q - poly AsIf.Logcosh.slopes (-dv e))
          (poly AsIf.Logcosh.slopes (-dv e) - poly AsIf.Logcosh.slopes (-E))
        rw [sub_add_sub_cancel] at a
        norm_num [-abs_nonneg] at a sl ps err2 ⊢; linarith
      have a := abs_add_le (E*(Q - poly AsIf.Logcosh.slopes (-E)))
        (E*poly AsIf.Logcosh.slopes (-E) - log (1 + E))
      rw [show E*(Q - poly AsIf.Logcosh.slopes (-E)) + (E*poly AsIf.Logcosh.slopes (-E) - log (1 + E)) =
        -(log (1 + E) - Q*E) by ring, abs_neg, abs_mul, aE] at a
      have b := mul_le_mul_of_nonneg_left t Ep.le
      norm_num [-abs_nonneg] at a b sn ⊢; linarith
    have near' := abs_le.mp near
    have U3 : 0.99*E ≤ log (1 + E) := by
      refine le_trans ?_ U1
      rw [le_div_iff₀ (by linarith)]
      have : E*E ≤ E*(1/63) := by gcongr
      norm_num at this ⊢; linarith
    have QE1 : 0.98*E ≤ Q*E := by norm_num at near' ⊢; linarith [near'.2]
    have QE2 : Q*E ≤ 1.01*E := by norm_num at near' ⊢; linarith [near'.1]
    have aQ : |Q*E| = Q*E := abs_of_pos (by linarith)
    have R1 : Rel (AsIf.Logcosh.slope e) Q 0 :=
      ⟨⟨pr.hi, pr.lo, (pair_ratio pr).trans (le_of_eq (by ring))⟩, by rw [← hQ]; simp⟩
    have m := R1.mul (τ := 0 + δ + 6.002) he (by norm_num) (d1.trans (by norm_num)) (by rw [zero_mul]; positivity)
      (by rw [aQ]; norm_num at E0 ⊢; linarith) (by rw [aQ]; norm_num; linarith) le_rfl
    refine ⟨δ + 25, ?_, by linarith, by norm_num; linarith, ?_⟩
    · exact to_log (η := 17.9) (ρ := 1.02) m Ep U0 near (by linarith) (by norm_num) (by linarith) (by norm_num; linarith)
    · calc (δ + 25)*log (1 + E) ≤ (100 + 25)*(1/63) := by gcongr; exact U2.trans E2
        _ ≤ _ := by norm_num
  · rw [decide_eq_false c, cond_f]
    have c := not_lt.mp c
    have E2 : 1/65 ≤ E := by norm_num [-abs_nonneg] at H2 c ⊢; linarith
    obtain ⟨f1, r1⟩ := one_word
    have aS : |E + 1| = E + 1 := abs_of_pos (by linarith)
    have y := he.addf (q := 0x3f800000#32) (τ := 9.2) f1 (d1.trans (by norm_num)) (by rw [r1, aE, aS]; linarith)
      (by rw [r1, aE, abs_one]; norm_num; linarith) (by rw [r1, aE, aS]; exact num)
    rw [r1] at y
    generalize asif_df_add_f e 0x3f800000#32 = y' at *
    have err := y.err
    rw [aS] at err
    have small := y.ok.small
    obtain ⟨H1, H2⟩ := y.hi (by norm_num)
    rw [aS] at H1 H2
    have dy : dv y' = real y'.hi + real y'.lo := rfl
    have e1 : |dv y' - (E + 1)| ≤ 1/2^40*(E + 1) := err.trans (mul_le_mul_of_nonneg_right (by norm_num) (by linarith))
    have e1' := abs_le.mp e1
    have pos : 0 < real y'.hi := by
      by_contra n
      have n := not_lt.mp n
      have c := (abs_le.mp small).2
      rw [abs_of_nonpos n] at c
      have b := e1'.1
      rw [dy] at b
      norm_num at b c; linarith
    rw [abs_of_pos pos] at H1 H2
    have dlo : 1 + 1/66 ≤ dv y' := by norm_num at e1' ⊢; linarith [e1'.1]
    have Lb : 1/2^7 ≤ log (dv y') := by
      have b := one_sub_inv_le_log_of_pos (show 0 < dv y' by linarith)
      have d : (dv y')⁻¹ ≤ (1 + 1/66)⁻¹ := inv_anti₀ (by norm_num) dlo
      norm_num at b d ⊢; linarith
    obtain ⟨o, near⟩ := table_value y.ok (by norm_num at H1 ⊢; linarith) (by norm_num at H2 ⊢; linarith) Lb
    have cl := Log.log_close (a := dv y') (b := E + 1) (B := 0.9999*(E + 1)) (by linarith) (by norm_num at e1' ⊢; linarith [e1'.1])
      (by linarith) err
    have cl2 : 9.2/2^48*(E + 1)/(0.9999*(E + 1)) = 9.2/0.9999/2^48 := by field_simp
    rw [cl2, add_comm E 1] at cl
    have total : |dv (asif_lgamma_log_df_pos y') - log (1 + E)| ≤ 22.11/2^48 := by
      have a := abs_add_le (dv (asif_lgamma_log_df_pos y') - log (dv y')) (log (dv y') - log (1 + E))
      rw [sub_add_sub_cancel] at a
      norm_num [-abs_nonneg] at a near cl ⊢; linarith
    have U3 : 0.015 ≤ log (1 + E) := by
      refine le_trans ?_ U1
      rw [le_div_iff₀ (by linarith)]; norm_num; linarith
    refine ⟨22.11/log (1 + E), ⟨o, total.trans (le_of_eq ?_)⟩, by positivity, ?_, ?_⟩
    · rw [abs_of_pos U0]; field_simp
    · rw [div_le_iff₀ U0]; norm_num at U3 ⊢; linarith
    · rw [div_mul_cancel₀ _ U0.ne']; norm_num

/-! ### From `1/8` to 18 -/

/-- The value of a positive word from its code. -/
theorem code_real {a : W} (h : a.toNat < 2^31) : real a = (value F.n a.toNat : ℝ)/2^149 := by
  have c := val_code a
  rw [Nat.mod_eq_of_lt h] at c
  have v : val a = (value F.n a.toNat : ℤ) := by have := c.2.1 h; omega
  unfold real; rw [v, Int.cast_natCast]

theorem code_low {a : W} {n v : ℕ} (h : a.toNat < 2^31) (hv : value F.n n = v*2^125) (le : n ≤ a.toNat) : (v:ℝ)/2^24 ≤ real a := by
  have m : (value F.n n : ℝ) ≤ value F.n a.toNat := by exact_mod_cast value_le.mpr le
  rw [hv] at m
  rw [code_real h, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) m
  push_cast; ring

theorem code_high {a : W} {n v : ℕ} (h : a.toNat < 2^31) (hv : value F.n n = v*2^125) (le : a.toNat ≤ n) : real a ≤ (v:ℝ)/2^24 := by
  have m : (value F.n a.toNat : ℝ) ≤ value F.n n := by exact_mod_cast value_le.mpr le
  rw [hv] at m
  rw [code_real h, div_le_iff₀ (by positivity)]
  refine m.trans (le_of_eq ?_)
  push_cast; ring

/-- `e^(-2a)`. -/
theorem power_near {a : W} (h1 : 0x3e000000 ≤ a.toNat) (h2 : a.toNat ≤ 0x41900000) (hi : real a ≤ 18) (pos : 0 < real a) :
    Rel (AsIf.Logcosh.power a) (exp (-(2*real a))) (17.002 + 4.3*real a) := by
  obtain ⟨w, v, e⟩ := AsIf.TanhDeriv.doubled (a := a) (by omega) (by omega)
  have fb : finite (a + 0x00800000#32) := by unfold finite; rw [F_sign, F_inf]; omega
  have fn : finite (fneg (a + 0x00800000#32)) := finite_neg fb
  have rn : real (fneg (a + 0x00800000#32)) = -(2*real a) := by
    rw [Softsign.real_neg]; unfold real; rw [v]; push_cast; ring
  have same : AsIf.Softplus.negAbs (fneg (a + 0x00800000#32)) = fneg (a + 0x00800000#32) := by
    apply BitVec.eq_of_toNat_eq
    rw [Softplus.negAbs_code]
    have lt := (fneg (a + 0x00800000#32)).isLt
    have : 2^31 ≤ (fneg (a + 0x00800000#32)).toNat := by
      by_contra n
      have c := (val_code (fneg (a + 0x00800000#32))).2.1 (not_le.mp n)
      have : 0 ≤ real (fneg (a + 0x00800000#32)) := div_nonneg (by exact_mod_cast c) (by positivity)
      linarith
    omega
  have p := exp_part (x := fneg (a + 0x00800000#32)) fn (by rw [rn, abs_neg, abs_of_pos (by linarith)]; linarith)
  rw [rn, abs_neg, abs_of_pos (by linarith : 0 < 2*real a)] at p
  have eq : AsIf.Logcosh.power a = AsIf.Softplus.expPart (fneg (a + 0x00800000#32)) := by
    unfold AsIf.Logcosh.power AsIf.Softplus.expPart AsIf.Logcosh.scaled AsIf.Softplus.scaled AsIf.Hyp.core
    rw [e, same]
  rw [eq]
  exact p.mono (by norm_num; linarith)

/-- **The computed value from `1/8` to 18**, with its absolute error. -/
theorem middle_value {a : W} (h1 : 0x3e000000 ≤ a.toNat) (h2 : a.toNat ≤ 0x41900000) : ∃ V : ℝ, Nearest V (AsIf.Logcosh.middle a) ∧
    (real a ≤ 1 → |V - logcosh (real a)| ≤ 25/2^48) ∧ |V - logcosh (real a)| ≤ (25 + 6*real a)/2^48 := by
  have fa : finite a := by unfold finite; rw [F_sign, F_inf]; omega
  have X1 : 1/8 ≤ real a := le_trans (by norm_num) (code_low (v := 2^21) (by omega) (by decide +kernel) h1)
  have X2 : real a ≤ 18 := (code_high (v := 18*2^24) (by omega) (by decide +kernel) h2).trans (by norm_num)
  have p := power_near h1 h2 X2 (by linarith)
  obtain ⟨oL, eL⟩ := less_near fa X1 (X2.trans (by norm_num))
  have l := ln2_bounds
  have sp := split (real a)
  have up := below_square (show 0 ≤ real a by linarith)
  have low8 : 0.0077 ≤ logcosh (real a) := by
    refine le_trans ?_ (grows (by norm_num) X1)
    refine le_trans ?_ (above_square (by norm_num))
    norm_num
  have line := above_line (real a)
  unfold AsIf.Logcosh.middle AsIf.Logcosh.whole
  generalize AsIf.Logcosh.less a = r at *
  generalize real a = X at *
  -- The exponential.
  obtain ⟨E, hE⟩ : ∃ E, E = exp (-(2*X)) := ⟨_, rfl⟩
  rw [← hE] at p sp
  have E0 : 1/2^55 ≤ E := by rw [hE]; exact Softplus.exp_low.trans (exp_le_exp.mpr (by linarith))
  have Ep : 0 < E := lt_of_lt_of_le (by positivity) E0
  obtain ⟨-, -, -, -, ⟨-, q⟩⟩ := Softplus.exp_table
  have EX : E*(0.75 + 2*X) ≤ 0.78 := by
    have t : 0.75 + 2*X ≤ exp (2*X - 1/4) := by have := add_one_le_exp (2*X - 1/4); norm_num at this ⊢; linarith
    refine le_trans (mul_le_mul_of_nonneg_left t Ep.le) ?_
    rw [hE, ← exp_add, show -(2*X) + (2*X - 1/4) = -(1/4) by ring]; exact q
  have E1 : E ≤ 0.78 := by
    have : E*1 ≤ E*(0.75 + 2*X) := by gcongr; norm_num; linarith
    linarith
  have XE : 0 < X*E := mul_pos (by linarith) Ep
  obtain ⟨ε, R2, ε0, ε1, εU⟩ := log_value p E0 E1 (by linarith) (by norm_num; linarith) (by norm_num at EX E1 ⊢; linarith)
  have U1 : log (1 + E) ≤ E := by have := log_le_sub_one_of_pos (show 0 < 1 + E by linarith); linarith
  have U0 : 0 < log (1 + E) := log_pos (by linarith)
  generalize AsIf.Logcosh.logPart (AsIf.Logcosh.power a) = t at *
  generalize log (1 + E) = U at *
  -- The first difference.
  have R1 : Rel r (dv r) 0 := ⟨oL, by simp⟩
  obtain ⟨D, hD⟩ : ∃ D, D = |X - log 2| := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; exact abs_nonneg _
  have D1 : D ≤ X + 1 := by rw [hD, abs_le]; constructor <;> linarith
  rw [← hD] at eL
  have eL' := abs_le.mp eL
  have tiny : (2.01*D + 0.2)/2^48 ≤ 1/2^40 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith
  have near : |dv r + U - logcosh X| ≤ (2.01*D + 0.2)/2^48 := by
    rw [sp, show dv r + U - (X - log 2 + U) = dv r - (X - log 2) by ring]; exact eL
  have near' := abs_le.mp (near.trans tiny)
  have V1 : |dv r| ≤ D + 1/2^40 := by
    have a := abs_add_le (dv r - (X - log 2)) (X - log 2)
    rw [sub_add_cancel, ← hD] at a; linarith
  have S0 : 0.0076 ≤ dv r + U := by norm_num at near' ⊢; linarith [near'.1]
  have aS : |dv r + U| = dv r + U := abs_of_pos (by linarith)
  have aU : |U| = U := abs_of_pos U0
  have D2 : X ≤ 1 → D ≤ 0.57 := by intro h; rw [hD, abs_le]; norm_num at l ⊢; constructor <;> linarith
  have D3 : 1 ≤ X → D ≤ X := by intro h; rw [hD, abs_le]; constructor <;> linarith
  have S1 : dv r + U ≤ logcosh X + 1/2^40 := by linarith [near'.2]
  have add := R1.add (τ := (ε*U + 1.01*(2*(dv r + U) + |dv r| + U))/(dv r + U)) R2 (by norm_num) (ε1.trans (by norm_num))
    (by
      rw [aS, aU]
      rcases le_total X 1 with h | h
      · have := D2 h; norm_num at *; linarith
      · have := D3 h; norm_num at *; linarith)
    (by rw [aU]; norm_num at *; linarith)
    (by rw [aS, aU, div_mul_cancel₀ _ (by linarith)]; linarith)
  obtain ⟨o, e⟩ := add
  generalize asif_df_add r t = w at *
  rw [aS, div_mul_eq_mul_div, div_mul_cancel₀ _ (by linarith)] at e
  have total : |dv w - logcosh X| ≤ (22.12 + 1.01*(2*(dv r + U) + |dv r| + U) + 2.01*D + 0.2)/2^48 := by
    have a := abs_add_le (dv w - (dv r + U)) (dv r + U - logcosh X)
    rw [sub_add_sub_cancel] at a
    have : (ε*U + 1.01*(2*(dv r + U) + |dv r| + U))/2^48 ≤ (22.12 + 1.01*(2*(dv r + U) + |dv r| + U))/2^48 := by gcongr
    calc _ ≤ (22.12 + 1.01*(2*(dv r + U) + |dv r| + U))/2^48 + (2.01*D + 0.2)/2^48 := by linarith
      _ = _ := by ring
  have small : X ≤ 1 → |dv w - logcosh X| ≤ 25/2^48 := by
    intro h
    refine total.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    have sq : X^2/2 - X ≤ -15/128 := by
      have := mul_nonneg (show 0 ≤ X - 1/8 by linarith) (show 0 ≤ 15/8 - X by linarith)
      linarith [show (X - 1/8)*(15/8 - X) = 2*X - X^2 - 15/64 by ring]
    have U2 : U ≤ X^2/2 - X + 0.6932 := by linarith
    rcases le_total X (log 2) with c | c
    · have D4 : D = log 2 - X := by rw [hD, abs_of_nonpos (by linarith)]; ring
      have x2 : X^2 ≤ 0.6932^2 := by gcongr; linarith
      norm_num at *; linarith
    · have D4 : D = X - log 2 := by rw [hD, abs_of_nonneg (by linarith)]
      have x2 : X^2 ≤ X := by rw [pow_two]; exact mul_le_of_le_one_left (by linarith) h
      norm_num at *; linarith
  have large : |dv w - logcosh X| ≤ (25 + 6*X)/2^48 := by
    rcases le_total X 1 with h | h
    · exact (small h).trans (by gcongr; linarith)
    · refine total.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      have D4 : D = X - log 2 := by rw [hD, abs_of_nonneg (by linarith)]
      norm_num at *; linarith
  have pos : 0 < dv w := by
    have a := (abs_le.mp large).1
    have : (25 + 6*X)/2^48 ≤ 1/2^40 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith
    norm_num at this a low8; linarith
  refine ⟨dv w, ?_, small, large⟩
  rcases Softsign.nearest_sum o.hi o.lo (show real w.hi + real w.lo ≠ 0 from pos.ne') with N | N
  · exact N.2
  · have : dv w < 0 := N.1
    linarith

/-! ### From 18 on -/

/-- A number is far from the multiples of `P` if its remainder is. -/
theorem far_int {A P b : ℕ} (h1 : b ≤ A % P) (h2 : A % P + b ≤ P) (j : ℤ) : (b:ℤ) ≤ |j*P - A| := by
  have e : (A:ℤ) = P*(A/P : ℕ) + (A % P : ℕ) := by exact_mod_cast (Nat.div_add_mod A P).symm
  have h1 : (b:ℤ) ≤ (A % P : ℕ) := by exact_mod_cast h1
  have h2 : ((A % P : ℕ) : ℤ) + b ≤ P := by exact_mod_cast h2
  have P0 : (0:ℤ) ≤ P := Int.natCast_nonneg P
  generalize ((A/P : ℕ) : ℤ) = q at *
  generalize ((A % P : ℕ) : ℤ) = r at *
  rw [e]
  rcases le_or_gt j q with h | h
  · refine le_trans ?_ (neg_le_abs _)
    have := mul_nonneg (show 0 ≤ q - j by linarith) P0
    linarith [show (q - j)*(P:ℤ) = q*P - j*P by ring]
  · refine le_trans ?_ (le_abs_self _)
    have := mul_nonneg (show 0 ≤ j - q - 1 by linarith) P0
    linarith [show (j - q - 1)*(P:ℤ) = j*P - q*P - P by ring]

theorem ln2_far {k : ℕ} (h : k < 22) (j : ℤ) : 1/2^9/2^k - 1/2^99 ≤ |(j:ℝ)/2^k - log 2| := by
  have b := List.all_eq_true.mp AsIf.Logcosh.ln2_bits k (List.mem_range.mpr h)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at b
  have f := far_int b.1 b.2 j
  have f : (((2^(91-k) : ℕ) : ℤ) : ℝ) ≤ ((|j*((2^(100-k) : ℕ) : ℤ) - (ln2N : ℤ)| : ℤ) : ℝ) := by exact_mod_cast f
  rw [Int.cast_abs] at f
  push_cast at f
  have l := ln2N_near
  have K : (0:ℝ) < 2^k := by positivity
  have p1 : (2:ℝ)^100 = 2^(100-k)*2^k := by rw [← pow_add]; congr 1; omega
  have p2 : (2:ℝ)^91 = 2^(91-k)*2^k := by rw [← pow_add]; congr 1; omega
  have e : (j:ℝ)*2^(100-k) = j/2^k*2^100 := by rw [p1]; field_simp
  have e2 : (2:ℝ)^(91-k) = 1/2^9/2^k*2^100 := by
    rw [show (2:ℝ)^100 = 2^9*2^91 by rw [← pow_add], p2]; field_simp
  rw [e, e2] at f
  generalize (j:ℝ)/2^k = J at *
  generalize (1:ℝ)/2^9/2^k = B at *
  have a := abs_add_le (J*2^100 - log 2*2^100) (log 2*2^100 - ln2N)
  rw [sub_add_sub_cancel, ← sub_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2^100 by positivity)] at a
  norm_num [-abs_nonneg] at f a l ⊢; linarith

theorem top_rounds {a : W} (h1 : 0x41900000 ≤ a.toNat) (h2 : a.toNat < 0x4c000000) :
    Nearest (logcosh (real a)) (AsIf.Logcosh.top a) := by
  have fa : finite a := by unfold finite; rw [F_sign, F_inf]; omega
  have X1 : 18 ≤ real a := le_trans (by norm_num) (code_low (v := 18*2^24) (by omega) (by decide +kernel) h1)
  have X2 : real a ≤ 2^25 := (code_high (v := 2^49) (by omega) (by decide +kernel) h2.le).trans (by norm_num)
  obtain ⟨o, e⟩ := less_near fa (by linarith) X2
  have l := ln2_bounds
  have U0 : 0 < log (1 + exp (-(2*real a))) := log_pos (by linarith [exp_pos (-(2*real a))])
  have U1 : log (1 + exp (-(2*real a))) ≤ 1/2^51 := by
    have := log_le_sub_one_of_pos (show 0 < 1 + exp (-(2*real a)) by linarith [exp_pos (-(2*real a))])
    refine le_trans (by linarith : _ ≤ exp (-(2*real a))) ?_
    have : (1:ℝ)/2^51 = exp (-(log 2*(51:ℕ))) := by
      rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]
    rw [this]; apply exp_le_exp.mpr; push_cast; norm_num at l ⊢; linarith [l.2]
  have sp := split (real a)
  rw [abs_of_pos (by linarith : 0 < real a - log 2)] at e
  -- The input is a multiple of `4/2^k`.
  obtain ⟨k, hk⟩ : ∃ k, k = 152 - a.toNat/2^23 := ⟨_, rfl⟩
  have k1 : 1 ≤ k := by omega
  have k2 : k ≤ 21 := by omega
  have shape : real a = ((4*(2^23 + a.toNat % 2^23) : ℕ) : ℝ)/2^k := by
    rw [code_real (by omega), value_fields (by omega)]
    have p : (2:ℝ)^149*4 = 2^(a.toNat/2^23 - 1)*2^k := by
      rw [show (2:ℝ)^149*4 = 2^151 by norm_num, ← pow_add]; congr 1; omega
    rw [div_eq_div_iff (by positivity) (by positivity)]
    push_cast
    calc _ = (2^23 + ((a.toNat % 2^23 : ℕ) : ℝ))*(2^(a.toNat/2^23 - 1)*2^k) := by ring
      _ = _ := by rw [← p]; ring
  have lat (i : ℕ) : (∃ n : ℕ, cut i = (n:ℝ)/2^k) ∨ cut i < 2^24/2^k := by
    have p : (2:ℝ)^150 = 2^(150-k)*2^k := by rw [← pow_add]; congr 1; omega
    rcases AsIf.Logcosh.lattice i k with ⟨n, h⟩ | h
    · left; refine ⟨n, ?_⟩; unfold cut; rw [h, p]; push_cast; field_simp
    · right
      have h : (mid i : ℝ) < 2^24*2^(150-k) := by exact_mod_cast h
      unfold cut
      rw [p, div_lt_div_iff₀ (by positivity) (by positivity)]
      calc (mid i : ℝ)*2^k < 2^24*2^(150-k)*2^k := by gcongr
        _ = _ := by ring
  have m1 : (2^25:ℝ) ≤ ((4*(2^23 + a.toNat % 2^23) : ℕ) : ℝ) := by exact_mod_cast (by omega : 2^25 ≤ 4*(2^23 + a.toNat % 2^23))
  have m2 : ((4*(2^23 + a.toNat % 2^23) : ℕ) : ℝ) ≤ 2^26 := by exact_mod_cast (by omega : 4*(2^23 + a.toNat % 2^23) ≤ 2^26)
  generalize 4*(2^23 + a.toNat % 2^23) = M at *
  unfold AsIf.Logcosh.top
  generalize AsIf.Logcosh.less a = r at *
  generalize real a = X at *
  generalize log (1 + exp (-(2*X))) = U at *
  have K1 : (2:ℝ)^k ≤ 2^21 := pow_le_pow_right₀ (by norm_num) k2
  have K0 : (0:ℝ) < 2^k := by positivity
  have small : (2.01*(X - log 2) + 0.2)/2^48 ≤ 1/2^20 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at X2 ⊢; linarith
  have e' := abs_le.mp e
  have V0 : 17 ≤ dv r := by norm_num at small e'; linarith [e'.1]
  have N : Nearest (dv r) (fadd r.hi r.lo) := by
    rcases Softsign.nearest_sum o.hi o.lo (show real r.hi + real r.lo ≠ 0 by change dv r ≠ 0; linarith) with N | N
    · exact N.2
    · have : dv r < 0 := N.1
      linarith
  refine nearest_of_far (δ := (2.01*X + 0.33)/2^48) N ?_ fun i => ?_
  · rw [sp, abs_le]
    norm_num at U1 e' l ⊢
    constructor <;> linarith [e'.1, e'.2]
  · have room : (2.01*X + 0.33)/2^48 + 1/2^51 + 1/2^99 < 1/2^9/2^k := by
      have a : X ≤ 2^26/2^k := by rw [shape]; gcongr
      have b : (1:ℝ)/2^48 ≤ 1/2^27/2^k := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
        calc (2:ℝ)^27*2^k ≤ 2^27*2^21 := by gcongr
          _ = _ := by rw [← pow_add]
      rw [show (1:ℝ)/2^9/2^k = 1/2^9*(1/2^k) by ring]
      rw [show (2:ℝ)^26/2^k = 2^26*(1/2^k) by ring] at a
      rw [show (1:ℝ)/2^27/2^k = 1/2^27*(1/2^k) by ring] at b
      have : (0:ℝ) < 1/2^k := by positivity
      norm_num at a b ⊢; linarith
    rcases lat i with ⟨n, c⟩ | c
    · have f := ln2_far (show k < 22 by omega) ((M:ℤ) - n)
      push_cast at f
      have t := abs_sub_abs_le_abs_sub (((M:ℝ) - n)/2^k - log 2) (-U)
      rw [show ((M:ℝ) - n)/2^k - log 2 - -U = logcosh X - cut i by rw [sp, shape, c]; ring, abs_neg, abs_of_pos U0] at t
      linarith
    · have a : 2^24/2^k ≤ X/2 := by
        rw [shape, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        calc (2:ℝ)^24*(2^k*2) = 2^25*2^k := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right m1 K0.le
      refine lt_of_lt_of_le ?_ (le_abs_self _)
      have : (2.01*X + 0.33)/2^48 ≤ 1/2^20 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num at X2 ⊢; linarith
      rw [sp]; norm_num at this l ⊢; linarith

/-- From `2^25` on the result is `a` itself. -/
theorem high_rounds {a : W} (h1 : 0x4c000000 ≤ a.toNat) (h2 : a.toNat < 0x7f800000) : Nearest (logcosh (real a)) a := by
  have l := ln2_bounds
  have X1 : 2^25 ≤ real a := le_trans (by norm_num) (code_low (v := 2^49) (by omega) (by decide +kernel) h1)
  have pos : 0 < real a := lt_of_lt_of_le (by positivity) X1
  have U0 : 0 < log (1 + exp (-(2*real a))) := log_pos (by linarith [exp_pos (-(2*real a))])
  have U1 : log (1 + exp (-(2*real a))) ≤ log 2 := by
    have : exp (-(2*real a)) ≤ 1 := by rw [exp_le_one_iff]; linarith
    exact log_le_log (by linarith [exp_pos (-(2*real a))]) (by linarith)
  have sp := split (real a)
  have r := rounds_self (y := logcosh (real a)) (x := a) (by omega) (by omega) (by
    rw [sp, show real a - log 2 + log (1 + exp (-(2*real a))) - real a = -(log 2 - log (1 + exp (-(2*real a)))) by ring, abs_neg,
      abs_of_nonneg (by linarith), abs_of_pos pos]
    have : 1 ≤ real a/2^25 := by rw [le_div_iff₀ (by positivity), one_mul]; exact X1
    linarith)
  rcases r with r | r
  · exact r.2
  · rw [sp] at r; norm_num at X1; linarith [r.1]

/-- Below `2^-75` the result is 0. -/
theorem tiny_rounds {x : W} (h : x.toNat % 2^31 < 0x1a000000) : Nearest (logcosh (real x)) 0#32 := by
  have T : (0:ℝ) < 2^149 := by positivity
  have a : |real x| ≤ 1/2^75 := by
    have m : ((val x).natAbs : ℝ) ≤ value F.n 0x1a000000 := by
      rw [(val_code x).1]; exact_mod_cast value_le.mpr h.le
    rw [show value F.n 0x1a000000 = 2^74 by decide +kernel] at m
    unfold real
    rw [abs_div, abs_of_pos T, abs_int, div_le_iff₀ T]
    exact m.trans (by push_cast; norm_num)
  rw [← logcosh_abs]
  refine AsIfReal.nearest_zero ((below_square (abs_nonneg _)).trans ?_)
  calc |real x|^2/2 ≤ (1/2^75)^2/2 := by gcongr
    _ ≤ _ := by norm_num

/-! ### The spans -/

/-- The errors fit the separation of a span. -/
theorem room {r : Span} (fit : AsIf.Logcosh.enough r = true) (g26 : r.g ≤ 26) (g19 : 19 ≤ r.g) (lo0 : 2^23 ≤ r.lo) {X : ℝ}
    (lo : (r.lo : ℝ)/2^r.g ≤ X) : (AsIf.Logcosh.allowed r.g : ℝ)/2^48 ≤ r.rel/2^80*logcosh X := by
  have G : (0:ℝ) < 2^r.g := by positivity
  have q0 : 0 ≤ (r.lo : ℝ)/2^r.g := by
    have : (0:ℝ) ≤ r.lo := by exact_mod_cast (by linarith : (0:ℤ) ≤ r.lo)
    positivity
  have mono := grows q0 lo
  have key : (AsIf.Logcosh.allowed r.g : ℝ)*2^32 ≤ r.rel*logcosh ((r.lo : ℝ)/2^r.g) := by
    have R0 : (0:ℝ) ≤ r.rel := Nat.cast_nonneg _
    unfold AsIf.Logcosh.enough at fit
    rw [show Nat.ble 37 r.g = false by rw [Bool.eq_false_iff]; intro c; have := Nat.le_of_ble_eq_true c; omega, cond_f,
      show Nat.ble 27 r.g = false by rw [Bool.eq_false_iff]; intro c; have := Nat.le_of_ble_eq_true c; omega, cond_f] at fit
    cases c : Nat.ble 23 r.g
    · rw [c, cond_f, decide_eq_true_eq] at fit
      have fit : ((((AsIf.Logcosh.allowed r.g*2^32*(10000*2^r.g) : ℕ) : ℤ)) : ℝ) ≤
        (((r.rel : ℤ)*(10000*r.lo - ((6932*2^r.g : ℕ) : ℤ)) : ℤ) : ℝ) := Int.cast_le.mpr fit
      push_cast at fit
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (above_line _) R0)
      have l := ln2_bounds
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (show (r.lo:ℝ)/2^r.g - 0.6932 ≤ r.lo/2^r.g - log 2 by linarith) R0)
      rw [show (r.rel:ℝ)*((r.lo:ℝ)/2^r.g - 0.6932) = r.rel*(10000*r.lo - 6932*2^r.g)/(10000*2^r.g) by field_simp; ring,
        le_div_iff₀ (by positivity)]
      exact le_trans (le_of_eq (by ring)) fit
    · rw [c, cond_t, decide_eq_true_eq] at fit
      have fit : ((((AsIf.Logcosh.allowed r.g*2^32*(12*2^(4*r.g)) : ℕ) : ℤ)) : ℝ) ≤
        (((r.rel : ℤ)*(6*r.lo^2*((2^(2*r.g) : ℕ) : ℤ) - r.lo^4) : ℤ) : ℝ) := Int.cast_le.mpr fit
      push_cast at fit
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (above_square q0) R0)
      rw [show (r.rel:ℝ)*(((r.lo:ℝ)/2^r.g)^2/2 - ((r.lo:ℝ)/2^r.g)^4/12) =
        r.rel*(6*r.lo^2*2^(2*r.g) - r.lo^4)/(12*2^(4*r.g)) by
          rw [show 4*r.g = r.g + r.g + (r.g + r.g) by ring, show 2*r.g = r.g + r.g by ring, pow_add, pow_add]; field_simp; ring,
        le_div_iff₀ (by positivity)]
      exact le_trans (le_of_eq (by ring)) fit
  calc (AsIf.Logcosh.allowed r.g : ℝ)/2^48 = (AsIf.Logcosh.allowed r.g : ℝ)*2^32/2^80 := by
        rw [show (2:ℝ)^80 = 2^48*2^32 by rw [← pow_add]]; field_simp
    _ ≤ r.rel*logcosh ((r.lo : ℝ)/2^r.g)/2^80 := by gcongr
    _ = r.rel/2^80*logcosh ((r.lo : ℝ)/2^r.g) := by ring
    _ ≤ _ := by gcongr

theorem ult_nat (a b : W) : BitVec.ult a b = decide (a.toNat < b.toNat) := rfl
theorem ule_nat (a b : W) : BitVec.ule a b = decide (a.toNat ≤ b.toNat) := rfl

/-- **`2^-23 ≤ a < 18`**, without the table. -/
theorem ordinary_rounds {a : W} (h1 : 0x34000000 ≤ a.toNat) (h2 : a.toNat < 0x41900000) (soft : a ∉ AsIf.Logcosh.hardWords) :
    Nearest (logcosh (real a)) (AsIf.Logcosh.outcome a) := by
  have fa : finite a := by unfold finite; rw [F_sign, F_inf]; omega
  obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := AsIf.Exp.word_at (x := a) (by omega) (by omega)
  rw [Nat.mod_eq_of_lt (show a.toNat < 2^31 by omega)] at hg hs
  have s0 : 0 < s := by omega
  have hs : s = ((2^23 + a.toNat % 2^23 : ℕ) : ℤ) := by omega
  have hX := word_real (by omega) e
  obtain ⟨pos, Z1, Z2⟩ := Coshm1.positive hX (by omega) (by omega)
  obtain ⟨r, mem, rg, rlo, rhi⟩ := coverOk_sound (s := s) AsIf.Logcosh.spans_cover h1 h2 hg (by rw [cond_f]; exact hs)
  obtain ⟨swept, points⟩ := AsIf.Logcosh.all_spans r mem
  have fit := List.all_eq_true.mp AsIf.Logcosh.spans_fit r mem
  simp only [AsIf.Logcosh.spanFits, Bool.and_eq_true, decide_eq_true_eq] at fit
  obtain ⟨⟨⟨sound, g19, g46⟩, lo0, hi0⟩, fits⟩ := fit
  subst rg
  by_cases sk : (s - r.lo).toNat ∈ r.skip
  · have ok := of_pointRange points sk rlo rhi
    rw [pointOk, forceWord_eq, w, Bool.or_eq_true] at ok
    have ok := ok.resolve_left (fun c => soft (List.contains_iff_mem.mp c))
    exact point_nearest (point_makes r.g) (AsIf.Logcosh.fastN_sound ok) hX trivial
  obtain ⟨F0, far⟩ := span_far (make_makes r.g r.n 6 8) sound swept rlo rhi sk hX trivial
  suffices ∃ V, Nearest V (AsIf.Logcosh.outcome a) ∧ |V - logcosh (real a)| ≤ r.rel/2^80*logcosh (real a) by
    obtain ⟨V, N, near⟩ := this
    exact nearest_of_far N near far
  have G : (0:ℝ) < 2^r.g := by positivity
  unfold AsIf.Logcosh.outcome
  rw [ult_nat, ule_nat, ule_nat]
  rcases Nat.lt_or_ge a.toNat 0x39000000 with c | c
  · -- Below `2^-13`.
    rw [show decide (a.toNat < (0x39000000#32 : W).toNat) = true from decide_eq_true (by exact c), cond_t]
    obtain ⟨V, N, near⟩ := low_value h1 c
    refine ⟨V, N, near.trans ?_⟩
    have g37 : 37 ≤ r.g := by omega
    have rel : r.rel = 2^(104-2*r.g) := by
      unfold AsIf.Logcosh.enough at fits
      rw [Nat.ble_eq_true_of_le g37, cond_t] at fits
      exact Nat.eq_of_beq_eq_true fits
    have p : (2:ℝ)^(104-2*r.g) = 2^104/(2^r.g*2^r.g) := by
      rw [eq_div_iff (by positivity), ← pow_add, ← pow_add]; congr 1; omega
    have lo := above_square pos.le
    generalize real a = X at *
    rw [rel, Nat.cast_pow, Nat.cast_ofNat, p]
    -- `Y` bounds `X^2`.
    obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = 2^24/2^r.g*(2^24/2^r.g) := ⟨_, rfl⟩
    have y1 : X^2 ≤ Y := by rw [hY, pow_two]; gcongr
    have y2 : Y ≤ 1/2^26 := by
      have : (2:ℝ)^24/2^r.g ≤ 1/2^13 := by
        rw [div_le_div_iff₀ G (by positivity), one_mul, ← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      rw [hY]
      calc _ ≤ 1/2^13*(1/2^13 : ℝ) := by gcongr
        _ = _ := by norm_num
    have eY : (2:ℝ)^104/(2^r.g*2^r.g)/2^80 = Y/2^24 := by rw [hY]; field_simp
    rw [eY]
    have Y0 : 0 ≤ Y := (by positivity : 0 ≤ X^2).trans y1
    have lo' : 0.49*X^2 ≤ logcosh X := by
      have : X^4 ≤ 1/2^26*X^2 := by
        rw [show X^4 = X^2*X^2 by ring]; gcongr; exact y1.trans y2
      norm_num at this ⊢; linarith [show 0 ≤ X^2 by positivity]
    calc 4.6/2^24*(X^4/12) + X^6/45 = X^2*(4.6/2^24*(X^2/12) + X^2*X^2/45) := by ring
      _ ≤ X^2*(4.6/2^24*(Y/12) + 1/2^26*Y/45) := by gcongr; exact y1.trans y2
      _ ≤ X^2*(Y/2^24*0.49) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        norm_num; linarith
      _ = Y/2^24*(0.49*X^2) := by ring
      _ ≤ _ := by gcongr
  rw [show decide (a.toNat < (0x39000000#32 : W).toNat) = false from decide_eq_false (by exact not_lt.mpr c), cond_f]
  -- The bounds of the middle part, and the word `1/8`.
  rcases Nat.lt_or_ge 0x3e000000 a.toNat with c' | c'
  · rw [show decide (a.toNat ≤ (0x3e000000#32 : W).toNat) = false from decide_eq_false (by exact not_le.mpr c'), cond_f,
      show decide ((0x41900000#32 : W).toNat ≤ a.toNat) = false from decide_eq_false (by exact not_le.mpr h2), cond_f]
    obtain ⟨V, N, small, large⟩ := middle_value c'.le h2.le
    have ro := room fits (by omega) g19 lo0 (X := real a) (by
      rw [div_le_iff₀ G, hX]; exact_mod_cast rlo)
    refine ⟨V, N, le_trans ?_ ro⟩
    unfold AsIf.Logcosh.allowed
    cases d : Nat.ble 24 r.g
    · rw [cond_f]
      refine large.trans ?_
      have g24 : r.g < 24 := by
        by_contra n; rw [Nat.ble_eq_true_of_le (not_lt.mp n)] at d; exact absurd d (by decide)
      have : real a ≤ 2^(24-r.g) := by
        refine Z2.trans (le_of_eq ?_)
        rw [div_eq_iff G.ne', ← pow_add]; congr 1; omega
      push_cast
      gcongr
    · rw [cond_t]
      have g24 := Nat.le_of_ble_eq_true d
      have : real a ≤ 1 := by
        refine Z2.trans ?_
        rw [div_le_one G]; exact pow_le_pow_right₀ (by norm_num) g24
      push_cast; exact small this
  · rw [show decide (a.toNat ≤ (0x3e000000#32 : W).toNat) = true from decide_eq_true (by exact c'), cond_t]
    have x8 : real a ≤ 1/8 := (code_high (v := 2^21) (by omega) (by decide +kernel) c').trans (by norm_num)
    have cd := val_code a
    rw [Nat.mod_eq_of_lt (by omega)] at cd
    have b1 := value_le.mpr c
    have b2 := value_le.mpr c'
    rw [show value F.n 0x39000000 = 2^136 by decide +kernel, ← cd.1] at b1
    rw [show value F.n 0x3e000000 = 2^146 by decide +kernel, ← cd.1] at b2
    obtain ⟨V, N, near⟩ := near_value fa b1 b2 pos x8
    refine ⟨V, N, near.trans ?_⟩
    have sq : real a*real a ≤ 1/64 := by
      calc _ ≤ 1/8*(1/8 : ℝ) := by gcongr
        _ = _ := by norm_num
    rcases Nat.lt_or_ge 26 r.g with d | d
    · have rel : r.rel = 24*2^32 := by
        unfold AsIf.Logcosh.enough at fits
        rw [show Nat.ble 37 r.g = false by rw [Bool.eq_false_iff]; intro c; have := Nat.le_of_ble_eq_true c; omega, cond_f,
          Nat.ble_eq_true_of_le d, cond_t] at fits
        exact Nat.eq_of_beq_eq_true fits
      have lo := above_square pos.le
      rw [rel]; push_cast
      generalize real a = X at *
      have : X^4 ≤ 1/64*(X*X) := by rw [show X^4 = X*X*(X*X) by ring]; gcongr
      have p : 0 < X*X := by positivity
      norm_num at this ⊢; linarith [show X^2 = X*X by ring]
    · have ro := room fits d g19 lo0 (X := real a) (by rw [div_le_iff₀ G, hX]; exact_mod_cast rlo)
      refine le_trans ?_ ro
      have : (25:ℝ) ≤ AsIf.Logcosh.allowed r.g := by
        have : 25 ≤ AsIf.Logcosh.allowed r.g := by
          unfold AsIf.Logcosh.allowed; cases Nat.ble 24 r.g
          · rw [cond_f]; omega
          · rw [cond_t]
        exact_mod_cast this
      calc 10.7/2^48*(real a*real a) ≤ 10.7/2^48*(1/64) := by gcongr
        _ ≤ 25/2^48 := by norm_num
        _ ≤ _ := by gcongr

/-- The inputs of the table. -/
theorem hard_rounds {x : W} (h : x ∈ AsIf.Logcosh.hardWords) : Nearest (logcosh (real x)) (as_if_logcoshf_cr x) := by
  have even := List.all_eq_true.mp AsIf.Logcosh.entries_even x h
  rw [beq_iff_eq] at even
  rw [even, ← logcosh_abs, ← Hypot1.real_mag]
  have ok := List.all_eq_true.mp AsIf.Logcosh.entries_ok _ (AsIf.Logcosh.hard_mag h)
  unfold hardOk at ok
  extract_lets g m s at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at ok
  exact point_nearest (point_makes _) ok.2 (word_real ok.1.2 ok.1.1) trivial

end AsIfReal.Logcosh

namespace AsIfReal
open AsIf AsIf.Logcosh AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real

/-- **`as_if_logcoshf_cr` is correctly rounded.** For every finite input, zeros and subnormals included, the result is the
binary32 number nearest to `log (cosh x)`, ties to even, with gradual underflow to zero. -/
theorem logcoshf_correct {x : BitVec 32} (fx : finite x) : Nearest (log (cosh (real x))) (as_if_logcoshf_cr x) := by
  have f := AsIf.Exp.fields fx
  have ma : (x &&& 0x7fffffff#32).toNat = x.toNat % 2^31 := mag_eq x
  change Nearest (Logcosh.logcosh (real x)) _
  rw [of_number (by omega)]
  by_cases tiny : x.toNat % 2^31 < 0x1a000000
  · rw [of_tiny (by omega)]; exact Logcosh.tiny_rounds tiny
  by_cases hard : x ∈ hardWords
  · rw [← of_number (by omega)]; exact Logcosh.hard_rounds hard
  rw [← Logcosh.logcosh_abs, ← Hypot1.real_mag]
  by_cases high : 0x4c000000 ≤ x.toNat % 2^31
  · rw [of_high (by omega) (by omega)]; exact Logcosh.high_rounds (by omega) (by omega)
  rw [AsIf.Logcosh.ordinary (by omega) (by omega) hard]
  have soft : x &&& 0x7fffffff#32 ∉ hardWords := fun h => hard (hard_both h)
  rcases Nat.lt_or_ge (x &&& 0x7fffffff#32).toNat 0x34000000 with c | c
  · have o : outcome (x &&& 0x7fffffff#32) = low (x &&& 0x7fffffff#32) := by
      have c1 : (x &&& 0x7fffffff#32).toNat < 0x39000000 := c.trans (by norm_num)
      unfold outcome
      rw [Logcosh.ult_nat, show decide ((x &&& 0x7fffffff#32).toNat < (0x39000000#32 : W).toNat) = true from
        decide_eq_true (by exact c1), cond_t]
    rw [o]; exact Logcosh.exact_rounds (by omega) c
  rcases Nat.lt_or_ge (x &&& 0x7fffffff#32).toNat 0x41900000 with c' | c'
  · exact Logcosh.ordinary_rounds c c' soft
  · have o : outcome (x &&& 0x7fffffff#32) = AsIf.Logcosh.top (x &&& 0x7fffffff#32) := by
      have c1 : ¬(x &&& 0x7fffffff#32).toNat < 0x39000000 := not_lt.mpr (le_trans (by norm_num) c')
      have c2 : ¬(x &&& 0x7fffffff#32).toNat ≤ 0x3e000000 := not_le.mpr (lt_of_lt_of_le (by norm_num) c')
      unfold outcome
      rw [Logcosh.ult_nat, Logcosh.ule_nat, Logcosh.ule_nat,
        show decide ((x &&& 0x7fffffff#32).toNat < (0x39000000#32 : W).toNat) = false from
          decide_eq_false (by exact c1), cond_f,
        show decide ((x &&& 0x7fffffff#32).toNat ≤ (0x3e000000#32 : W).toNat) = false from
          decide_eq_false (by exact c2), cond_f,
        show decide ((0x41900000#32 : W).toNat ≤ (x &&& 0x7fffffff#32).toNat) = true from decide_eq_true (by exact c'), cond_t]
    rw [o]; exact Logcosh.top_rounds c' (by omega)

/-- The remaining inputs: both infinities give `+inf`, and a NaN gives a NaN. -/
theorem logcoshf_special : as_if_logcoshf_cr 0x7f800000#32 = 0x7f800000#32 ∧
    as_if_logcoshf_cr 0xff800000#32 = 0x7f800000#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_logcoshf_cr x).toNat % 2^31 := by
  refine ⟨?_, ?_, fun x h => ?_⟩
  · rw [of_number (by decide), show (0x7f800000#32 &&& 0x7fffffff#32 : W) = 0x7f800000#32 by decide, of_infinity]
  · rw [of_number (by decide), show (0xff800000#32 &&& 0x7fffffff#32 : W) = 0x7f800000#32 by decide, of_infinity]
  · rw [of_nan h]; exact Hypot1.nan_add h

end AsIfReal
