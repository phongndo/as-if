import Mathlib.Analysis.Complex.ExponentialBounds
import AsIfReal.Softplus
import AsIfReal.Silu
import AsIfReal.Pi
import AsIf.MathCore.GeluTanhTable

/-! Correct rounding of `as_if_gelu_tanhf_cr`: `x/2*(1 + tanh(√(2/π)*(x + 0.044715*x^3)))`. -/

namespace AsIfReal.GeluTanh
open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Sigmoid1
open AsIf.EFT AsIf.Alg AsIfReal.Softsign AsIfReal.Rsqrt1p AsIfReal.Softplus
open AsIf.Exp (power scaleOf product)
open AsIf.Sigmoid1 (Near Make Span pointIs pointOk of_pointRange coverOk_sound rateWords)
open AsIf.Softplus (scaled)
open AsIf.GeluTanh (rootN innerAt gateAt geluAt root cubic halfSquare halfSum small inner angle argument near last outcome)

set_option maxRecDepth 10000
set_option exponentiation.threshold 600
attribute [-simp] Real.sqrt_div Real.sqrt_div'

/-! ### The function -/

/-- The argument of the hyperbolic tangent. -/
noncomputable def turn (X : ℝ) : ℝ := √(2/π)*(X + 0.044715*X^3)

/-- `1/(1 + e^(-2*t))`. -/
noncomputable def gate (X : ℝ) : ℝ := sigmoid (2*turn X)

theorem gate_eq (X : ℝ) : gate X = 1/(1 + exp (-(2*turn X))) := by unfold gate; rw [sigmoid_def, one_div]

theorem gate_pos (X : ℝ) : 0 < gate X := by rw [gate_eq]; have := exp_pos (-(2*turn X)); positivity

theorem half_tanh (t : ℝ) : (1 + tanh t)/2 = 1/(1 + exp (-(2*t))) := by
  have a := exp_pos t
  have b := exp_pos (-t)
  have e : exp (-(2*t)) = exp (-t)/exp t := by rw [← exp_sub]; congr 1; ring
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, e]
  generalize exp t = u at *
  generalize exp (-t) = w at *
  have h : u + w ≠ 0 := by positivity
  field_simp
  ring

/-- `2*√(2/π)` to 100 bits. -/
theorem scale_near : 0 ≤ 2*√(2/π) - (rootN:ℝ)/2^100 ∧ 2*√(2/π) - (rootN:ℝ)/2^100 ≤ 1/2^100 := by
  have P := pi_pos
  have p := abs_le.mp pi_near
  have s0 : 0 < √(2/π) := sqrt_pos.mpr (by positivity)
  have sq : (2*√(2/π))^2*π = 8 := by
    rw [mul_pow, sq_sqrt (by positivity)]; field_simp; norm_num
  have lo : ((rootN:ℚ)/2^100)^2*(piQ + 1/2^100) ≤ 8 := by decide +kernel
  have hi : 8 ≤ (((rootN:ℚ) + 1)/2^100)^2*(piQ - 1/2^100) := by decide +kernel
  have lo : ((rootN:ℝ)/2^100)^2*((piQ:ℝ) + 1/2^100) ≤ 8 := by
    have := (Rat.cast_le (K := ℝ)).mpr lo; push_cast at this; exact this
  have hi : 8 ≤ (((rootN:ℝ) + 1)/2^100)^2*((piQ:ℝ) - 1/2^100) := by
    have := (Rat.cast_le (K := ℝ)).mpr hi; push_cast at this; exact this
  constructor
  · rw [sub_nonneg]
    refine le_of_sq_le_sq ?_ (by positivity)
    refine le_of_mul_le_mul_right ?_ P
    rw [sq]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)) lo
  · have u : 2*√(2/π) ≤ ((rootN:ℝ) + 1)/2^100 := by
      refine le_of_sq_le_sq ?_ (by positivity)
      refine le_of_mul_le_mul_right ?_ P
      rw [sq]
      exact le_trans hi (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
    rw [add_div] at u; linarith

theorem root_bounds : 0.79788 ≤ √(2/π) ∧ √(2/π) ≤ 0.79789 := by
  have h := scale_near
  unfold rootN at h
  norm_num at h ⊢
  constructor <;> linarith [h.1, h.2]

theorem turn_abs (X : ℝ) : |turn X| = √(2/π)*(|X| + 0.044715*|X|^3) := by
  have s := root_bounds.1
  have e : turn X = √(2/π)*(1 + 0.044715*X^2)*X := by unfold turn; ring
  rw [e, abs_mul, abs_of_pos (by positivity)]
  calc √(2/π)*(1 + 0.044715*X^2)*|X| = √(2/π)*(|X| + 0.044715*(X^2*|X|)) := by ring
    _ = _ := by rw [← sq_abs X]; ring

theorem turn_neg {X : ℝ} : turn X < 0 ↔ X < 0 := by
  have s := root_bounds.1
  have e : turn X = √(2/π)*(1 + 0.044715*X^2)*X := by unfold turn; ring
  have p : 0 < √(2/π)*(1 + 0.044715*X^2) := by positivity
  rw [e]
  constructor
  · intro h; by_contra n
    linarith [mul_nonneg p.le (not_lt.mp n)]
  · intro h; exact mul_neg_of_pos_of_neg p h

/-! ### The maker -/

variable {R n : ℕ} {y v w : ℝ}

theorem inner_is {a : Near} (h : |y| ≤ R/2^80) (hR : R ≤ 2^79) (ha : Is y a v) {f : Near → Bool}
    (ok : innerAt R n a f = true) : ∃ m, Is y m (v + 0.044715*v^3) ∧ f m = true := by
  have y1 : |y| ≤ 1 := (small_of h hR).trans (by norm_num)
  unfold innerAt at ok
  obtain ⟨s, hs, ok⟩ := mul_is h hR ha ha ok
  obtain ⟨c, hc, ok⟩ := mul_is h hR hs ha ok
  rw [hold_eq] at ok
  refine ⟨_, ?_, ok⟩
  have d := line_div (c := 1000000) (by decide) y1 (AsIf.Sigmoid1.scaleP 44715 c.p)
  rw [line_scale, show (AsIf.Sigmoid1.scaleP 44715 c.p).length = c.p.length by simp [AsIf.Sigmoid1.scaleP]] at d
  unfold Is at ha hc ⊢
  dsimp only
  rw [line_add]
  have t1 := abs_add_le (v*2^100 - line a.p y) (0.044715*(v*v*v*2^100 - line c.p y))
  have t2 := abs_add_le (v*2^100 - line a.p y + 0.044715*(v*v*v*2^100 - line c.p y))
    (((44715:ℤ):ℝ)*line c.p y/((1000000:ℕ):ℝ) - line (AsIf.Sigmoid1.divP 1000000 (AsIf.Sigmoid1.scaleP 44715 c.p)) y)
  rw [show v*2^100 - line a.p y + 0.044715*(v*v*v*2^100 - line c.p y) +
    (((44715:ℤ):ℝ)*line c.p y/((1000000:ℕ):ℝ) - line (AsIf.Sigmoid1.divP 1000000 (AsIf.Sigmoid1.scaleP 44715 c.p)) y) =
    (v + 0.044715*v^3)*2^100 - (line a.p y + line (AsIf.Sigmoid1.divP 1000000 (AsIf.Sigmoid1.scaleP 44715 c.p)) y) by
      push_cast; ring] at t2
  rw [abs_mul 0.044715, show |(0.044715:ℝ)| = 0.044715 by norm_num] at t1
  have e0 : (0:ℝ) ≤ c.e := Nat.cast_nonneg _
  push_cast at d ha hc t2 ⊢
  norm_num at d ha hc t1 t2 ⊢
  linarith

theorem scale_is (y : ℝ) : Is y ⟨[(rootN : ℤ)], 1⟩ (2*√(2/π)) ∧ Is y ⟨[-(rootN : ℤ)], 1⟩ (-(2*√(2/π))) := by
  have s := scale_near
  have e : (2*√(2/π) - (rootN:ℝ)/2^100)*2^100 = 2*√(2/π)*2^100 - rootN := by field_simp
  have a : 0 ≤ 2*√(2/π)*2^100 - rootN := by rw [← e]; exact mul_nonneg s.1 (by positivity)
  have b : 2*√(2/π)*2^100 - rootN ≤ 1 := by
    rw [← e]
    calc _ ≤ (1:ℝ)/2^100*2^100 := by gcongr; exact s.2
      _ = 1 := by norm_num
  unfold Is
  simp only [line]
  push_cast
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem gate_makes (n d : ℕ) : Makes (gateAt n d) (fun _ => True) gate := by
  intro R z f hR h y hy _
  have y1 : |y| ≤ 1 := (small_of hy hR).trans (by norm_num)
  unfold gateAt at h
  obtain ⟨w, hw, h⟩ := inner_is hy hR (argument_is z y) h
  generalize (z:ℝ)/2^80 + y = X at *
  cases c : decide (z < 0)
  · rw [c, cond_f] at h
    obtain ⟨t, ht, h⟩ := mul_is hy hR (scale_is y).2 hw h
    rw [show -(2*√(2/π))*(X + 0.044715*X^3) = -(2*turn X) by unfold turn; ring] at ht
    obtain ⟨m, k, hm, h⟩ := exp_is hy hR ht h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨k0, h⟩ := h
    rw [hold_eq] at h
    have sh : Is y (AsIf.Softplus.shift k m) (exp (-(2*turn X))) := by
      have := shift_is k0 y1 hm
      rwa [show exp (-(2*turn X))/2^k*2^k = exp (-(2*turn X)) by field_simp] at this
    obtain ⟨D, hD, h⟩ := add_is (one_is y) sh h
    obtain ⟨-, q, hq, h⟩ := div_is hy (one_is y) hD h
    exact ⟨q, 0, by rw [zpow_zero, div_one, gate_eq]; exact hq, h⟩
  · rw [c, cond_t] at h
    obtain ⟨t, ht, h⟩ := mul_is hy hR (scale_is y).1 hw h
    rw [show 2*√(2/π)*(X + 0.044715*X^3) = 2*turn X by unfold turn; ring] at ht
    obtain ⟨m, k, hm, h⟩ := exp_is hy hR ht h
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨k0, h⟩ := h
    rw [hold_eq] at h
    have sh : Is y (AsIf.Softplus.shift k m) (exp (2*turn X)) := by
      have := shift_is k0 y1 hm
      rwa [show exp (2*turn X)/2^k*2^k = exp (2*turn X) by field_simp] at this
    obtain ⟨D, hD, h⟩ := add_is (one_is y) sh h
    obtain ⟨-, q, hq, h⟩ := div_is hy hm hD h
    refine ⟨q, k, ?_, h⟩
    have e : gate X = exp (2*turn X)/(1 + exp (2*turn X)) := by
      have := exp_pos (2*turn X)
      rw [gate_eq, exp_neg]; field_simp; ring
    rw [e, div_right_comm]; exact hq

/-- **The maker describes the magnitude.** -/
theorem gelu_makes (neg : Bool) (n d : ℕ) :
    Makes (geluAt neg n d) (fun _ => True) (fun X => cond neg (-X) X*gate X) := by
  intro R z f hR h y hy _
  unfold geluAt at h
  obtain ⟨S, k, hS, h⟩ := gate_makes n d R z _ hR h y hy trivial
  have a : Is y (cond neg ⟨[-(z*((2^20 : ℕ) : ℤ)), -((2^100 : ℕ) : ℤ)], 0⟩ (AsIf.Sigmoid1.argumentAt z))
      (cond neg (-(z/2^80 + y)) (z/2^80 + y)) := by
    cases neg
    · exact argument_is z y
    · unfold Is
      simp only [line, Bool.cond_true]
      push_cast
      exact le_of_eq (abs_eq_zero.mpr (by ring))
  obtain ⟨F, hF, h⟩ := mul_is hy hR a hS h
  exact ⟨F, k, by dsimp only; rwa [mul_div_assoc], h⟩

/-! ### Exact steps -/

/-- Half of an even number of units. -/
theorem half_exact {a : W} (fa : finite a) (h : (2:ℤ) ∣ val a) :
    finite (fmul 0x3f000000#32 a) ∧ real (fmul 0x3f000000#32 a) = real a/2 := by
  obtain ⟨c, hc⟩ := h
  have fq : finite 0x3f000000#32 := by unfold finite; decide
  have vq : val 0x3f000000#32 = 2^148 := by decide +kernel
  obtain ⟨m, s, e, m1, m2, s1⟩ := mantissa fa
  have fit : Fits F c := by
    rcases Nat.eq_zero_or_pos s with rfl | g
    · refine fits_of c.natAbs 0 (by simp) ?_ (by decide)
      rw [pow_zero, mul_one] at e; omega
    · refine fits_of m (s-1) ?_ (by omega) (by omega)
      have : 2^s = 2*2^(s-1) := by rw [← pow_succ']; congr 1; omega
      rw [this, Nat.mul_left_comm] at e
      omega
  obtain ⟨f, v⟩ := mul_exact (y := c) fq fa (by rw [hc, vq]; ring) fit
  refine ⟨f, ?_⟩
  change real (mul _ a) = _
  unfold real
  rw [v, hc]; push_cast; ring

theorem double_exact {a : W} (fa : finite a) (h : |real a| ≤ 2^100) :
    finite (fmul (fneg 0x40000000#32) a) ∧ real (fmul (fneg 0x40000000#32) a) = -(2*real a) := by
  have fq : finite (fneg 0x40000000#32) := by unfold finite; decide
  have vq : val (fneg 0x40000000#32) = -2^150 := by decide +kernel
  obtain ⟨m, s, e, m1, m2, s1⟩ := mantissa fa
  have top : (val a).natAbs ≤ 2^249 := by
    have T : (0:ℝ) < 2^149 := by positivity
    unfold real at h
    rw [abs_div, abs_of_pos T, div_le_iff₀ T, abs_int] at h
    have : ((val a).natAbs : ℝ) ≤ ((2^249 : ℕ) : ℝ) := h.trans (by norm_num)
    exact_mod_cast this
  have s2 : s + 1 ≤ 252 := by
    by_contra lt
    have : 2^23*2^252 ≤ m*2^s := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [← e] at this
    exact absurd (this.trans top) (by decide)
  have fit : Fits F (-(2*val a)) := by
    refine fits_of m (s+1) ?_ (by omega) s2
    rw [Int.natAbs_neg, Int.natAbs_mul, e, pow_succ]
    change 2*(m*2^s) = _
    ring
  obtain ⟨f, v⟩ := mul_exact (y := -(2*val a)) fq fa (by rw [vq]; ring) fit
  refine ⟨f, ?_⟩
  change real (mul _ a) = _
  unfold real
  rw [v]; push_cast; ring

/-- The product of two pairs is normalized. -/
theorem mul_own {r s : DF} (hr : Ok r) (hs : Ok s) (hi : |real r.hi * real s.hi| ≤ 2^90)
    (low : 1/2^60 ≤ |real r.hi * real s.hi|) : ∃ x, Alg.Pair x (asif_df_mul r s) := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := prod_real hr.hi hs.hi (hi.trans (by norm_num))
  unfold asif_df_mul
  dsimp only
  generalize asif_df_2prod r.hi s.hi = P at *
  have m1 := mul_small (z := real s.hi) hr.small
  have m2 := mul_small (z := real r.hi) hs.small
  rw [mul_comm (real s.lo), mul_comm (real s.hi)] at m2
  generalize real r.hi*real s.hi = M at *
  generalize hA : real r.lo*real s.hi = A at *
  generalize hB : real r.hi*real s.lo = B at *
  have t1 := abs_add_le A (real P.lo)
  obtain ⟨f1, e1⟩ := fma_real hr.lo hs.hi p2 (by rw [hA]; crunch)
  rw [hA] at e1
  have n1 := abs_near e1
  generalize fmaf r.lo s.hi P.lo = L1 at *
  have t2 := abs_add_le B (real L1)
  obtain ⟨f2, e2⟩ := fma_real hr.hi hs.lo f1 (by rw [hB]; crunch)
  rw [hB] at e2
  have n2 := abs_near e2
  generalize fmaf r.hi s.lo L1 = L2 at *
  have back := abs_near (x := M) (y := real P.hi) (le_of_eq_of_le (abs_sub_comm _ _) p4)
  have n3 := abs_near p4
  have t3 := abs_add_le (real P.hi) (real L2)
  exact ⟨_, fast_pair p1 f2 (by crunch) (by crunch)⟩

/-! ### The argument of the exponential -/

theorem self {r : DF} (o : Ok r) : Rel r (dv r) 0 := ⟨o, by rw [_root_.sub_self, abs_zero]; positivity⟩

theorem root_near : Rel AsIf.GeluTanh.root (√(2/π)) 0.023 := by
  have s := scale_near
  unfold rootN at s
  have a : real 0x3f4c422a#32 = 6693141/2^23 := (real_const (q := 6693141/2^23) (by decide +kernel)).trans (by norm_num)
  have b : real 0xb2c2bc9b#32 = -(12762267/2^49) := (real_const (q := -(12762267/2^49)) (by decide +kernel)).trans (by norm_num)
  refine ⟨⟨by unfold finite AsIf.GeluTanh.root; decide, by unfold finite AsIf.GeluTanh.root; decide, ?_⟩, ?_⟩
  · unfold AsIf.GeluTanh.root; rw [a, b]; norm_num [abs_of_pos]
  · rw [abs_of_pos (by linarith [root_bounds.1] : 0 < √(2/π))]
    unfold dv AsIf.GeluTanh.root; rw [a, b, abs_le]
    norm_num at s ⊢
    constructor <;> linarith [s.1, s.2]

theorem cubic_near : Rel cubic 0.044715 0.33 := by
  have a : real 0x3d372713#32 = 12003091/2^28 := (real_const (q := 12003091/2^28) (by decide +kernel)).trans (by norm_num)
  have b : real 0x30d4801f#32 = 13926431/2^53 := (real_const (q := 13926431/2^53) (by decide +kernel)).trans (by norm_num)
  refine ⟨⟨by unfold finite cubic; decide, by unfold finite cubic; decide, ?_⟩, ?_⟩
  · unfold cubic; rw [a, b]; norm_num [abs_of_pos]
  · unfold dv cubic; rw [a, b, show |(0.044715:ℝ)| = 0.044715 by norm_num, abs_le]; constructor <;> norm_num

theorem angle_near {x : W} (fx : finite x) (lo : 1/2^20 ≤ |real x|) (hi : |real x| ≤ 12) :
    Rel (angle x) (turn (real x)) 15.45 := by
  obtain ⟨o, e⟩ := square_ok fx (le_trans (by norm_num) lo) (hi.trans (by norm_num))
  have s := self o
  rw [e] at s
  obtain ⟨A, hA⟩ : ∃ A, A = |real x| := ⟨_, rfl⟩
  have sq : real x*real x = A*A := by rw [hA, abs_mul_abs_self]
  rw [← hA] at lo hi
  have A0 : 0 < A := lt_of_lt_of_le (by positivity) lo
  have z0 : 1/2^40 ≤ A*A := by
    calc (1:ℝ)/2^40 = 1/2^20*(1/2^20) := by norm_num
      _ ≤ _ := by gcongr
  have z1 : A*A ≤ 144 := by
    calc A*A ≤ 12*12 := by gcongr
      _ = _ := by norm_num
  have c0 : 0 < 0.044715*(real x*real x) := by rw [sq]; positivity
  have m1 := cubic_near.mul s (by norm_num) (by norm_num) (by norm_num) (τ := 6.34)
    (by rw [abs_of_pos c0, sq]; norm_num at z0 ⊢; linarith) (by rw [abs_of_pos c0, sq]; norm_num; linarith) (by norm_num)
  obtain ⟨f1, r1⟩ := one_word
  have m2 := m1.addf f1 (by norm_num) (τ := 7.4)
    (by rw [r1, abs_of_pos c0, abs_of_pos (by linarith)]; linarith)
    (by rw [r1, abs_of_pos c0, abs_one, sq]; norm_num; linarith)
    (by rw [r1, abs_of_pos c0, abs_of_pos (by linarith), sq]; linarith)
  rw [r1] at m2
  have g0 : 1 ≤ 0.044715*(real x*real x) + 1 := by linarith
  have g1 : 0.044715*(real x*real x) + 1 ≤ 8 := by rw [sq]; linarith
  have q1 : |(0.044715*(real x*real x) + 1)*real x| = (0.044715*(real x*real x) + 1)*A := by
    rw [abs_mul, abs_of_pos (by linarith), hA]
  have k0 : A ≤ (0.044715*(real x*real x) + 1)*A := le_mul_of_one_le_left A0.le g0
  have k1 : (0.044715*(real x*real x) + 1)*A ≤ 96 := by
    calc (0.044715*(real x*real x) + 1)*A ≤ 8*12 := by gcongr
      _ = _ := by norm_num
  have m3 := m2.mulf fx (Q := real x) (ε := 0) (by rw [_root_.sub_self, abs_zero]; positivity) (by norm_num) (by norm_num)
    (by norm_num) (τ := 9.41) (by rw [q1]; norm_num at lo ⊢; linarith) (by rw [q1]; norm_num; linarith) (by norm_num)
  obtain ⟨s0, s1⟩ := root_bounds
  have q2 : |√(2/π)*((0.044715*(real x*real x) + 1)*real x)| = √(2/π)*((0.044715*(real x*real x) + 1)*A) := by
    rw [abs_mul, q1, abs_of_pos (by linarith)]
  have l0 : 0.79*A ≤ √(2/π)*((0.044715*(real x*real x) + 1)*A) := by gcongr; linarith
  have l1 : √(2/π)*((0.044715*(real x*real x) + 1)*A) ≤ 1*96 := by gcongr; linarith
  have m4 := root_near.mul m3 (by norm_num) (by norm_num) (by norm_num) (τ := 15.45)
    (by rw [q2]; norm_num at lo ⊢; linarith) (by rw [q2]; norm_num; linarith) (by norm_num)
  rw [show √(2/π)*((0.044715*(real x*real x) + 1)*real x) = turn (real x) by unfold turn; ring] at m4
  exact m4

/-- The size of the argument. -/
theorem turn_size {X : ℝ} (lo : 1/2^20 ≤ |X|) (hi : |X| ≤ 12) : 1/2^21 ≤ |turn X| ∧ |turn X| ≤ 71.4 := by
  obtain ⟨s0, s1⟩ := root_bounds
  have A := abs_nonneg X
  rw [turn_abs]
  have c : |X|^3 ≤ 12^3 := by gcongr
  constructor
  · calc (1:ℝ)/2^21 ≤ 0.79*(1/2^20) := by norm_num
      _ ≤ 0.79*(|X| + 0.044715*|X|^3) := by gcongr; linarith [show 0 ≤ 0.044715*|X|^3 by positivity]
      _ ≤ _ := by gcongr; linarith
  · calc √(2/π)*(|X| + 0.044715*|X|^3) ≤ 0.79789*(12 + 0.044715*12^3) := by gcongr
      _ ≤ _ := by norm_num

theorem argument_near {x : W} (fx : finite x) (lo : 1/2^20 ≤ |real x|) (hi : |real x| ≤ 12) :
    Rel (argument x) (-(2*turn (real x))) 15.45 := by
  have a := angle_near fx lo hi
  obtain ⟨t0, t1⟩ := turn_size lo hi
  obtain ⟨h1, h2⟩ := a.hi (by norm_num)
  have h3 := a.lo (by norm_num)
  obtain ⟨g1, e1⟩ := double_exact a.ok.hi (by norm_num [-abs_nonneg] at h2 ⊢; linarith)
  obtain ⟨g2, e2⟩ := double_exact a.ok.lo (by norm_num [-abs_nonneg] at h3 ⊢; linarith)
  refine ⟨⟨g1, g2, ?_⟩, ?_⟩
  · change |real (fmul _ _)| ≤ 1/2^24*|real (fmul _ _)|
    rw [e1, e2, abs_neg, abs_neg, abs_mul, abs_mul, show |(2:ℝ)| = 2 by norm_num]
    have := a.ok.small
    linarith
  · have d : dv (argument x) = -(2*dv (angle x)) := by
      change real (fmul _ _) + real (fmul _ _) = _
      rw [e1, e2]; unfold dv; ring
    rw [d, show -(2*dv (angle x)) - -(2*turn (real x)) = -(2*(dv (angle x) - turn (real x))) by ring, abs_neg, abs_neg,
      abs_mul, abs_mul, show |(2:ℝ)| = 2 by norm_num]
    have := a.err
    linarith

theorem rate_rel : Rel rateWords (1/log 2) 0.09 := by
  obtain ⟨o, e, -⟩ := rateWords_near
  obtain ⟨l1, l2⟩ := ln2_bounds
  refine ⟨o, e.trans ?_⟩
  have : 1.44 ≤ 1/log 2 := by rw [le_div_iff₀ (by linarith)]; linarith
  rw [abs_of_pos (by linarith)]
  norm_num at this ⊢; linarith

/-- The product with `1/ln 2`. -/
theorem product_near {x : W} (fx : finite x) (lo : 1/2^20 ≤ |real x|) (hi : |real x| ≤ 12) :
    Exp.Pair (product (argument x)).hi (product (argument x)).lo ∧ |real (product (argument x)).hi| ≤ 250 ∧
    |dv (product (argument x)) - -(2*turn (real x))/log 2| ≤ 21.55/2^48*|2*turn (real x)/log 2| := by
  have a := argument_near fx lo hi
  obtain ⟨t0, t1⟩ := turn_size lo hi
  obtain ⟨l1, l2⟩ := ln2_bounds
  rw [← AsIf.Exp.product_eq]
  change Exp.Pair (asif_df_mul rateWords _).hi (asif_df_mul rateWords _).lo ∧ |real (asif_df_mul rateWords _).hi| ≤ 250 ∧
    |dv (asif_df_mul rateWords _) - _| ≤ _
  have size : |1/log 2*-(2*turn (real x))| = 2*|turn (real x)|/log 2 := by
    rw [mul_neg, abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1/log 2), show |(2:ℝ)| = 2 by norm_num]; ring
  have b0 : 1/2^21 ≤ |1/log 2*-(2*turn (real x))| := by
    rw [size, le_div_iff₀ (by linarith)]; norm_num [-abs_nonneg] at t0 ⊢; linarith
  have b1 : |1/log 2*-(2*turn (real x))| ≤ 206.1 := by
    rw [size, div_le_iff₀ (by linarith)]; norm_num [-abs_nonneg] at t1 ⊢; linarith
  have p := rate_rel.mul a (by norm_num) (by norm_num) (by norm_num) (τ := 21.55) (le_trans (by norm_num) b0)
    (b1.trans (by norm_num)) (by norm_num)
  obtain ⟨r1, r2⟩ := rate_rel.hi (by norm_num)
  obtain ⟨s1, s2⟩ := a.hi (by norm_num)
  have M : |real rateWords.hi * real (argument x).hi| ≤ (1 + 1/2^20)*|1/log 2*-(2*turn (real x))| ∧
      (1 - 1/2^20)*|1/log 2*-(2*turn (real x))| ≤ |real rateWords.hi * real (argument x).hi| := by
    rw [abs_mul, abs_mul]
    constructor
    · calc |real rateWords.hi| * |real (argument x).hi| ≤ ((1 + 1/2^22)*|1/log 2|)*((1 + 1/2^22)*|-(2*turn (real x))|) := by gcongr
        _ = (1 + 1/2^22)^2*(|1/log 2| * |-(2*turn (real x))|) := by ring
        _ ≤ _ := by gcongr; norm_num
    · calc (1 - 1/2^20)*(|1/log 2| * |-(2*turn (real x))|) ≤ (1 - 1/2^22)^2*(|1/log 2| * |-(2*turn (real x))|) := by
            gcongr; norm_num
        _ = ((1 - 1/2^22)*|1/log 2|)*((1 - 1/2^22)*|-(2*turn (real x))|) := by ring
        _ ≤ _ := mul_le_mul r1 s1 (mul_nonneg (by norm_num) (abs_nonneg _)) (abs_nonneg _)
  obtain ⟨y, own⟩ := mul_own rate_rel.ok a.ok (by norm_num [-abs_nonneg, -abs_mul] at M b1 ⊢; linarith)
    (by norm_num [-abs_nonneg, -abs_mul] at M b0 ⊢; linarith)
  obtain ⟨h1, h2⟩ := p.hi (by norm_num)
  have e := p.err
  generalize asif_df_mul rateWords (argument x) = t at *
  have top : |real t.hi| ≤ 250 := by norm_num [-abs_nonneg, -abs_mul] at h2 b1 ⊢; linarith
  refine ⟨to_pair own ?_ (top.trans (by norm_num)), top, ?_⟩
  · intro z; rw [z, abs_zero] at h1; norm_num [-abs_nonneg, -abs_mul] at h1 b0; linarith
  · rw [show -(2*turn (real x))/log 2 = 1/log 2*-(2*turn (real x)) by ring]
    refine e.trans (le_of_eq ?_)
    rw [size, abs_div, abs_mul, show |(2:ℝ)| = 2 by norm_num, abs_of_pos (by linarith : 0 < log 2)]

/-! ### The exponential -/

/-- **`2^t` for a pair `t`.** -/
theorem power_exact {t : DF} (pt : Exp.Pair t.hi t.lo) (top : |real t.hi| ≤ 250) :
    Inline ((2:ℝ)^(dv t)) 17.001 (power t) (scaleOf t) := by
  have ps := AsIf.Exp.power_spec pt (by
    have T : (0:ℝ) < 2^149 := by positivity
    unfold real at top
    rw [abs_div, abs_of_pos T, div_le_iff₀ T, abs_int] at top
    have : ((val t.hi).natAbs : ℝ) ≤ ((2^157 : ℕ) : ℝ) := top.trans (by norm_num)
    exact_mod_cast this)
  have small : (scaleOf t).toInt.natAbs ≤ 512 := by
    obtain ⟨n, -, -, hn, hk, -⟩ := ps.parts
    omega
  have r := power_real ps le_rfl (by norm_num) (y := dv t) (by
    push_cast
    rw [← Softsign.real_rv, ← Softsign.real_rv]
    change |dv t - dv t| ≤ _
    rw [_root_.sub_self, abs_zero]; positivity)
  refine ⟨ps.pair, small, r.1.trans ?_, r.2.1, r.2.2⟩
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  push_cast; norm_num

/-- An error of the exponent. -/
theorem power_shift {a X ε : ℝ} (h : |a - X/log 2| ≤ ε/2^48*|X/log 2|) (hX : |X| ≤ 145) (_ε0 : 0 ≤ ε) (ε1 : ε ≤ 30) :
    |(2:ℝ)^a - exp X| ≤ 1.0001*ε*|X|/2^48*exp X := by
  obtain ⟨l1, l2⟩ := ln2_bounds
  have lp : 0 < log 2 := by linarith
  have X0 := abs_nonneg X
  obtain ⟨u, hu⟩ : ∃ u, u = log 2*(a - X/log 2) := ⟨_, rfl⟩
  have e : (2:ℝ)^a = exp X*exp u := by
    rw [rpow_def_of_pos (by norm_num), ← exp_add, hu]; congr 1; field_simp; ring
  have u1 : |u| ≤ ε/2^48*|X| := by
    rw [hu, abs_mul, abs_of_pos lp]
    calc log 2*|a - X/log 2| ≤ log 2*(ε/2^48*|X/log 2|) := by gcongr
      _ = _ := by rw [abs_div, abs_of_pos lp]; field_simp
  have u2 : |u| ≤ 1/2^20 := by
    refine u1.trans ?_
    calc ε/2^48*|X| ≤ 30/2^48*145 := by gcongr
      _ ≤ _ := by norm_num
  have s := abs_exp_sub_one_sub_id_le (x := u) (u2.trans (by norm_num))
  have sq : u^2 ≤ 1/2^20*|u| := by rw [← sq_abs, pow_two]; gcongr
  have t := abs_add_le (exp u - 1 - u) u
  rw [sub_add_cancel] at t
  have E := exp_pos X
  rw [e, show exp X*exp u - exp X = (exp u - 1)*exp X by ring, abs_mul, abs_of_pos E]
  refine mul_le_mul_of_nonneg_right ?_ E.le
  have : |exp u - 1| ≤ 1.0001*|u| := by norm_num [-abs_nonneg] at sq ⊢; linarith [abs_nonneg u]
  calc |exp u - 1| ≤ 1.0001*(ε/2^48*|X|) := by linarith
    _ = _ := by ring

theorem Rel.move {r : DF} {Y Z δ ρ : ℝ} (h : Rel r Z δ) (near : |Z - Y| ≤ ρ/2^48*|Y|) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 100)
    (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 5000) : Rel r Y (δ + ρ + 1/2^10) := by
  refine ⟨h.ok, ?_⟩
  have Z1 := abs_near near
  have t := abs_sub_le (dv r) Z Y
  have Y0 := abs_nonneg Y
  have cross : δ/2^48*(ρ/2^48*|Y|) ≤ 1/2^10/2^48*|Y| := by
    calc δ/2^48*(ρ/2^48*|Y|) ≤ 100/2^48*(5000/2^48*|Y|) := by gcongr
      _ = 100*5000/2^96*|Y| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) Y0
  have a : δ/2^48*|Z| ≤ δ/2^48*(|Y| + ρ/2^48*|Y|) := by gcongr
  have := h.err
  rw [show (δ + ρ + 1/2^10)/2^48*|Y| = δ/2^48*|Y| + ρ/2^48*|Y| + 1/2^10/2^48*|Y| by ring]
  linarith [show δ/2^48*(|Y| + ρ/2^48*|Y|) = δ/2^48*|Y| + δ/2^48*(ρ/2^48*|Y|) by ring]

/-! ### The quotient -/

/-- **`x/(1 + Y)`** from the power. -/
theorem near_value {x : W} {v : DF} {k : W} {Y Z ρ τ : ℝ} (fx : finite x) (I : Inline Z 17.001 v k)
    (Y0 : 0 < Y) (near' : |Z - Y| ≤ ρ/2^48*Y) (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 4000) (k1 : -70 ≤ k.toInt) (k2 : k.toInt ≤ 54)
    (lo : 1/2^20 ≤ |real x|) (hi : |real x| ≤ 12) (hτ : 1.01 + (19.03 + ρ)*Y ≤ τ*(1 + Y)) (τ1 : τ ≤ 4090) :
    ∃ V, Rounds V (fadd (near x v k).hi (near x v k).lo) ∧ |V - real x/(1 + Y)| ≤ (τ + 7.1)/2^48*|real x/(1 + Y)| := by
  have e := Rel.move (Y := Y) (scaled_near I (by norm_num) (by norm_num) k1 (by omega)) (by rwa [abs_of_pos Y0]) (by norm_num)
    (by norm_num) ρ0 (by linarith)
  have τ0 : 0 ≤ τ := by
    by_contra m
    have a : τ*(1 + Y) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_le.mp m).le (by linarith)
    have : 0 ≤ (19.03 + ρ)*Y := by positivity
    linarith
  -- The size of the power.
  have top : Y ≤ 2.1*2^54 := by
    have a := I.high
    have b : (2:ℝ)^k.toInt ≤ 2^54 := by
      rw [show (2:ℝ)^54 = 2^(54:ℤ) by norm_cast]; exact zpow_le_zpow_right₀ (by norm_num) k2
    have c : Z*(2:ℝ)^(-k.toInt)*2^k.toInt = Z := by rw [mul_assoc, ← zpow_add₀ (by norm_num)]; simp
    have : Z ≤ 2.02*2^54 := by rw [← c]; gcongr
    have d := (abs_le.mp near').1
    have s : ρ/2^48*Y ≤ 1/2^30*Y := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity); rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith
    norm_num at this d s ⊢; linarith
  obtain ⟨f1, r1⟩ := one_word
  have D := e.addf f1 (by norm_num; linarith) (τ := τ)
    (by rw [r1, abs_of_pos Y0, abs_of_pos (by linarith)]; linarith)
    (by rw [r1, abs_of_pos Y0, abs_one]; norm_num at top ⊢; linarith)
    (by
      rw [r1, abs_of_pos Y0, abs_of_pos (by linarith), add_comm Y 1]
      have : 0 ≤ Y := Y0.le
      norm_num at hτ ⊢; linarith)
  rw [r1, add_comm Y 1] at D
  obtain ⟨q, -⟩ := (rel_word fx).div D (by norm_num) τ0 (by norm_num; linarith) (by linarith)
    (by norm_num at top ⊢; linarith) (le_trans (by norm_num) lo) (hi.trans (by norm_num)) (τ := τ + 7.1) (by linarith)
  change Rel (near x v k) _ _ at q
  have xp : 0 < |real x| := lt_of_lt_of_le (by positivity) lo
  have big : 0 < |real x/(1 + Y)| := by rw [abs_div, abs_of_pos (by linarith : 0 < 1 + Y)]; positivity
  refine ⟨dv (near x v k), nearest_sum q.ok.hi q.ok.lo ?_, q.err⟩
  intro z
  have e0 : dv (near x v k) = 0 := z
  have a := q.err
  rw [e0, zero_sub, abs_neg] at a
  have : (τ + 7.1)/2^48*|real x/(1 + Y)| ≤ 1/2^10*|real x/(1 + Y)| := by
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith
  have := a.trans this; linarith

/-- The same for a large power: the 1 is left out. -/
theorem far_value {x : W} {v : DF} {k : W} {Y Z ρ : ℝ} (fx : finite x) (I : Inline Z 17.001 v k)
    (Y0 : 0 < Y) (near' : |Z - Y| ≤ ρ/2^48*Y) (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 4000) (hk : 55 ≤ k.toInt)
    (lo : 1 ≤ |real x|) (hi : |real x| ≤ 12) :
    ∃ V, Rounds V (asif_mc_scale_df_pow2 (asif_df_div ⟨x, 0x00000000#32⟩ v) (-k)) ∧
      |V - real x/(1 + Y)| ≤ (26 + ρ)/2^48*|real x/(1 + Y)| := by
  obtain ⟨Z0, v1, v2, v3, -⟩ := I.sizes (by norm_num) (by norm_num)
  have L := I.low
  have H := I.high
  have er := I.err
  have P : (0:ℝ) < 2^(-k.toInt) := by positivity
  obtain ⟨S, hS⟩ : ∃ S, S = Z*(2:ℝ)^(-k.toInt) := ⟨_, rfl⟩
  rw [← hS] at L H er
  have Sp : 0 < S := by linarith
  have vR : Rel v S 17.001 := by
    refine ⟨⟨I.pair.hi, I.pair.lo, ?_⟩, by rw [abs_of_pos Sp]; exact er⟩
    rw [abs_of_pos (by linarith : 0 < real v.hi)]
    exact v3.trans (le_of_eq (by ring))
  obtain ⟨q, y, own⟩ := (rel_word fx).div vR (by norm_num) (by norm_num) (by norm_num) (by linarith)
    (by norm_num; linarith) (le_trans (by norm_num) lo) (hi.trans (by norm_num)) (τ := 24.11) (by norm_num)
  have xp : 0 < |real x| := by linarith
  have size : |real x/S| = |real x|/S := by rw [abs_div, abs_of_pos Sp]
  have q0 : 0.4 ≤ |real x/S| := by rw [size, le_div_iff₀ Sp]; linarith
  have q1 : |real x/S| ≤ 13 := by rw [size, div_le_iff₀ Sp]; linarith
  obtain ⟨g1, g2⟩ := q.hi (by norm_num)
  have re := q.err
  generalize asif_df_div ⟨x, 0#32⟩ v = r at *
  have n1 := abs_near re
  have n2 := abs_near (x := real x/S) (y := dv r) (le_of_eq_of_le (abs_sub_comm _ _) re)
  have nk : (-k).toInt = -k.toInt := by rw [BitVec.toInt_neg, Int.bmod_eq_of_le] <;> have := I.small <;> omega
  have sc := scale_rounds (t := r) (k := -k) (to_pair own (by
      intro z; rw [z, abs_zero] at g1; norm_num [-abs_nonneg] at g1 q0; linarith)
      (by norm_num [-abs_nonneg] at g2 q1 ⊢; linarith))
    (by change 0.1 ≤ |dv r|; norm_num [-abs_nonneg] at *; linarith) (by change |dv r| ≤ _; norm_num [-abs_nonneg] at *; linarith)
    (by rw [nk]; have := I.small; omega)
  rw [nk] at sc
  refine ⟨_, sc, ?_⟩
  change |dv r*2^(-k.toInt) - _| ≤ _
  -- Without the 1.
  have big : 2^54 ≤ Z := by
    have b : (2:ℝ)^(55:ℤ) ≤ 2^k.toInt := zpow_le_zpow_right₀ (by norm_num) hk
    have c : Z = S*2^k.toInt := by rw [hS, mul_assoc, ← zpow_add₀ (by norm_num)]; simp
    rw [c]
    calc (2:ℝ)^54 ≤ 0.98*2^(55:ℤ) := by norm_num
      _ ≤ _ := by gcongr
  have w := abs_le.mp near'
  have s : ρ/2^48*Y ≤ 1/2^30*Y := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity); rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith
  have D : 0 < 1 + Y := by linarith
  have key : |real x/Z - real x/(1 + Y)| ≤ (ρ + 1)/2^48*|real x/(1 + Y)| := by
    rw [show real x/Z - real x/(1 + Y) = (1 + Y - Z)/Z*(real x/(1 + Y)) by field_simp, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_div, abs_of_pos Z0, div_le_iff₀ Z0]
    have a : |1 + Y - Z| ≤ 1 + ρ/2^48*Y := by rw [abs_le]; constructor <;> linarith
    have b : Y ≤ (1 + 1/2^29)*Z := by norm_num at s w ⊢; linarith
    have c : ρ/2^48*Y ≤ ρ/2^48*Z + 1/2^60*Z := by
      calc ρ/2^48*Y ≤ ρ/2^48*((1 + 1/2^29)*Z) := by gcongr
        _ = ρ/2^48*Z + ρ/2^48*(1/2^29)*Z := by ring
        _ ≤ ρ/2^48*Z + 4000/2^48*(1/2^29)*Z := by gcongr
        _ ≤ _ := by
          have : (4000:ℝ)/2^48*(1/2^29)*Z ≤ 1/2^60*Z := by gcongr; norm_num
          linarith
    rw [add_div, add_mul]
    norm_num at a b c big ⊢; linarith
  have e2 : real x/Z = real x/S*2^(-k.toInt) := by rw [hS]; field_simp
  have first : |dv r*2^(-k.toInt) - real x/Z| ≤ 24.11/2^48*|real x/Z| := by
    rw [e2, ← sub_mul, abs_mul, abs_mul (real x/S), abs_of_pos P, ← mul_assoc]
    gcongr
  have n3 := abs_near key
  have t := abs_sub_le (dv r*2^(-k.toInt)) (real x/Z) (real x/(1 + Y))
  have f2 := abs_nonneg (real x/(1 + Y))
  have small : (ρ + 1)/2^48*|real x/(1 + Y)| ≤ 1/2^30*|real x/(1 + Y)| := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity); rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith
  rw [show (26 + ρ)/2^48*|real x/(1 + Y)| = (ρ + 1)/2^48*|real x/(1 + Y)| + 25/2^48*|real x/(1 + Y)| by ring]
  norm_num [-abs_nonneg] at first n3 t small ⊢; linarith

/-! ### Ordinary inputs -/

/-- The error bound of the arithmetic for `|x| ≥ 2^-13`, in units of `2^-48`. -/
noncomputable def limit (X : ℝ) : ℝ := if X < 0 then 28 + 36.1*|X| + 1.62*|X|^3 else 26

theorem exp_low {t : ℝ} (h : t ≤ 36) : 1/2^54 ≤ exp (-t) := by
  have l := ln2_bounds
  have : (1:ℝ)/2^54 = exp (-(log 2*(54:ℕ))) := by
    rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]
  rw [this]
  exact exp_le_exp.mpr (by push_cast; norm_num at l ⊢; linarith [l.1])

/-- **The value of the arithmetic for `|x| ≥ 2^-13`.** -/
theorem outcome_value {x : W} (fx : finite x) (lo : 1/2^20 ≤ |real x|) (hi : |real x| ≤ 12) (top : real x ≤ 7)
    (sg : 2^31 ≤ x.toNat ↔ real x < 0) :
    ∃ V, Rounds V (outcome x) ∧ |V - real x*gate (real x)| ≤ limit (real x)/2^48*|real x*gate (real x)| := by
  have A := abs_nonneg (real x)
  obtain ⟨pp, pt, pn⟩ := product_near fx lo hi
  obtain ⟨t0, t1⟩ := turn_size lo hi
  obtain ⟨s0, s1⟩ := root_bounds
  have I := power_exact pp pt
  have size : |-(2*turn (real x))| = 2*|turn (real x)| := by rw [abs_neg, abs_mul, show |(2:ℝ)| = 2 by norm_num]
  have near := power_shift (X := -(2*turn (real x))) (ε := 21.55)
    (by rwa [neg_div, abs_neg, ← neg_div]) (by rw [size]; linarith) (by norm_num) (by norm_num)
  rw [size] at near
  have Y0 := exp_pos (-(2*turn (real x)))
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 1.0001*21.55*(2*|turn (real x)|) := ⟨_, rfl⟩
  have ρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have ρ1 : ρ ≤ 3100 := by rw [hρ]; linarith
  rw [← hρ] at near
  have L := I.low
  have H := I.high
  have target : real x*gate (real x) = real x/(1 + exp (-(2*turn (real x)))) := by rw [gate_eq]; ring
  rw [target]
  unfold outcome
  rw [AsIf.Exp.core_eq]
  dsimp only
  generalize power (product (argument x)) = v at *
  generalize scaleOf (product (argument x)) = k at *
  generalize (2:ℝ)^(dv (product (argument x))) = Z at *
  unfold last
  rw [AsIf.Alg.sign_test, show BitVec.sle 55#32 k = decide (55 ≤ k.toInt) from rfl]
  have w := abs_le.mp near
  have s : ρ/2^48*exp (-(2*turn (real x))) ≤ 1/2^30*exp (-(2*turn (real x))) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity); rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith
  by_cases m : real x < 0
  · -- The bound for a negative input.
    have goal : 26.2 + ρ ≤ limit (real x) := by
      unfold limit
      rw [ite_eq_left m, hρ, turn_abs]
      have : √(2/π)*(|real x| + 0.044715*|real x|^3) ≤ 0.79789*(|real x| + 0.044715*|real x|^3) := by gcongr
      have c : 0 ≤ |real x|^3 := by positivity
      norm_num [-abs_nonneg] at this ⊢; linarith
    have tn := turn_neg.mpr m
    have Y1 : 1 ≤ exp (-(2*turn (real x))) := one_le_exp (by linarith)
    rw [decide_eq_true (sg.mpr m), Bool.true_and]
    by_cases c : 55 ≤ k.toInt
    · rw [decide_eq_true c, cond_t]
      have x1 : 1 ≤ |real x| := by
        by_contra n
        have n := (not_le.mp n).le
        have b : (2:ℝ)^(-k.toInt) ≤ 2^(-55:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have t2 : 2*|turn (real x)| ≤ 2 := by
          rw [turn_abs]
          have c3 : |real x|^3 ≤ 1^3 := by gcongr
          have : √(2/π)*(|real x| + 0.044715*|real x|^3) ≤ 0.79789*(1 + 0.044715*1^3) := by gcongr
          norm_num [-abs_nonneg] at this ⊢; linarith
        have t3 : exp (-(2*turn (real x))) ≤ 8 := by
          have : -(2*turn (real x)) ≤ 2 := by rw [abs_of_neg tn] at t2; linarith
          calc exp (-(2*turn (real x))) ≤ exp 2 := exp_le_exp.mpr this
            _ = exp 1*exp 1 := by rw [← exp_add]; norm_num
            _ ≤ 2.7182818286*2.7182818286 := by gcongr <;> exact exp_one_lt_d9.le
            _ ≤ _ := by norm_num
        have Zt : Z ≤ 9 := by norm_num at s w ⊢; linarith
        have : Z*2^(-k.toInt) ≤ 9*2^(-55:ℤ) := by gcongr
        norm_num at this L; linarith
      obtain ⟨V, N, h⟩ := far_value fx I Y0 near ρ0 (ρ1.trans (by norm_num)) c x1 hi
      refine ⟨V, N, h.trans ?_⟩
      gcongr; linarith
    · rw [decide_eq_false c, cond_f]
      obtain ⟨V, N, h⟩ := near_value fx I Y0 near ρ0 (ρ1.trans (by norm_num)) (by
          by_contra n
          have b : (2:ℝ)^(71:ℤ) ≤ 2^(-k.toInt) := zpow_le_zpow_right₀ (by norm_num) (by omega)
          have Zt : 0.5 ≤ Z := by norm_num at s w ⊢; linarith
          have : 0.5*2^(71:ℤ) ≤ Z*2^(-k.toInt) := by gcongr
          norm_num at this H; linarith) (by omega) lo hi (τ := 19.03 + ρ) (by linarith) (by linarith)
      refine ⟨V, N, h.trans ?_⟩
      gcongr; linarith
  · have x0 := not_lt.mp m
    have tn : 0 ≤ turn (real x) := by by_contra n; exact m (turn_neg.mp (not_le.mp n))
    have Y1 : exp (-(2*turn (real x))) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    rw [decide_eq_false (fun h => m (sg.mp h)), Bool.false_and, cond_f]
    have low : 1/2^54 ≤ exp (-(2*turn (real x))) := by
      apply exp_low
      have e : turn (real x) = √(2/π)*(real x + 0.044715*real x^3) := rfl
      have : √(2/π)*(real x + 0.044715*real x^3) ≤ 0.79789*(7 + 0.044715*7^3) := by gcongr
      rw [e]; norm_num at this ⊢; linarith
    have Zp : 0 < Z := by norm_num at s w ⊢; linarith
    -- `t/(1 + e^t) ≤ 1/2.7`.
    have peak : 2*turn (real x)*exp (-(2*turn (real x))) ≤ 1/2.7 := by
      have a := add_one_le_exp (2*turn (real x) - 1)
      rw [exp_sub] at a
      have e1 := exp_one_gt_d9
      have b : 2*turn (real x)*exp 1 ≤ exp (2*turn (real x)) := by
        rw [le_div_iff₀ (exp_pos 1)] at a; linarith
      have c : 2.7*(2*turn (real x)) ≤ exp (2*turn (real x)) := by
        have : 2.7*(2*turn (real x)) ≤ exp 1*(2*turn (real x)) := by gcongr; linarith
        linarith
      rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by norm_num)]; linarith
    obtain ⟨V, N, h⟩ := near_value fx I Y0 near ρ0 (ρ1.trans (by norm_num)) (by
        by_contra n
        have b : (2:ℝ)^(71:ℤ) ≤ 2^(-k.toInt) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have Zt : 1/2^55 ≤ Z := by norm_num at s w low ⊢; linarith
        have : 1/2^55*2^(71:ℤ) ≤ Z*2^(-k.toInt) := by gcongr
        norm_num at this H; linarith) (by
        by_contra n
        have b : (2:ℝ)^(-k.toInt) ≤ 2^(-55:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        have Zt : Z ≤ 2 := by norm_num at s w ⊢; linarith
        have : Z*2^(-k.toInt) ≤ 2*2^(-55:ℤ) := by gcongr
        norm_num at this L; linarith) lo hi (τ := 18.8) (by
        have r : ρ*exp (-(2*turn (real x))) ≤ 7.99 := by
          rw [hρ, abs_of_nonneg tn]
          calc 1.0001*21.55*(2*turn (real x))*exp (-(2*turn (real x))) =
              1.0001*21.55*(2*turn (real x)*exp (-(2*turn (real x)))) := by ring
            _ ≤ 1.0001*21.55*(1/2.7) := by gcongr
            _ ≤ _ := by norm_num
        rw [add_mul]; linarith) (by norm_num)
    refine ⟨V, N, h.trans ?_⟩
    unfold limit
    rw [ite_eq_right m]
    gcongr; norm_num

/-! ### Small inputs -/

/-- The function near 0. -/
theorem gate_small {X : ℝ} (h : |X| ≤ 1/2^13) :
    |X*gate X - (X/2 + √(2/π)*(X*X/2))| ≤ 0.0709*|X|^4 ∧ 0.4999*|X| ≤ |X*gate X| := by
  obtain ⟨s0, s1⟩ := root_bounds
  have A := abs_nonneg X
  have sq0 : X^2 ≤ 1/2^26 := by
    rw [← sq_abs]
    calc |X|^2 ≤ (1/2^13)^2 := by gcongr
      _ = _ := by norm_num
  obtain ⟨u, hu⟩ : ∃ u, u = √(2/π)*(1 + 0.044715*X^2) := ⟨_, rfl⟩
  have u0 : 0.79788 ≤ u := by
    rw [hu]
    calc (0.79788:ℝ) = 0.79788*1 := by ring
      _ ≤ _ := by gcongr; linarith [show 0 ≤ 0.044715*X^2 by positivity]
  have u1 : u ≤ 0.797891 := by
    rw [hu]
    calc √(2/π)*(1 + 0.044715*X^2) ≤ 0.79789*(1 + 0.044715*(1/2^26)) := by gcongr
      _ ≤ _ := by norm_num
  have up : 0 < u := by linarith
  have c0 : 0.50793 ≤ u^3 := by
    calc (0.50793:ℝ) ≤ 0.79788^3 := by norm_num
      _ ≤ _ := by gcongr
  have c1 : u^3 ≤ 0.50797 := by
    calc u^3 ≤ 0.797891^3 := pow_le_pow_left₀ up.le u1 3
      _ ≤ _ := by norm_num
  have tu : turn X = u*X := by rw [hu]; unfold turn; ring
  have size : |2*turn X| = 2*u*|X| := by rw [tu, ← mul_assoc, abs_mul, abs_of_pos (by positivity)]
  have S := sigmoid_side (X := 2*turn X) (by
    rw [size]
    calc 2*u*|X| ≤ 2*0.797891*(1/2^13) := by gcongr
      _ ≤ _ := by norm_num)
  rw [size] at S
  have E : (2*u*|X|)^3 = 8*u^3*|X|^3 := by ring
  rw [E] at S
  have S : |sigmoid (2*turn X) - (1/2 + 2*turn X/4) + (2*turn X)^3/48| ≤ 0.00397*|X|^3 := by
    refine S.trans ?_
    calc (1:ℝ)/2^10*(8*u^3*|X|^3) ≤ 1/2^10*(8*0.50797*|X|^3) := by gcongr
      _ ≤ _ := by
        have : 0 ≤ |X|^3 := by positivity
        norm_num; linarith
  have K : |√(2/π)*0.0223575 - u^3/6| ≤ 0.06684 := by rw [abs_le]; constructor <;> linarith
  have main : |X*gate X - (X/2 + √(2/π)*(X*X/2))| ≤ 0.0709*|X|^4 := by
    have e : X*gate X - (X/2 + √(2/π)*(X*X/2)) =
        X*(sigmoid (2*turn X) - (1/2 + 2*turn X/4) + (2*turn X)^3/48) + X*X^3*(√(2/π)*0.0223575 - u^3/6) := by
      have a : 2*turn X/4 = √(2/π)*X/2 + √(2/π)*0.0223575*X^3 := by unfold turn; ring
      have b : (2*turn X)^3/48 = u^3*X^3/6 := by rw [tu]; ring
      unfold gate; rw [a, b]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul (X*X^3), abs_mul X (X^3), abs_pow]
    calc _ ≤ |X| *(0.00397*|X|^3) + |X| * |X|^3*0.06684 := by gcongr
      _ = 0.07081*|X|^4 := by ring
      _ ≤ _ := by gcongr; norm_num
  refine ⟨main, ?_⟩
  have p4 : |X|^4 ≤ 1/2^39*|X| := by
    calc |X|^4 = |X|^3*|X| := by ring
      _ ≤ (1/2^13)^3*|X| := by gcongr
      _ = _ := by norm_num
  have q : |√(2/π)*(X*X/2)| ≤ 0.4/2^13*|X| := by
    rw [abs_mul, abs_of_pos (by linarith), abs_div, abs_mul, show |(2:ℝ)| = 2 by norm_num]
    calc √(2/π)*(|X| * |X|/2) ≤ 0.79789*(1/2^13*|X|/2) := by gcongr
      _ ≤ _ := by linarith
  have t1 := abs_add_le (X*gate X - (X/2 + √(2/π)*(X*X/2))) (√(2/π)*(X*X/2))
  rw [show X*gate X - (X/2 + √(2/π)*(X*X/2)) + √(2/π)*(X*X/2) = X*gate X - X/2 by ring] at t1
  have t2 := abs_near (x := X/2) (y := X*gate X) (le_of_eq_of_le (abs_sub_comm _ _) t1)
  rw [abs_div, show |(2:ℝ)| = 2 by norm_num] at t2
  norm_num [-abs_nonneg, -abs_mul] at t2 main p4 q ⊢; linarith

theorem even_word {x : W} (fx : finite x) (lo : 1/2^30 ≤ |real x|) : (2:ℤ) ∣ val x := by
  have T : (0:ℝ) < 2^149 := by positivity
  obtain ⟨m, s, e, m1, m2, s1⟩ := mantissa fx
  have big : 2^119 ≤ (val x).natAbs := by
    unfold real at lo
    rw [abs_div, abs_of_pos T, abs_int, le_div_iff₀ T] at lo
    have : ((2^119 : ℕ) : ℝ) ≤ (val x).natAbs := le_trans (by norm_num) lo
    exact_mod_cast this
  have s1 : 1 ≤ s := by
    by_contra n
    have : s = 0 := by omega
    subst this; omega
  rw [← Int.natAbs_dvd_natAbs, e]
  exact Nat.dvd_mul_left_of_dvd (dvd_pow_self 2 (by omega)) m

/-- **The result for `2^-25 ≤ |x| < 2^-13`.** -/
theorem small_value {x : W} (fx : finite x) (lo : 1/2^25 ≤ |real x|) (hi : |real x| ≤ 1/2^13) :
    ∃ V, Rounds V (small x) ∧
      |V - real x*gate (real x)| ≤ (0.142*2^48*|real x|^3 + 0.02)/2^48*|real x*gate (real x)| := by
  have T : (0:ℝ) < 2^149 := by positivity
  obtain ⟨G1, G2⟩ := gate_small hi
  obtain ⟨o2, e2⟩ := square_ok fx (le_trans (by norm_num) lo) (hi.trans (by norm_num))
  obtain ⟨d1, d2⟩ := Silu.square_parts fx lo (hi.trans (by norm_num))
  obtain ⟨s0, s1⟩ := root_bounds
  obtain ⟨A, hA⟩ : ∃ A, A = |real x| := ⟨_, rfl⟩
  have sq : real x*real x = A*A := by rw [hA, abs_mul_abs_self]
  rw [← hA] at lo hi G1 G2 ⊢
  have A0 : 0 < A := lt_of_lt_of_le (by positivity) lo
  have z0 : 1/2^50 ≤ A*A := by
    calc (1:ℝ)/2^50 = 1/2^25*(1/2^25) := by norm_num
      _ ≤ _ := by gcongr
  have z1 : A*A ≤ 1/2^13*A := by gcongr
  obtain ⟨g1, v1⟩ := half_exact o2.hi (dvd_trans (by norm_num) d1)
  obtain ⟨g2, v2⟩ := half_exact o2.lo (dvd_trans (by norm_num) d2)
  obtain ⟨g3, v3⟩ := half_exact fx (even_word fx (by rw [← hA]; exact le_trans (by norm_num) lo))
  have hR : Rel ⟨fmul 0x3f000000#32 (asif_df_2prod x x).hi, fmul 0x3f000000#32 (asif_df_2prod x x).lo⟩ (real x*real x/2) 0 := by
    refine ⟨⟨g1, g2, ?_⟩, ?_⟩
    · dsimp only
      rw [v1, v2, abs_div, abs_div]
      have := o2.small
      rw [← mul_div_assoc]; gcongr
    · have : dv (⟨fmul 0x3f000000#32 (asif_df_2prod x x).hi, fmul 0x3f000000#32 (asif_df_2prod x x).lo⟩ : DF) = real x*real x/2 := by
        rw [← e2]; unfold dv; dsimp only; rw [v1, v2]; ring
      rw [this, _root_.sub_self, abs_zero]; positivity
  have qp : 0 < √(2/π)*(real x*real x/2) := by rw [sq]; positivity
  have q0 : 0.39*(A*A) ≤ √(2/π)*(real x*real x/2) := by
    rw [sq]
    calc 0.39*(A*A) ≤ 0.79788*(A*A/2) := by linarith [show 0 < A*A by positivity]
      _ ≤ _ := by gcongr
  have q1 : √(2/π)*(real x*real x/2) ≤ 0.4*(A*A) := by
    rw [sq]
    calc √(2/π)*(A*A/2) ≤ 0.79789*(A*A/2) := by gcongr
      _ ≤ _ := by linarith [show 0 < A*A by positivity]
  have q := root_near.mul hR (by norm_num) (by norm_num) (by norm_num) (τ := 6.03)
    (by rw [abs_of_pos qp]; norm_num at z0 ⊢; linarith) (by rw [abs_of_pos qp]; norm_num at z1 hi ⊢; linarith) (by norm_num)
  change Rel (halfSquare x) _ _ at q
  obtain ⟨-, h2⟩ := q.hi (by norm_num)
  have h3 := q.lo (by norm_num)
  have qe := q.err
  rw [abs_of_pos qp] at h2 h3 qe
  unfold small halfSum
  generalize halfSquare x = Q at *
  have hs : |real (fmul 0x3f000000#32 x)| = A/2 := by rw [v3, abs_div, ← hA]; norm_num
  obtain ⟨os, es⟩ := two_real g3 q.ok.hi (by rw [hs]; norm_num [-abs_nonneg] at h2 z1 hi ⊢; linarith)
  rw [v3] at es
  have ps := ok_parts os
  have dS : |dv (asif_df_2sum (fmul 0x3f000000#32 x) Q.hi) - real x/2| ≤ 1/2^10*A := by
    rw [es, add_sub_cancel_left]; norm_num [-abs_nonneg] at h2 z1 ⊢; linarith
  have S1 := abs_near dS
  have S2 := abs_near (x := real x/2) (y := dv (asif_df_2sum (fmul 0x3f000000#32 x) Q.hi)) (le_of_eq_of_le (abs_sub_comm _ _) dS)
  rw [abs_div, ← hA, show |(2:ℝ)| = 2 by norm_num] at S1 S2
  generalize asif_df_2sum (fmul 0x3f000000#32 x) Q.hi = s at *
  have sl := os.small
  have b0 : 0.49*A ≤ |real s.hi| := by have := ps.2.1; norm_num [-abs_nonneg] at this S2 ⊢; linarith
  have b1 : |real s.hi| ≤ A := by have := ps.1; norm_num [-abs_nonneg] at this S1 ⊢; linarith
  have size (w : W) : |real w| = ((val w).natAbs : ℝ)/2^149 := by unfold real; rw [abs_div, abs_of_pos T, abs_int]
  have r := AsIf.LogTools.rto_sum os.hi os.lo q.ok.lo (by
      have : 32*(|real s.lo| + |real Q.lo|) ≤ |real s.hi| := by norm_num [-abs_nonneg] at sl h3 z1 b0 b1 ⊢; linarith
      rw [size, size, size, ← add_div, ← mul_div_assoc, div_le_div_iff_of_pos_right T] at this
      exact_mod_cast this)
    (by
      intro z
      have : real s.hi = 0 := by unfold real; rw [z]; simp
      rw [this, abs_zero] at b0; linarith)
    (by
      have : |real s.hi| ≤ 1 := by norm_num at hi; linarith
      rw [size, div_le_iff₀ T] at this
      have : ((val s.hi).natAbs : ℝ) ≤ ((2^240 : ℕ) : ℝ) := this.trans (by norm_num)
      exact_mod_cast this)
  dsimp only at r
  obtain ⟨ne, code, -⟩ := r
  have N := rounds_code (p := 0) (q := 0) ne (by rw [pow_zero, mul_one]; exact code)
  have V : ((val s.hi + val s.lo + val Q.lo : ℤ) : ℝ)/2^149*(2^0/2^0) = real x/2 + dv Q := by
    have a : ((val s.hi + val s.lo + val Q.lo : ℤ) : ℝ)/2^149*(2^0/2^0) = dv s + real Q.lo := by
      unfold dv real; push_cast; ring
    rw [a, es]; unfold dv; ring
  rw [V] at N
  refine ⟨_, N, ?_⟩
  -- Collect.
  have t := abs_sub_le (real x/2 + dv Q) (real x/2 + √(2/π)*(real x*real x/2)) (real x*gate (real x))
  rw [add_sub_add_left_eq_sub, abs_sub_comm (real x/2 + √(2/π)*(real x*real x/2))] at t
  have a0 : 0 ≤ A^3 := by positivity
  have p1 : (0.142*2^48*A^3 + 0.02)/2^48*(0.4999*A) ≤ (0.142*2^48*A^3 + 0.02)/2^48*|real x*gate (real x)| := by gcongr
  refine le_trans ?_ p1
  rw [show (0.142*2^48*A^3 + 0.02)/2^48*(0.4999*A) = 0.0709858*A^4 + 0.009998/2^48*A by ring]
  have a4 : 0 ≤ A^4 := by positivity
  norm_num [-abs_nonneg, -abs_mul] at t qe q1 z1 G1 ⊢; linarith

/-! ### All inputs of the sweeps -/

/-- The error bound of the branch that computes `x`, for `|x| ≤ m/2^g`. -/
theorem enough_sound {neg : Bool} {g m r : ℕ} (h : AsIf.GeluTanh.enough neg g m r = true) {X : ℝ} (Xm : |X| ≤ m/2^g) :
    (36 < g → 0.142*2^48*(2^24/2^g)^3 + 0.02 ≤ (r:ℝ)/2^32) ∧
    (g ≤ 36 → (cond neg (28 + 36.1*|X| + 1.62*|X|^3) 26 : ℝ) ≤ (r:ℝ)/2^32) := by
  unfold AsIf.GeluTanh.enough at h
  constructor
  · intro g36
    rw [Nat.ble_eq_true_of_le g36, cond_t, Nat.ble_eq] at h
    have h : ((([75, 10].getD (g-37) 2 : ℕ) : ℝ))*2^32 ≤ r := by exact_mod_cast h
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h
    rcases (by omega : g = 37 ∨ g = 38 ∨ 39 ≤ g) with rfl | rfl | c
    · norm_num
    · norm_num
    · have e : [75, 10].getD (g-37) 2 = 2 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
      rw [e]
      have : (2:ℝ)^24/2^g ≤ 2^24/2^39 := by gcongr; norm_num
      calc 0.142*2^48*((2:ℝ)^24/2^g)^3 + 0.02 ≤ 0.142*2^48*(2^24/2^39)^3 + 0.02 := by gcongr
        _ ≤ _ := by norm_num
  · intro g36
    have : Nat.ble 37 g = false := by
      cases c : Nat.ble 37 g
      · rfl
      · have := Nat.le_of_ble_eq_true c; omega
    rw [this, cond_f] at h
    rw [le_div_iff₀ (by positivity)]
    cases neg
    · rw [cond_f, Nat.ble_eq] at h
      rw [Bool.cond_false]; exact_mod_cast h
    · rw [cond_t, Nat.ble_eq] at h
      rw [Bool.cond_true]
      have h : ((2800*2^(3*g) + 3610*m*2^(2*g) + 162*m^3)*2^32 : ℝ) ≤ 100*r*2^(3*g) := by exact_mod_cast h
      have P : (0:ℝ) < 2^g := by positivity
      have A := abs_nonneg X
      have a3 : |X|^3 ≤ (m/2^g)^3 := by gcongr
      refine le_trans (b := ((28:ℝ) + 36.1*((m:ℝ)/2^g) + 1.62*((m:ℝ)/2^g)^3)*2^32) (by gcongr) ?_
      rw [show 3*g = g*3 by ring, show 2*g = g*2 by ring, pow_mul, pow_mul] at h
      generalize (2:ℝ)^g = G at *
      rw [show (28 + 36.1*(m/G) + 1.62*(m/G)^3)*2^32 = (2800*G^3 + 3610*m*G^2 + 162*m^3)*2^32/(100*G^3) by field_simp; ring,
        div_le_iff₀ (by positivity)]
      linarith

/-- **`2^-25 ≤ |x|` up to the ends of the range**, without the table. -/
theorem ordinary_rounds {x : W} (fx : finite x) (h1 : 0x33000000 ≤ x.toNat % 2^31) (top : real x < 7)
    (low : -12 < real x) (soft : x ∉ AsIf.GeluTanh.hardWords) :
    Rounds (real x*gate (real x)) (cond (decide (x.toNat % 2^31 < 0x39000000)) (small x) (outcome x)) := by
  have T : (0:ℝ) < 2^149 := by positivity
  have hi : |real x| ≤ 12 := by rw [abs_le]; constructor <;> linarith
  have h2 : x.toNat % 2^31 < 0x41400000 := by
    by_contra m
    have a : value F.n 0x41400000 ≤ value F.n (x.toNat % 2^31) := value_le.mpr (by omega)
    rw [show value F.n 0x41400000 = 12*2^149 by decide +kernel] at a
    have : 12 ≤ |real x| := by
      rw [Hypot1.abs_code, le_div_iff₀ T]; exact_mod_cast a
    rcases abs_cases (real x) with c | c <;> linarith [c.1]
  obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := AsIf.Exp.word_at (x := x) (by omega) (by omega)
  have hX := word_real (by omega) e
  obtain ⟨Z1, Z2⟩ := scale_bounds hX (by omega) (by omega)
  have G : (0:ℝ) < 2^g := by positivity
  have sr := Expm1.sign_word hX
  -- The span.
  obtain ⟨r, mem, rg, rlo, rhi⟩ : ∃ r ∈ AsIf.GeluTanh.spans, r.g = g ∧ r.lo ≤ s ∧ s < r.hi := by
    rcases lt_or_ge s 0 with n | n
    · exact coverOk_sound AsIf.GeluTanh.spans_cover.2 h1 h2 hg (by rw [cond_t]; omega)
    · have : x.toNat % 2^31 < 0x40e00000 := by
        by_contra m
        have a : value F.n 0x40e00000 ≤ value F.n (x.toNat % 2^31) := value_le.mpr (by omega)
        rw [show value F.n 0x40e00000 = 7*2^149 by decide +kernel] at a
        have : 7 ≤ |real x| := by
          rw [Hypot1.abs_code, le_div_iff₀ T]; exact_mod_cast a
        have : 0 ≤ real x := by by_contra c; have := sr.mp (not_le.mp c); omega
        rw [abs_of_nonneg this] at *; linarith
      exact coverOk_sound AsIf.GeluTanh.spans_cover.1 h1 this hg (by rw [cond_f]; omega)
  obtain ⟨swept, points⟩ := AsIf.GeluTanh.all_spans r mem
  have fit := List.all_eq_true.mp AsIf.GeluTanh.spans_fit r mem
  simp only [AsIf.GeluTanh.spanFits, Bool.and_eq_true, decide_eq_true_eq] at fit
  obtain ⟨⟨⟨sound, g17⟩, hrel⟩, sides⟩ := fit
  subst rg
  have neg : r.lo < 0 ↔ real x < 0 := by
    rw [sr]
    constructor
    · intro h; have := sides.mp h; omega
    · intro h; omega
  have branch : decide (37 ≤ r.g) = decide (x.toNat % 2^31 < 0x39000000) := decide_eq_decide.mpr (by omega)
  have same : decide (r.lo < 0) = decide (real x < 0) := decide_eq_decide.mpr neg
  rw [same] at swept points hrel
  rw [branch] at points
  have mag : cond (decide (real x < 0)) (-real x) (real x) = |real x| := by
    by_cases c : real x < 0
    · rw [decide_eq_true c, Bool.cond_true, abs_of_neg c]
    · rw [decide_eq_false c, Bool.cond_false, abs_of_nonneg (not_lt.mp c)]
  have x0 : 0 < |real x| := lt_of_lt_of_le (by positivity) Z1
  have S0 := gate_pos (real x)
  have pos : 0 < |real x| *gate (real x) := by positivity
  have size : |real x*gate (real x)| = |real x| *gate (real x) := by rw [abs_mul, abs_of_pos S0]
  by_cases sk : (s - r.lo).toNat ∈ r.skip
  · have ok := of_pointRange points sk rlo rhi
    rw [AsIf.Sigmoid1.pointOk, forceWord_eq, w, Bool.or_eq_true] at ok
    have ok := ok.resolve_left (fun c => soft (List.contains_iff_mem.mp c))
    refine Silu.rounds_signed (G := fun X => X*gate X) (gelu_makes _ 1 12) (AsIf.GeluTanh.branchF_sound ok) hX trivial ?_ ?_
    · cases decide (real x < 0) <;> simp
    · rwa [mag]
  obtain ⟨-, far⟩ := span_far (gelu_makes _ r.n r.n) sound swept rlo rhi sk hX trivial
  rw [mag] at far
  have rel : (r.rel:ℝ)/2^80 < 1 := by
    simp only [Span.sound, Bool.and_eq_true, decide_eq_true_eq] at sound
    have : (r.rel:ℝ) ≤ 2^53 := by exact_mod_cast sound.1.1.2
    rw [div_lt_one (by positivity)]
    exact this.trans_lt (by norm_num)
  have less : (r.rel:ℝ)/2^80*(|real x| *gate (real x)) < |real x*gate (real x)| := by
    rw [size]; exact mul_lt_of_lt_one_left pos rel
  have bound : |real x| ≤ ((max r.lo.natAbs r.hi.natAbs : ℕ) : ℝ)/2^r.g := by
    rw [le_div_iff₀ G]
    have : |real x| *2^r.g = |((s:ℤ):ℝ)| := by rw [← hX, abs_mul, abs_of_pos G]
    rw [this, abs_int]
    exact_mod_cast (by omega : s.natAbs ≤ max r.lo.natAbs r.hi.natAbs)
  obtain ⟨E1, E2⟩ := enough_sound hrel bound
  obtain ⟨V, N, near⟩ : ∃ V, Rounds V (cond (decide (x.toNat % 2^31 < 0x39000000)) (small x) (outcome x)) ∧
      |V - real x*gate (real x)| ≤ (r.rel:ℝ)/2^32/2^48*|real x*gate (real x)| := by
    by_cases c : x.toNat % 2^31 < 0x39000000
    · rw [decide_eq_true c, cond_t]
      have g37 : 36 < r.g := by omega
      have top : |real x| ≤ 1/2^13 := by
        refine Z2.trans ?_
        calc (2:ℝ)^24/2^r.g ≤ 2^24/2^37 := by gcongr <;> [norm_num; omega]
          _ = _ := by norm_num
      have bot : 1/2^25 ≤ |real x| := by
        refine le_trans ?_ Z1
        have : r.g ≤ 48 := by omega
        calc (1:ℝ)/2^25 = 2^23/2^48 := by norm_num
          _ ≤ _ := by gcongr; norm_num
      obtain ⟨V, N, h⟩ := small_value fx bot top
      refine ⟨V, N, h.trans ?_⟩
      gcongr
      refine le_trans ?_ (E1 g37)
      gcongr
    · rw [decide_eq_false c, cond_f]
      have g36 : r.g ≤ 36 := by omega
      have bot : 1/2^20 ≤ |real x| := by
        refine le_trans ?_ Z1
        calc (1:ℝ)/2^20 ≤ 2^23/2^36 := by norm_num
          _ ≤ _ := by gcongr; norm_num
      obtain ⟨V, N, h⟩ := outcome_value fx bot hi top.le (by rw [sr]; omega)
      refine ⟨V, N, h.trans ?_⟩
      gcongr
      refine le_trans (le_of_eq ?_) (E2 g36)
      unfold limit
      by_cases m : real x < 0
      · rw [decide_eq_true m, ite_eq_left m]; rfl
      · rw [decide_eq_false m, ite_eq_right m]; rfl
  rw [size] at near
  refine Silu.rounds_of_far N (near.trans (le_of_eq ?_)) less (fun i => by rw [size]; exact far i)
  rw [div_div, ← pow_add]

/-- The inputs of the table. -/
theorem hard_rounds {x : W} (h : x ∈ AsIf.GeluTanh.hardWords) : Rounds (real x*gate (real x)) (as_if_gelu_tanhf_cr x) := by
  have ok := List.all_eq_true.mp AsIf.GeluTanh.entries_ok x h
  unfold AsIf.GeluTanh.hardOk at ok
  extract_lets g m s at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at ok
  have hX := word_real ok.1.2 ok.1.1
  have sr := Expm1.sign_word hX
  have x0 : 0 < cond (decide (s < 0)) (-real x) (real x) := by
    have s0 : s ≠ 0 := by
      have : 0 < m := Nat.add_pos_left (by decide) _
      change cond _ _ _ ≠ 0
      cases Nat.ble (2^31) x.toNat <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega
    by_cases c : s < 0
    · rw [decide_eq_true c, Bool.cond_true]; linarith [sr.mpr c]
    · rw [decide_eq_false c, Bool.cond_false]
      have : 0 ≤ real x := by by_contra n; exact c (sr.mp (not_le.mp n))
      refine lt_of_le_of_ne this ?_
      intro z
      rw [← z, zero_mul] at hX
      exact s0 (by exact_mod_cast hX.symm)
  refine Silu.rounds_signed (G := fun X => X*gate X) (gelu_makes _ 1 12) ok.2 hX trivial ?_ ?_
  · cases decide (s < 0) <;> simp
  · have := gate_pos (real x)
    positivity

/-! ### The ends -/

/-- **`x ≥ 7`**: the result is `x`. -/
theorem high_rounds {x : W} (fx : finite x) (h : 7 ≤ real x) : Rounds (real x*gate (real x)) x := by
  have l := ln2_bounds
  obtain ⟨s0, -⟩ := root_bounds
  have p : 0 < real x := by linarith
  have t : 0.79788*(7 + 0.044715*7^3) ≤ turn (real x) := by unfold turn; gcongr
  have E := exp_pos (-(2*turn (real x)))
  have e : exp (-(2*turn (real x))) ≤ 1/2^26 := by
    have : (1:ℝ)/2^26 = exp (-(log 2*(26:ℕ))) := by
      rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]
    rw [this]; apply exp_le_exp.mpr; push_cast; norm_num at t l ⊢; linarith [l.2]
  refine Hypot1.rounds_close fx ?_
  have D : 0 < 1 + exp (-(2*turn (real x))) := by linarith
  rw [show real x*gate (real x) - real x = -(real x*(exp (-(2*turn (real x)))/(1 + exp (-(2*turn (real x)))))) by
    rw [gate_eq]; field_simp; ring, abs_neg, abs_mul, abs_of_pos p, abs_of_pos (by positivity), mul_comm]
  refine mul_lt_mul_of_pos_right ?_ p
  rw [div_lt_iff₀ D]
  norm_num at e ⊢; linarith

/-- **`x ≤ -12`**: the result is `-0`. -/
theorem low_rounds {X : ℝ} (h : X ≤ -12) : Rounds (X*gate X) 0x80000000#32 := by
  have l := ln2_bounds
  obtain ⟨s0, -⟩ := root_bounds
  have p := gate_pos X
  refine .inr ⟨mul_neg_of_neg_of_pos (by linarith) p, by decide, ?_⟩
  rw [show (0x80000000#32 : W) &&& 0x7fffffff#32 = 0#32 by decide]
  refine AsIfReal.nearest_zero ?_
  have neg : X < 0 := by linarith
  have ab : |X| = -X := abs_of_neg neg
  have t := turn_abs X
  rw [abs_of_neg (turn_neg.mpr neg), ab] at t
  have big : 10*(-X) ≤ -(2*turn X) := by
    have a : 6*(-X) ≤ 0.044715*(-X)^3 := by
      have : (12:ℝ)^2 ≤ (-X)^2 := by gcongr; linarith
      calc 6*(-X) ≤ 0.044715*12^2*(-X) := by gcongr <;> [linarith; norm_num]
        _ ≤ 0.044715*(-X)^2*(-X) := by gcongr; linarith
        _ = _ := by ring
    have b : 0.79788*(7*(-X)) ≤ √(2/π)*(-X + 0.044715*(-X)^3) := by gcongr <;> linarith
    linarith
  have g : gate X ≤ exp (2*turn X) := by
    have E := exp_pos (2*turn X)
    rw [gate_eq, exp_neg, div_le_iff₀ (by positivity), mul_add, mul_one, mul_inv_cancel₀ E.ne']
    linarith
  have a := add_one_le_exp (-X)
  calc -(X*gate X) = -X*gate X := by ring
    _ ≤ exp (-X)*exp (2*turn X) := by gcongr; linarith
    _ = exp (-X + 2*turn X) := by rw [exp_add]
    _ ≤ exp (-(log 2*(150:ℕ))) := by apply exp_le_exp.mpr; push_cast; linarith [l.2]
    _ = 1/2^150 := by rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, one_div]

/-- Half of the argument for `|x| < 2^-25`. -/
theorem side {X : ℝ} (h0 : X ≠ 0) (h : |X| ≤ 1/2^25) : 0 < (gate X - 1/2)*X ∧ |gate X - 1/2| < 0.4*|X| := by
  obtain ⟨s0, s1⟩ := root_bounds
  have p := abs_pos.mpr h0
  have q : X^2 ≤ 1/2^50 := by
    rw [← sq_abs]
    calc |X|^2 ≤ (1/2^25)^2 := by gcongr
      _ = _ := by norm_num
  obtain ⟨u, hu⟩ : ∃ u, u = 2*(√(2/π)*(1 + 0.044715*X^2)) := ⟨_, rfl⟩
  have up : 0 < u := by rw [hu]; positivity
  have u1 : u ≤ 1.5958 := by
    rw [hu]
    calc 2*(√(2/π)*(1 + 0.044715*X^2)) ≤ 2*(0.79789*(1 + 0.044715*(1/2^50))) := by gcongr
      _ ≤ _ := by norm_num
  have e : 2*turn X = u*X := by rw [hu]; unfold turn; ring
  have a : |2*turn X| = u*|X| := by rw [e, abs_mul, abs_of_pos up]
  obtain ⟨b, c⟩ := Silu.sigmoid_half (X := 2*turn X) (by rw [e]; exact mul_ne_zero up.ne' h0) (by
    rw [a]
    calc u*|X| ≤ 1.5958*(1/2^25) := by gcongr
      _ ≤ _ := by norm_num)
  change 0 < (gate X - 1/2)*(2*turn X) at b
  change |gate X - 1/2| < _ at c
  constructor
  · rw [e, show (gate X - 1/2)*(u*X) = u*((gate X - 1/2)*X) by ring] at b
    exact (mul_pos_iff_of_pos_left up).mp b
  · refine c.trans ?_
    rw [a]
    have : u*|X| ≤ 1.5958*|X| := by gcongr
    linarith

theorem small_size {x : W} (h : x.toNat % 2^31 < 0x33000000) : |real x| ≤ 1/2^25 := by
  have T : (0:ℝ) < 2^149 := by positivity
  rw [Hypot1.abs_code, div_le_div_iff₀ T (by positivity)]
  have : value F.n (x.toNat % 2^31) ≤ value F.n 0x33000000 := value_le.mpr (by omega)
  rw [show value F.n 0x33000000 = 2^124 by decide +kernel] at this
  have : (value F.n (x.toNat % 2^31) : ℝ) ≤ ((2^124 : ℕ) : ℝ) := by exact_mod_cast this
  calc (value F.n (x.toNat % 2^31) : ℝ)*2^25 ≤ ((2^124 : ℕ) : ℝ)*2^25 := by gcongr
    _ = 1*2^149 := by push_cast; norm_num

theorem nonzero {x : W} (h : x.toNat % 2^31 ≠ 0) : real x ≠ 0 := by
  have T : (0:ℝ) < 2^149 := by positivity
  have a : 0 < value F.n (x.toNat % 2^31) := by
    have := value_le (i := 1) (j := x.toNat % 2^31) |>.mpr (by omega)
    have : 0 < value F.n 1 := by decide +kernel
    omega
  rw [← abs_pos, Hypot1.abs_code]
  have : (0:ℝ) < value F.n (x.toNat % 2^31) := by exact_mod_cast a
  positivity

/-- **`2^-125 ≤ |x| < 2^-25`**: the result is `x/2`. -/
theorem half_rounds {x : W} (h1 : 0x1000000 ≤ x.toNat % 2^31) (h2 : x.toNat % 2^31 < 0x33000000) :
    Rounds (real x*gate (real x)) (fmul 0x3f000000#32 x) := by
  have fx : finite x := by unfold finite; rw [F_sign, F_inf]; omega
  have even : (2:ℤ) ∣ val x := by
    rw [← Int.natAbs_dvd_natAbs, (val_code x).1, value_fields (by omega)]
    exact Nat.dvd_mul_left_of_dvd (dvd_pow_self 2 (by omega)) _
  obtain ⟨f, e⟩ := half_exact fx even
  have n := nonzero (x := x) (by omega)
  have p := abs_pos.mpr n
  have s := small_size h2
  obtain ⟨-, c⟩ := side n s
  refine Hypot1.rounds_close f ?_
  rw [e, show real x*gate (real x) - real x/2 = (gate (real x) - 1/2)*real x by ring, abs_mul, abs_div,
    show |(2:ℝ)| = 2 by norm_num]
  calc |gate (real x) - 1/2| * |real x| < 0.4*(1/2^25)*|real x| := by
        refine mul_lt_mul_of_pos_right (c.trans_le ?_) p; gcongr
    _ ≤ _ := by norm_num; linarith

theorem ends_real : finite 0x40e00000#32 ∧ real 0x40e00000#32 = 7 ∧ finite (fneg 0x41400000#32) ∧
    real (fneg 0x41400000#32) = -12 :=
  ⟨by unfold finite; decide, (real_const (q := 7) (by decide +kernel)).trans (by norm_num),
    by unfold finite; decide, (real_const (q := -12) (by decide +kernel)).trans (by norm_num)⟩

end AsIfReal.GeluTanh

namespace AsIfReal
open AsIf AsIf.GeluTanh AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real

set_option maxRecDepth 10000

/-- **`as_if_gelu_tanhf_cr` is correctly rounded.** For every finite input other than a zero, subnormals included, the
result is the binary32 number nearest to `x/2*(1 + tanh(√(2/π)*(x + 0.044715*x^3)))`, ties to even, with the sign of the
exact value and with gradual underflow. A zero gives itself, with its sign. -/
theorem gelu_tanhf_correct {x : BitVec 32} (fx : finite x) :
    (real x = 0 ∧ as_if_gelu_tanhf_cr x = x) ∨
      Rounds (real x/2*(1 + tanh (√(2/π)*(real x + 0.044715*real x^3)))) (as_if_gelu_tanhf_cr x) := by
  have f := AsIf.Exp.fields fx
  obtain ⟨f1, r1, f2, r2⟩ := AsIfReal.GeluTanh.ends_real
  by_cases zero : x.toNat % 2^31 = 0
  · left
    refine ⟨?_, by rw [unfolded, AsIf.GeluTanh.of_zero zero]⟩
    have c := (val_code x).1
    rw [zero, show value F.n 0 = 0 by decide +kernel, Int.natAbs_eq_zero] at c
    unfold real; rw [c]; simp
  right
  have e : real x/2*(1 + tanh (√(2/π)*(real x + 0.044715*real x^3))) = real x*AsIfReal.GeluTanh.gate (real x) := by
    change real x/2*(1 + tanh (AsIfReal.GeluTanh.turn (real x))) = _
    rw [AsIfReal.GeluTanh.gate_eq, ← AsIfReal.GeluTanh.half_tanh]; ring
  rw [e]
  by_cases hard : x ∈ AsIf.GeluTanh.hardWords
  · exact AsIfReal.GeluTanh.hard_rounds hard
  rw [unfolded]
  by_cases c1 : x.toNat % 2^31 < 0x1000000
  · rw [AsIf.GeluTanh.of_halved c1 zero]
    have n := AsIfReal.GeluTanh.nonzero zero
    have p := abs_pos.mpr n
    obtain ⟨a, b⟩ := AsIfReal.GeluTanh.side n (AsIfReal.GeluTanh.small_size (by omega))
    exact AsIfReal.Silu.halved_rounds_of (by omega) c1 a (b.trans (by linarith))
  by_cases c2 : x.toNat % 2^31 < 0x33000000
  · rw [AsIf.GeluTanh.of_half (by omega) c2]; exact AsIfReal.GeluTanh.half_rounds (by omega) c2
  have sg : 2^31 ≤ x.toNat ↔ real x < 0 := by
    have v := val_code x
    have n := AsIfReal.GeluTanh.nonzero zero
    have T : (0:ℝ) < 2^149 := by positivity
    constructor
    · intro h
      have : val x ≤ 0 := v.2.2 h
      refine lt_of_le_of_ne ?_ n
      unfold real
      exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast this) T.le
    · intro h
      by_contra m
      have : 0 ≤ val x := v.2.1 (by omega)
      have : 0 ≤ real x := by unfold real; exact div_nonneg (by exact_mod_cast this) T.le
      linarith
  by_cases hi : 7 ≤ real x
  · rw [AsIf.GeluTanh.of_high (by omega) (by omega) (by by_contra m; linarith [sg.mp (by omega)])
      (by rw [Sigmoid1.fle_real f1 fx, r1]; exact decide_eq_true hi)]
    exact AsIfReal.GeluTanh.high_rounds fx hi
  by_cases lo : real x ≤ -12
  · rw [AsIf.GeluTanh.of_low (by omega) (by omega) (sg.mpr (by linarith))
      (by rw [Sigmoid1.fle_real fx f2, r2]; exact decide_eq_true lo)]
    exact AsIfReal.GeluTanh.low_rounds lo
  rw [AsIf.GeluTanh.of_ordinary (by omega) (by omega)
    (fun _ => by rw [Sigmoid1.fle_real f1 fx, r1]; exact decide_eq_false hi)
    (fun _ => by rw [Sigmoid1.fle_real fx f2, r2]; exact decide_eq_false lo) hard]
  exact AsIfReal.GeluTanh.ordinary_rounds fx (by omega) (not_le.mp hi) (not_le.mp lo) hard

/-- The remaining inputs: `+inf` gives itself, `-inf` gives `-0`, and a NaN gives a NaN. -/
theorem gelu_tanhf_special : as_if_gelu_tanhf_cr 0x7f800000#32 = 0x7f800000#32 ∧
    as_if_gelu_tanhf_cr 0xff800000#32 = 0x80000000#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_gelu_tanhf_cr x).toNat % 2^31 := by
  refine ⟨by decide +kernel, by decide +kernel, fun x h => ?_⟩
  rw [unfolded, AsIf.GeluTanh.of_nan h]
  exact Hypot1.nan_add h

end AsIfReal
