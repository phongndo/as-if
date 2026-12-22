import AsIfReal.Expm1
import AsIf.MathCore.SinhNear
import AsIf.MathCore.SinhFar
import AsIf.MathCore.SinhTopPoints
import AsIf.MathCore.SinhBranch
import AsIf.MathCore.SinhTable

/-!
**The C function `as_if_sinhf_cr` rounds `sinh x` correctly for every binary32 input.**

The first part holds for `sinh` and `cosh` alike: both are `(e^x ± e^-x)/2`.
-/

namespace AsIfReal.Hyp
open AsIf AsIf.Hyp AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1
open AsIf.Exp (LN taylor wordOf)
open AsIf.Exp2 (entry)

set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

/-- `2*sinh` or `2*cosh`. -/
def pairMix (neg : Bool) : Mix := cond neg ⟨1, -1, 0⟩ ⟨1, 1, 0⟩

theorem mix_real (neg : Bool) (X : ℝ) :
    mixAt (pairMix neg) X = exp X + ((sigma neg : ℚ) : ℝ)*exp (-X) := by
  cases neg <;> simp only [mixAt, pairMix, sigma, Bool.cond_true, Bool.cond_false] <;> push_cast <;> ring

theorem sigma_real (neg : Bool) : ((sigma neg : ℚ) : ℝ) = 1 ∨ ((sigma neg : ℚ) : ℝ) = -1 := by
  cases neg
  · left; simp [sigma]
  · right; simp [sigma]

theorem weights (neg : Bool) : |((pairMix neg).a : ℝ)| = 1 ∧ |((pairMix neg).b : ℝ)| = 1 := by
  cases neg <;> simp [pairMix]

theorem sinh_mix (X : ℝ) : mixAt (pairMix true) X/2 = sinh X := by
  rw [mix_real, sinh_eq]; simp [sigma]; ring

theorem cosh_mix (X : ℝ) : mixAt (pairMix false) X/2 = cosh X := by
  rw [mix_real, cosh_eq]; simp [sigma]

theorem inverse_exp (X : ℝ) : exp X*exp (-X) = 1 := by rw [← exp_add]; simp

/-- Both functions grow from 0 on. -/
theorem climb (neg : Bool) {A B : ℝ} (h : 0 ≤ A) : Straight (pairMix neg) A B := by
  left
  intro u v hu huv _
  have a := exp_le_exp.mpr huv
  have b : exp (-v) ≤ exp (-u) := exp_le_exp.mpr (by linarith)
  rw [mix_real, mix_real]
  rcases sigma_real neg with s | s <;> rw [s]
  · have c : exp (-u) - exp (-v) = (exp v - exp u)*(exp (-u)*exp (-v)) := by
      linear_combination -exp (-u)*inverse_exp v + exp (-v)*inverse_exp u
    have d : exp (-u)*exp (-v) ≤ 1 := by rw [← exp_add]; exact exp_le_one_iff.mpr (by linarith)
    have := mul_le_of_le_one_right (sub_nonneg.mpr a) d
    linarith
  · linarith

/-- `e^-x` is a small part of `e^x`. -/
theorem flipped {X a : ℝ} (h : a ≤ 1 + 2*X) : a*exp (-X) ≤ exp X := by
  have b := add_one_le_exp (2*X)
  have c : exp X = exp (2*X)*exp (-X) := by rw [← exp_add]; congr 1; ring
  rw [c]
  exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le

/-! The computed values. -/

theorem exponent_low {X : ℝ} {k : ℤ} (lo : 1/2 ≤ X) (high : exp X*(2:ℝ)^(-k) ≤ 2.02) : 0 ≤ k := by
  by_contra n
  have a : (2:ℝ)^(1:ℤ) ≤ 2^(-k) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have b := add_one_le_exp X
  have c : exp X*(2:ℝ)^(1:ℤ) ≤ 2.02 := le_trans (by gcongr) high
  norm_num at c; linarith

/-- The exponent of the core for `1/2 ≤ x ≤ 18.1`. -/
theorem exponent_range {X : ℝ} {k : ℤ} (lo : 1/2 ≤ X) (hi : X ≤ 18.1) (low : 0.98 ≤ exp X*(2:ℝ)^(-k))
    (high : exp X*(2:ℝ)^(-k) ≤ 2.02) : 0 ≤ k ∧ k ≤ 26 := by
  refine ⟨exponent_low lo high, ?_⟩
  have l := ln2_bounds
  by_contra n
  have a : (2:ℝ)^(-k) ≤ 2^(-27:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have b : (2:ℝ)^(-27:ℤ) = exp (-(log 2*(27:ℕ))) := by
    rw [exp_neg, exp_mul, exp_log (by norm_num), rpow_natCast, zpow_neg]; norm_cast
  have c : 0.98 ≤ exp X*exp (-(log 2*(27:ℕ))) := by
    rw [← b]; exact low.trans (by gcongr)
  rw [← exp_add] at c
  have d := add_one_le_exp (log 2*(27:ℕ) - X)
  have e : exp (X + -(log 2*(27:ℕ)))*exp (log 2*(27:ℕ) - X) = 1 := by
    rw [← exp_add, show X + -(log 2*(27:ℕ)) + (log 2*(27:ℕ) - X) = 0 by ring, exp_zero]
  push_cast at *
  have f : 0.98*1.6 ≤ exp (X + -(log 2*27))*exp (log 2*27 - X) := by
    gcongr; linarith [l.1]
  rw [e] at f; norm_num at f

/-- Sizes of the words of the core. -/
theorem core_words {X : ℝ} {e : ℕ} {v : DF} {k : W} (C : Computed X e v k) :
    0.97 ≤ real v.hi ∧ real v.hi ≤ 2.03 ∧ |realPair v - real v.hi| ≤ real v.hi/2^24 ∧
      |realPair v - exp X*(2:ℝ)^(-k.toInt)| ≤ 1/2^36 := by
  have q1 := tiny_error C.size
  have err : |realPair v - exp X*(2:ℝ)^(-k.toInt)| ≤ 1/2^36 := by
    refine C.err.trans ?_
    calc _ ≤ 1/2^38*2.02 := mul_le_mul q1 C.high (by linarith [C.low]) (by positivity)
      _ ≤ _ := by norm_num
  have low := C.low
  have high := C.high
  have hl := pair_ratio C.pair
  have whole : realPair v = real v.hi + real v.lo := rfl
  have err' := abs_le.mp err
  norm_num at err'
  have H0 : 0 < real v.hi := by
    by_contra n
    rw [abs_of_nonpos (not_lt.mp n)] at hl
    have := abs_le.mp hl
    norm_num at this low
    linarith [err'.1, this.2]
  rw [abs_of_pos H0] at hl
  have hl' := abs_le.mp hl
  norm_num at hl' low high
  refine ⟨by norm_num; linarith [err'.1, hl'.2], by norm_num; linarith [err'.2, hl'.1], ?_, err⟩
  rw [whole, add_sub_cancel_left]; exact hl

/-- **The computed value for `1/2 ≤ x ≤ 18.1`.** -/
theorem both_value (neg : Bool) {x : W} (fx : finite x) {e : ℕ} (he : e ≤ 7) (h : (val x).natAbs ≤ 2^(149+e))
    (lo : 1/2 ≤ real x) (hi : real x ≤ 18.1) :
    ∃ V : ℝ, Rounds (V/2) (both neg x) ∧ |V - mixAt (pairMix neg) (real x)| ≤
      ((20.2 + 5*2^e)*exp (real x) + (43.5 + 5*2^e)*exp (-real x))/2^48 := by
  have C := computed fx he h
  have q1 := tiny_error he
  rw [mix_real]
  unfold both core
  generalize real x = X at *
  generalize asif_exp_df_scaled ⟨x, 0#32⟩ = r at *
  obtain ⟨v, k⟩ := r
  dsimp only at *
  obtain ⟨w1, w2, w3, w4⟩ := core_words C
  obtain ⟨k0, k26⟩ := exponent_range lo hi C.low C.high
  obtain ⟨pair, small, -, err, low, high⟩ := C
  have E0 := exp_pos X
  have M0 := exp_pos (-X)
  have EM := inverse_exp X
  have flat := flipped (X := X) (a := 2) (by linarith)
  -- Rational numbers for `4^-k` and the reciprocal.
  obtain ⟨n, hn⟩ : ∃ n : ℕ, k.toInt = n := ⟨k.toInt.toNat, by omega⟩
  obtain ⟨D, R⟩ : ∃ D : ℝ, (2:ℝ)^(-k.toInt) = D := ⟨_, rfl⟩
  have S : (2:ℝ)^k.toInt = 2^n := by rw [hn, zpow_natCast]
  rw [R] at err low high w4
  have N0 : (0:ℝ) < 2^n := by positivity
  have D0 : 0 < D := by rw [← R]; positivity
  have DN : D*2^n = 1 := by rw [← R, ← S, ← zpow_add₀ (by norm_num)]; simp
  have rh : ((Real32.rv v.hi : ℚ) : ℝ) = real v.hi := real_rv _
  have rl : ((Real32.rv v.lo : ℚ) : ℝ) = real v.lo := real_rv _
  have whole : realPair v = real v.hi + real v.lo := rfl
  have v0 : 0 < realPair v := by
    have := abs_le.mp w4; norm_num at this low; linarith [this.1]
  obtain ⟨P, hP⟩ : ∃ P : ℚ, P = 1/2^(2*k.toInt.toNat) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℚ, Q = 1/(Real32.rv v.hi + Real32.rv v.lo) := ⟨_, rfl⟩
  have cP : (P:ℝ) = D*D := by
    rw [hP, hn, Int.toNat_natCast, two_mul, eq_div_of_mul_eq N0.ne' DN]; push_cast; rw [pow_add]; field_simp
  have cQ : (Q:ℝ) = 1/realPair v := by rw [hQ]; push_cast; rw [rh, rl, whole]
  have ne : Real32.rv v.hi + Real32.rv v.lo ≠ 0 := by
    intro z
    have := congrArg (Rat.cast (K := ℝ)) z
    push_cast at this
    rw [rh, rl, ← whole] at this; linarith
  -- The reciprocal is `e^-X` up to the error of the core.
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = exp X*D/realPair v := ⟨_, rfl⟩
  have PQ : ((P*Q : ℚ) : ℝ)*2^n = exp (-X)*w := by
    push_cast; rw [cP, cQ, hw]; linear_combination D/realPair v*DN - D/realPair v*EM
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (17 + 5*2^e)/2^48 := ⟨_, rfl⟩
  rw [← hq] at err q1
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have wb : |w - 1| ≤ 1.00001*q := by
    have : w - 1 = -(realPair v - exp X*D)/realPair v := by rw [hw]; field_simp; ring
    rw [this, abs_div, abs_neg, abs_of_pos v0, div_le_iff₀ v0]
    refine err.trans ?_
    have a := abs_le.mp err
    have b : q*(exp X*D) ≤ 1/2^38*(exp X*D) := by gcongr
    have c : exp X*D ≤ 1.00001*realPair v := by
      norm_num at b; linarith [a.1]
    calc q*(exp X*D) ≤ q*(1.00001*realPair v) := by gcongr
      _ = _ := by ring
  have w01 : 0.999 ≤ w ∧ w ≤ 1.001 := by
    have a := abs_le.mp wb
    have : 1.00001*q ≤ 0.001 := by
      calc 1.00001*q ≤ 1.00001*(1/2^38) := by gcongr
        _ ≤ _ := by norm_num
    constructor <;> linarith [a.1, a.2]
  have near := both_near neg (P := P) (Q := Q) pair k0 k26
    (by have : ((97/100 : ℚ) : ℝ) ≤ (Real32.rv v.hi : ℚ) := by rw [rh]; push_cast; linarith
        exact_mod_cast this)
    (by have : ((Real32.rv v.hi : ℚ) : ℝ) ≤ ((203/100 : ℚ) : ℝ) := by rw [rh]; push_cast; linarith
        exact_mod_cast this)
    (by rw [hP]; field_simp) (by rw [hQ]; field_simp) (by rw [hP]; positivity)
    (by
      have : ((P*Q : ℚ) : ℝ) ≤ ((3/5*Real32.rv v.hi : ℚ) : ℝ) := by
        push_cast
        rw [rh, show (P:ℝ)*Q = (P*Q : ℚ)*2^n*D by push_cast; linear_combination -(P*Q : ℝ)*DN, PQ]
        have a : exp (-X)*w*D ≤ exp X/2*1.001*D := by gcongr <;> linarith [w01.2]
        have a : exp (-X)*w*D ≤ 0.5005*(exp X*D) := by linarith
        have b := abs_le.mp w4
        have c := abs_le.mp w3
        norm_num at b c ⊢; linarith [b.1, c.2]
      exact_mod_cast this)
  obtain ⟨sp, near⟩ := near
  have near := cast_within near
  have near : |realPair (asif_df_add v (flip neg v k)) - (realPair v + ((sigma neg : ℚ) : ℝ)*((P*Q : ℚ) : ℝ))| ≤
      (31/10*real v.hi + 264/10*((P*Q : ℚ) : ℝ))/2^48 := by
    push_cast at near ⊢
    rw [real_rv, real_rv, rh, rl] at near
    exact near
  generalize asif_df_add v (flip neg v k) = t at *
  have sg : |((sigma neg : ℚ) : ℝ)| = 1 := by rcases sigma_real neg with s | s <;> rw [s] <;> norm_num
  obtain ⟨σ, sσ⟩ : ∃ σ : ℝ, σ = ((sigma neg : ℚ) : ℝ) := ⟨_, rfl⟩
  rw [← sσ] at near sg ⊢
  -- The product with `2^k`.
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = ((P*Q : ℚ) : ℝ) := ⟨_, rfl⟩
  rw [← hz] at near PQ
  have back : exp X*D*2^n = exp X := by rw [mul_assoc, DN, mul_one]
  have hb : real v.hi*2^n ≤ 1.0001*exp X := by
    have a := abs_le.mp w4
    have c := abs_le.mp w3
    have : real v.hi ≤ 1.0001*(exp X*D) := by norm_num at a c low ⊢; linarith [a.2, c.1]
    calc _ ≤ 1.0001*(exp X*D)*2^n := by gcongr
      _ = _ := by rw [mul_assoc, back]
  have step : (k - 1#32).toInt = k.toInt - 1 := toInt_pred (by omega)
  have half : realPair t*(2:ℝ)^(k - 1#32).toInt = realPair t*2^n/2 := by
    rw [step, zpow_sub₀ (by norm_num), S, zpow_one]; ring
  have total : |realPair t*2^n - (exp X + σ*exp (-X))| ≤ (3.2*exp X + 26.43*exp (-X))/2^48 + q*exp X + 1.00001*q*exp (-X) := by
    have split : realPair t*2^n - (exp X + σ*exp (-X)) = (realPair t - (realPair v + σ*z))*2^n +
        (realPair v - exp X*D)*2^n + σ*(exp (-X)*(w - 1)) := by
      linear_combination back + σ*PQ
    rw [split]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, sg, one_mul, abs_of_pos N0, abs_of_pos M0]
    have a : |realPair t - (realPair v + σ*z)| * 2^n ≤ (3.2*exp X + 26.43*exp (-X))/2^48 := by
      calc _ ≤ (31/10*real v.hi + 264/10*z)/2^48*2^n := by gcongr
        _ = (31/10*(real v.hi*2^n) + 264/10*(z*2^n))/2^48 := by ring
        _ ≤ (31/10*(1.0001*exp X) + 264/10*(exp (-X)*1.001))/2^48 := by rw [PQ]; gcongr; exact w01.2
        _ ≤ _ := by gcongr ?_/2^48; norm_num; linarith
    have b : |realPair v - exp X*D| * 2^n ≤ q*exp X := by
      calc _ ≤ q*(exp X*D)*2^n := by gcongr
        _ = _ := by rw [mul_assoc, back]
    have c : exp (-X)*|w - 1| ≤ 1.00001*q*exp (-X) := by
      rw [mul_comm]; gcongr
    linarith
  have fine : 1.00001*q ≤ (17.02 + 5*2^e)/2^48 := by
    have a : 0.00001*q ≤ 0.02/2^48 := by
      calc 0.00001*q ≤ 0.00001*(1/2^38) := by gcongr
        _ ≤ _ := by norm_num
    calc 1.00001*q = q + 0.00001*q := by ring
      _ ≤ (17 + 5*2^e)/2^48 + 0.02/2^48 := by rw [← hq]; gcongr
      _ = _ := by ring
  have zb : 0 < z ∧ z ≤ 0.51*(exp X*D) := by
    have a : z = exp (-X)*w*D := by rw [← PQ]; linear_combination -z*DN
    have w0 : 0 < w := by linarith [w01.1]
    have b : exp (-X)*w*D ≤ exp X/2*1.001*D := by gcongr <;> linarith [w01.2]
    have c : 0 < exp X*D := by positivity
    rw [a]; exact ⟨by positivity, by linarith⟩
  have wide : 0.4 ≤ realPair t ∧ realPair t ≤ 4 := by
    have a := abs_le.mp near
    have b := abs_le.mp w4
    norm_num at a b low high zb ⊢
    rcases sigma_real neg with s | s <;> rw [sσ, s] at a <;> constructor <;> linarith [a.1, a.2, b.1, b.2, zb.1, zb.2]
  refine ⟨realPair t*2^n, ?_, total.trans ?_⟩
  · rw [← half]
    refine scale_rounds sp ?_ ?_ (by omega) <;> rw [abs_of_nonneg (by linarith [wide.1])] <;> norm_num <;>
      linarith [wide.1, wide.2]
  · calc _ ≤ (3.2*exp X + 26.43*exp (-X))/2^48 + (17 + 5*2^e)/2^48*exp X + (17.02 + 5*2^e)/2^48*exp (-X) := by
          rw [← hq]; gcongr
      _ = ((20.2 + 5*2^e)*exp X + (43.45 + 5*2^e)*exp (-X))/2^48 := by ring
      _ ≤ _ := by gcongr; norm_num

/-- **The computed value from 18 on**, where `e^-x` is left out. -/
theorem top_value {x : W} (fx : finite x) {e : ℕ} (he : e ≤ 7) (h : (val x).natAbs ≤ 2^(149+e))
    (lo : 1/2 ≤ real x) :
    ∃ V : ℝ, Rounds (V/2) (top x) ∧ |V - exp (real x)| ≤ (17 + 5*2^e)/2^48*exp (real x) := by
  have C := computed fx he h
  unfold top core
  generalize real x = X at *
  generalize asif_exp_df_scaled ⟨x, 0#32⟩ = r at *
  obtain ⟨v, k⟩ := r
  dsimp only at *
  obtain ⟨w1, w2, w3, w4⟩ := core_words C
  have k0 := exponent_low lo C.high
  obtain ⟨pair, small, -, err, low, high⟩ := C
  have Q0 : (0:ℝ) < 2^k.toInt := by positivity
  have back : exp X*(2:ℝ)^(-k.toInt)*2^k.toInt = exp X := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num)]; simp
  have step : (k - 1#32).toInt = k.toInt - 1 := toInt_pred (by omega)
  have half : realPair v*(2:ℝ)^(k - 1#32).toInt = realPair v*2^k.toInt/2 := by
    rw [step, zpow_sub₀ (by norm_num), zpow_one]; ring
  have wide : 0.4 ≤ realPair v ∧ realPair v ≤ 4 := by
    have a := abs_le.mp w3
    norm_num at a w1 w2 ⊢; constructor <;> linarith [a.1, a.2]
  refine ⟨realPair v*2^k.toInt, ?_, ?_⟩
  · rw [← half]
    refine scale_rounds pair ?_ ?_ (by omega) <;> rw [abs_of_nonneg (by linarith [wide.1])] <;> norm_num <;>
      linarith [wide.1, wide.2]
  · rw [show realPair v*(2:ℝ)^k.toInt - exp X = (realPair v - exp X*(2:ℝ)^(-k.toInt))*2^k.toInt by
      linear_combination back, abs_mul, abs_of_pos Q0]
    calc _ ≤ (17 + 5*2^e)/2^48*(exp X*(2:ℝ)^(-k.toInt))*2^k.toInt := by gcongr
      _ = _ := by rw [mul_assoc _ (exp X*_), back]

/-! The sweeps. -/

/-- A positive value rounds to a word without the sign bit. -/
theorem plain {V : ℝ} {y : BitVec 32} (h : 0 < V) (N : Rounds V y) : Nearest V y := by
  rcases N with N | N
  · exact N.2
  · linarith [N.1]

/-- **A skipped input**, of a patch or a span. -/
theorem point_nearest {m : Mix} {g : ℕ} {s : ℤ} {X V : ℝ} {y : BitVec 32} (hX : X*2^g = s) (h : |X| ≤ 128)
    (V0 : 0 < V) (N : Rounds V y) (ok : between m 2 g s (y.toNat % 2^31) = true) : Nearest (mixAt m X/2) y := by
  have top := (plain V0 N).1
  rw [Nat.mod_eq_of_lt (by omega)] at ok
  have b := nearest_of_between (den := 2) (by norm_num) hX h ok
  exact_mod_cast b

/-- `e^x ± e^-x` against `e^x`. -/
theorem mix_sizes (neg : Bool) {X : ℝ} (h : 1/2 ≤ X) :
    exp X/2 ≤ mixAt (pairMix neg) X ∧ mixAt (pairMix neg) X ≤ 3/2*exp X := by
  have flat := flipped (X := X) (a := 2) (by linarith)
  have M0 := exp_pos (-X)
  rw [mix_real]
  rcases sigma_real neg with s | s <;> rw [s] <;> constructor <;> linarith

/-- **`1/2 ≤ x ≤ 18.1`, for a span of either function.** `c` bounds `e^-2x`. -/
theorem both_nearest (neg : Bool) {x : W} (fx : finite x) {g : ℕ} {s : ℤ} {r : Span} {c : ℝ} (g1 : 19 ≤ g)
    (g2 : g ≤ 24) (rg : r.g = g) (hX : real x*2^g = s) (size : (val x).natAbs ≤ 2^(149+(24-g)))
    (lo : 1/2 ≤ real x) (hi : real x ≤ 18.1) (rlo : r.lo ≤ s) (rhi : s < r.hi) (ok : r.ok = true)
    (sz : AsIf.Expm1.small r.lo r.hi r.g = true) (swept : r.part 0 r.count = true) (rmix : r.mix = pairMix neg)
    (pos : 0 ≤ r.lo) (hc : exp (-real x) ≤ c*exp (real x))
    (wide : 3.6*(1 + c) + 4*((20.2 + 5*2^(24-g)) + (43.5 + 5*2^(24-g))*c) < 0.988*r.r1)
    (point : (s - r.lo).toNat ∈ r.skip → between r.mix 2 r.g s ((both neg x).toNat % 2^31) = true) :
    Nearest (mixAt (pairMix neg) (real x)/2) (both neg x) := by
  obtain ⟨V, N, err⟩ := both_value neg fx (e := 24-g) (by omega) size lo hi
  have E0 := exp_pos (real x)
  have M0 := exp_pos (-real x)
  have flat := flipped (X := real x) (a := 2) (by linarith)
  obtain ⟨m1, m2⟩ := mix_sizes neg lo
  have ax : |real x| ≤ 40 := by rw [abs_of_nonneg (by linarith)]; norm_num at hi; linarith
  have p1 : (2:ℝ)^(24-g) ≤ 32 := by
    calc _ ≤ (2:ℝ)^5 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = _ := by norm_num
  have p0 : (0:ℝ) < 2^(24-g) := by positivity
  have hX' := hX
  rw [← rg] at hX'
  generalize (2:ℝ)^(24-g) = p at *
  have tiny : ((20.2 + 5*p)*exp (real x) + (43.5 + 5*p)*exp (-real x))/2^48 ≤ exp (real x)/2^39 := by
    have a : (20.2 + 5*p)*exp (real x) ≤ 180.2*exp (real x) := by gcongr; linarith
    have b : (43.5 + 5*p)*exp (-real x) ≤ 203.5*exp (-real x) := by gcongr; linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ (512*exp (real x))*2^39 := by gcongr; linarith
      _ = _ := by ring
  have V0 : 0 < V := by
    have := (abs_le.mp (err.trans tiny)).1
    norm_num at this; linarith
  by_cases soft : (s - r.lo).toNat ∈ r.skip
  · rw [← rmix]
    exact point_nearest hX' (ax.trans (by norm_num)) (by positivity) N (point soft)
  unfold Span.ok at ok
  unfold AsIf.Expm1.small at sz
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok sz
  obtain ⟨⟨ok, endA⟩, endB⟩ := ok
  have G : (0:ℝ) < 2^r.g := by positivity
  obtain ⟨K0, b1, b2⟩ := range_of_ends hX' rlo rhi endA endB (end_bound sz.1 sz.2.2) (end_bound sz.2.1 sz.2.2)
    (by rw [rmix]; exact climb neg (by have : (0:ℝ) ≤ r.lo := by exact_mod_cast pos
                                       positivity))
  have K1 : (0:ℝ) < 2^r.K := by positivity
  rw [← rmix] at err m1 ⊢
  have := span_nearest (j := 1) (W := V) ax ok swept rlo rhi soft
    (by
      unfold Span.step
      rw [← hX', show (2:ℝ)^80 = 2^(80-r.g)*2^r.g by rw [← pow_add]; congr 1; omega]
      push_cast; field_simp)
    le_rfl K0 b1 b2 err
    (by
      rw [rmix, (weights neg).1, (weights neg).2]
      have r2 : (0:ℝ) ≤ r.r2 := Nat.cast_nonneg _
      have a : (3.6 + 4*(43.5 + 5*p))*exp (-real x) ≤ (3.6 + 4*(43.5 + 5*p))*(c*exp (real x)) := by gcongr
      have b := mul_lt_mul_of_pos_right wide E0
      rw [show 0.9/2^48*(1*exp (real x) + 1*exp (-real x)) +
          ((20.2 + 5*p)*exp (real x) + (43.5 + 5*p)*exp (-real x))/2^48 =
        (3.6*exp (real x) + 4*(20.2 + 5*p)*exp (real x) + (3.6 + 4*(43.5 + 5*p))*exp (-real x))/2^50 by norm_num; ring]
      refine div_lt_div_of_pos_right ?_ (by positivity)
      linarith)
    (by
      refine tiny.trans ?_
      calc exp (real x)/2^39 ≤ 2^r.K*8/2^39 := by
            gcongr
            have : (2:ℝ)^r.K*(2*(1 + 1/2^27) + 1/2^40) ≤ 2^r.K*4 := by gcongr; norm_num
            linarith
        _ = 2^r.K*(8/2^39) := by ring
        _ ≤ 2^r.K*(1/2^28) := mul_le_mul_of_nonneg_left (by norm_num) K1.le
        _ = _ := by ring)
    (by rw [pow_one]; exact plain (by positivity) N)
  rwa [pow_one] at this

set_option exponentiation.threshold 400 in
/-- **From 18 on, for either function**, with a sweep of `e^x`. -/
theorem top_nearest (neg : Bool) {x : W} (fx : finite x) {g e : ℕ} {s : ℤ} {r : Exp.Run} (rg : r.g = g)
    (hg : g ≤ 60) (step : r.step = 2^(80-g)) (e7 : e ≤ 7) (rel : r.rel = 76 + 21*2^e)
    (ok : r.sound = true) (swept : r.part 0 r.count = true) (lo : r.lo ≤ s) (hi : s < r.hi)
    (hX : real x*2^g = s) (size : (val x).natAbs ≤ 2^(149+e)) (x18 : 18 ≤ real x) (x128 : real x ≤ 128)
    (point : (s - r.lo).toNat ∈ r.skip → bothBetween g s (top x).toNat = true) :
    Nearest (mixAt (pairMix neg) (real x)/2) (top x) := by
  have ax : |real x| ≤ 128 := by rw [abs_of_nonneg (by linarith)]; exact x128
  obtain ⟨V, N, err⟩ := top_value fx e7 size (by linarith)
  have E0 := exp_pos (real x)
  have M0 := exp_pos (-real x)
  have tiny := tiny_error e7
  have V0 : 0 < V := by
    have : (17 + 5*2^e)/2^48*exp (real x) ≤ 1/2^38*exp (real x) := by gcongr
    have := (abs_le.mp (err.trans this)).1
    norm_num at this; linarith
  by_cases soft : (s - r.lo).toNat ∈ r.skip
  · have p := point soft
    unfold bothBetween at p
    rw [Bool.and_eq_true] at p
    have b : between (pairMix neg) 2 g s (top x).toNat = true := by cases neg; exacts [p.2, p.1]
    exact_mod_cast nearest_of_between (den := 2) (by norm_num) hX ax b
  -- `e^-x` is below `2^-51` of `e^x`.
  have flat : 2^51*exp (-real x) ≤ exp (real x) := by
    have l := ln2_bounds
    have a : (2:ℝ)^51 = exp (log 2*(51:ℕ)) := by rw [exp_mul, exp_log (by norm_num), rpow_natCast]
    rw [a, ← exp_add]
    exact exp_le_exp.mpr (by push_cast; linarith [l.2])
  obtain ⟨c, c1, c2, far⟩ := Exp.Run.clear ok swept lo hi soft
  obtain ⟨inside, hY, near⟩ := cell_at ax
    (by rw [← hX, step, show (2:ℝ)^80 = 2^(80-g)*2^g by rw [← pow_add]; congr 1; omega]
        push_cast; field_simp) c1 c2
  obtain ⟨F, up, dn⟩ := cell_near inside hY near
  obtain ⟨-, l2, l3⟩ := lead_near c
  have range := fraction_range inside
  have split := exp_split c (real x)
  have Q0 : (0:ℝ) < 2^(c/32) := by positivity
  have f0 : 0 ≤ fraction c (real x) := by linarith
  have K0 : 0 ≤ c/32 := by
    by_contra n
    have a : (2:ℝ)^(c/32) ≤ 2^(0:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have v : fraction c (real x) ≤ 2.1 := range.2.trans (by norm_num)
    have b : exp (real x) ≤ 2^(0:ℤ)*2.1 := by rw [split]; gcongr
    have := add_one_le_exp (real x)
    norm_num at b; linarith
  have gapK : Exp.gapOf (c/32) = 524 := by unfold Exp.gapOf; omega
  rw [gapK, rel] at far
  have sep (z : ℤ) (hz : z % 2 = 1) : (2:ℝ)^(c/32)*((entry (2*(c%32).toNat+1) : ℝ)/2^100)*((76 + 21*2^e)/2^50) ≤
      |2^(c/32)*((entry (2*(c%32).toNat+1) : ℝ)/2^100*
        ((Poly.eval taylor (r.step*s - (2*c+1)*LN) : ℤ)/2^448)) - z*(2^(c/32)/2^24)| := by
    have f := (Nat.cast_le (α := ℝ)).mpr (far z hz)
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
      Int.cast_ofNat, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat] at f
    generalize ((Poly.eval taylor (r.step*s - (2*c+1)*LN) : ℤ) : ℝ) = P at *
    generalize (entry (2*(c%32).toNat+1) : ℝ) = T at *
    generalize (2:ℝ)^(c/32) = Q at *
    have h1 : (2:ℝ)^524 = 2^398*(2^100*2^26) := by rw [← pow_add, ← pow_add]
    have h2 : (2:ℝ)^448 = 2^398*2^50 := by rw [← pow_add]
    rw [h1] at f
    rw [h2]
    have B0 : (0:ℝ) < 2^398 := by positivity
    generalize (2:ℝ)^398 = B at *
    have a : Q*(T/2^100*(P/(B*2^50))) - z*(Q/2^24) = Q/(2^100*(B*2^50))*(T*P - z*(B*(2^100*2^26))) := by
      field_simp
    rw [a, abs_mul, abs_of_pos (show 0 < Q/(2^100*(B*2^50)) by positivity)]
    calc _ = Q/(2^100*(B*2^50))*(T*((76 + 21*2^e)*B)) := by field_simp
      _ ≤ _ := by gcongr
  have pM : (0:ℝ) < 2^e := by positivity
  rw [mix_real]
  have sg : |((sigma neg : ℚ) : ℝ)| = 1 := by rcases sigma_real neg with s | s <;> rw [s] <;> norm_num
  generalize ((sigma neg : ℚ) : ℝ) = σ at *
  have side : |σ*exp (-real x)| ≤ exp (real x)/2^51 := by
    rw [abs_mul, sg, one_mul, abs_of_pos M0, le_div_iff₀ (by positivity)]; linarith
  have side' := abs_le.mp side
  have T0 : 0 < (entry (2*(c%32).toNat+1) : ℝ)/2^100 := by linarith
  rw [split] at err side side' ⊢
  generalize (entry (2*(c%32).toNat+1) : ℝ)/2^100 = T at *
  generalize ((Poly.eval taylor (r.step*s - (2*c+1)*LN) : ℤ) : ℝ)/2^448 = P at *
  generalize fraction c (real x) = V' at *
  generalize σ*exp (-real x) = m at *
  have b1 : (2:ℝ)^(c/32)*(1 - 1/2^28) ≤ 2^(c/32)*V' := by gcongr; exact range.1
  have b2 : (2:ℝ)^(c/32)*V' ≤ 2^(c/32)*(2*(1 + 1/2^27)) := by gcongr; exact range.2
  have := transfer (j := 1) (K := c/32) (F := 2^(c/32)*V' + m) (W := V) (P := 2^(c/32)*(T*P))
    (e1 := 2^(c/32)*T*(4/2^50)) (e2 := ((17 + 5*2^e)/2^48 + 1/2^51)*(2^(c/32)*V')) le_rfl (by omega)
    (by norm_num at b1 b2 side' ⊢; linarith) (by norm_num at b1 b2 side' ⊢; linarith)
    (by
      rw [show 2^(c/32)*(T*P) - (2^(c/32)*V' + m) = -(2^(c/32)*(V' - T*P)) + -m by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_neg, abs_mul, abs_of_pos Q0]
      have a : 2^(c/32)*|V' - T*P| ≤ 2^(c/32)*(T*(1.1*(0.75/2^48))) := by gcongr
      have b : 2^(c/32)*V' ≤ 2^(c/32)*(1.0114*T) := by gcongr
      calc _ ≤ 2^(c/32)*(T*(1.1*(0.75/2^48))) + 2^(c/32)*(1.0114*T)/2^51 := by gcongr; linarith
        _ = 2^(c/32)*T*((1.1*0.75*4 + 1.0114/2)/2^50) := by ring
        _ ≤ _ := by gcongr; norm_num)
    (by
      rw [show V - (2^(c/32)*V' + m) = (V - 2^(c/32)*V') + -m by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      calc _ ≤ (17 + 5*2^e)/2^48*(2^(c/32)*V') + 2^(c/32)*V'/2^51 := by gcongr
        _ = _ := by ring)
    sep
    (by
      have b : 2^(c/32)*V' ≤ 2^(c/32)*(1.0114*T) := by gcongr
      calc _ ≤ 2^(c/32)*T*(4/2^50) + ((17 + 5*2^e)/2^48 + 1/2^51)*(2^(c/32)*(1.0114*T)) := by gcongr
        _ = 2^(c/32)*T*((4 + 1.0114*(68.5 + 20*2^e))/2^50) := by ring
        _ < _ := by gcongr ?_*(?_/_); linarith)
    (by
      calc _ ≤ (1/2^38 + 1/2^51)*((2:ℝ)^(c/32)*(2*(1 + 1/2^27))) := by gcongr
        _ = (2:ℝ)^(c/32)*((1/2^38 + 1/2^51)*(2*(1 + 1/2^27))) := by ring
        _ ≤ (2:ℝ)^(c/32)*(1/2^28) := mul_le_mul_of_nonneg_left (by norm_num) Q0.le
        _ = _ := by ring)
    (by rw [pow_one]; exact plain (by positivity) N)
  rwa [pow_one] at this

/-! The magnitude and the sign. -/

/-- A word of a magnitude: its value is `|x|`. -/
theorem mag_real (x : W) : real (x &&& 0x7fffffff#32) = |real x| := by
  have T : (0:ℝ) < 2^149 := by positivity
  have a := (val_code x).1
  have b := (val_code (x &&& 0x7fffffff#32)).2.1 (by rw [mag_eq]; omega)
  have c := (val_code (x &&& 0x7fffffff#32)).1
  rw [mag_eq, Nat.mod_mod, ← a] at c
  have e : (val (x &&& 0x7fffffff#32) : ℝ) = |(val x : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; congr 1; omega
  unfold real
  rw [e, abs_div, abs_of_pos T]

theorem mag_finite {x : W} (fx : finite x) : finite (x &&& 0x7fffffff#32) := by
  unfold finite at *
  rw [mag_eq]
  change x.toNat % 2^31 % 2^31 < F.inf
  rw [Nat.mod_mod]; exact fx

/-- The sign bit on a rounded magnitude. -/
theorem signed_rounds {x m : W} {f : ℝ → ℝ} (odd : ∀ X, f (-X) = -f X) (pos : 0 < f |real x|)
    (N : Nearest (f |real x|) m) : Rounds (f (real x)) ((x &&& 0x80000000#32) ||| m) := by
  have top := N.1
  have T : (0:ℝ) < 2^149 := by positivity
  have e : ((x &&& 0x80000000#32) ||| m).toNat = x.toNat/2^31*2^31 + m.toNat := by
    rw [BitVec.toNat_or, sign_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  have lt := x.isLt
  by_cases s : x.toNat < 2^31
  · have v : 0 ≤ real x := by
      unfold real; have : (0:ℝ) ≤ val x := by exact_mod_cast (val_code x).2.1 s
      positivity
    rw [abs_of_nonneg v] at pos N
    left
    rw [show (x &&& 0x80000000#32) ||| m = m from BitVec.eq_of_toNat_eq (by rw [e]; omega)]
    exact ⟨pos, N⟩
  · have v : real x ≤ 0 := by
      unfold real
      have : (val x : ℝ) ≤ 0 := by exact_mod_cast (val_code x).2.2 (by omega)
      exact div_nonpos_of_nonpos_of_nonneg this T.le
    rw [abs_of_nonpos v, odd] at pos N
    right
    refine ⟨by linarith, by rw [e]; omega, ?_⟩
    rwa [show ((x &&& 0x80000000#32) ||| m) &&& 0x7fffffff#32 = m from
      BitVec.eq_of_toNat_eq (by rw [mag_eq, e]; omega)]

end AsIfReal.Hyp

namespace AsIfReal.Sinh
open AsIf AsIf.Hyp AsIf.Sinh AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Hyp
open AsIf.Exp (wordOf)

set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

/-! The polynomial near 0. -/

theorem series_near {X : ℝ} (h0 : 0 < X) (h : X ≤ 1/2) :
    |X + X*X*X*poly coeffs (X*X) - sinh X| ≤ 0.02/2^48*X := by
  have ax : |X| ≤ 1 := by rw [abs_of_pos h0]; linarith
  have b1 := exp_bound ax (show 0 < 15 by norm_num)
  have b2 := exp_bound (x := -X) (by rwa [abs_neg]) (show 0 < 15 by norm_num)
  rw [abs_neg] at b2
  have t : |X|^15*((Nat.succ 15 : ℕ)/((Nat.factorial 15 : ℕ)*(15:ℕ)) : ℝ) ≤ X*(0.015/2^48) := by
    rw [abs_of_pos h0]
    calc _ = X*(X^14*((Nat.succ 15 : ℕ)/((Nat.factorial 15 : ℕ)*(15:ℕ)) : ℝ)) := by ring
      _ ≤ X*((1/2)^14*((Nat.succ 15 : ℕ)/((Nat.factorial 15 : ℕ)*(15:ℕ)) : ℝ)) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_left (by norm_num [Nat.factorial]) h0.le
  have b1 := abs_le.mp (b1.trans t)
  have b2 := abs_le.mp (b2.trans t)
  have term {a b : ℝ} (i : ℕ) (n : |a - b| ≤ 1/2^100) :
      -(1/2^100*X) ≤ (a - b)*X^(i+1) ∧ (a - b)*X^(i+1) ≤ 1/2^100*X := by
    rw [← abs_le, abs_mul, abs_of_nonneg (show 0 ≤ X^(i+1) by positivity)]
    have : X^(i+1) ≤ X := by
      rw [pow_succ]; exact mul_le_of_le_one_left h0.le (pow_le_one₀ h0.le (by linarith))
    gcongr
  have t3 := term 2 (a := 211275100038038233582783867563/2^100) (b := 1/6) (by norm_num [abs_le])
  have t5 := term 4 (a := 10563755001901911679139193378/2^100) (b := 1/120) (by norm_num [abs_le])
  have t7 := term 6 (a := 251517976235759801884266509/2^100) (b := 1/5040) (by norm_num [abs_le])
  have t9 := term 8 (a := 3493305225496663915059257/2^100) (b := 1/362880) (by norm_num [abs_le])
  have t11 := term 10 (a := 31757320231787853773266/2^100) (b := 1/39916800) (by norm_num [abs_le])
  have t13 := term 12 (a := 203572565588383678034/2^100) (b := 1/6227020800) (by norm_num [abs_le])
  have e : X + X*X*X*poly coeffs (X*X) = (∑ m ∈ Finset.range 15, X^m/(m.factorial : ℝ) -
      ∑ m ∈ Finset.range 15, (-X)^m/(m.factorial : ℝ))/2 + (
      (211275100038038233582783867563/2^100 - 1/6)*X^(2+1) +
      (10563755001901911679139193378/2^100 - 1/120)*X^(4+1) +
      (251517976235759801884266509/2^100 - 1/5040)*X^(6+1) +
      (3493305225496663915059257/2^100 - 1/362880)*X^(8+1) +
      (31757320231787853773266/2^100 - 1/39916800)*X^(10+1) +
      (203572565588383678034/2^100 - 1/6227020800)*X^(12+1)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, coeffs, poly]
    push_cast; ring
  have n : 6*(1/2^100*X) + X*(0.015/2^48) ≤ 0.02/2^48*X := by
    calc _ = X*(6*(1/2^100) + 0.015/2^48) := by ring
      _ ≤ X*(0.02/2^48) := mul_le_mul_of_nonneg_left (by norm_num) h0.le
      _ = _ := by ring
  rw [e, sinh_eq, abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, t3.1, t3.2, t5.1, t5.2, t7.1, t7.2, t9.1, t9.2, t11.1, t11.2,
    t13.1, t13.2]

theorem sinh_line {X : ℝ} (h : 0 ≤ X) : X ≤ sinh X := by
  have a := quadratic_le_exp_of_nonneg h
  have b : exp (-X)*(1 + X + X^2/2) ≤ 1 := by
    calc _ ≤ exp (-X)*exp X := by gcongr
      _ = 1 := by rw [mul_comm, inverse_exp]
  have c : (1:ℝ) ≤ (1 + X + X^2/2 - 2*X)*(1 + X + X^2/2) := by
    have : (1 + X + X^2/2 - 2*X)*(1 + X + X^2/2) = 1 + X^4/4 := by ring
    rw [this]; linarith [show 0 ≤ X^4 by positivity]
  have d := le_of_mul_le_mul_right (b.trans c) (by positivity)
  rw [sinh_eq]; linarith

/-- The computed value for `2^-13 ≤ x ≤ 1/2`. -/
theorem near_value {a : W} (fa : finite a) (lo : 2^136 ≤ (val a).natAbs) (hi : (val a).natAbs ≤ 2^148)
    (pos : 0 < real a) (half : real a ≤ 1/2) :
    ∃ V : ℝ, Rounds V (near a) ∧ |V - sinh (real a)| ≤ (((sumError a : ℚ) : ℝ) + 0.02)/2^48*real a := by
  have ra : ((Real32.rv a : ℚ) : ℝ) = real a := real_rv a
  have p : 0 ≤ Real32.rv a := by
    have : ((0:ℚ) : ℝ) ≤ (Real32.rv a : ℚ) := by rw [ra]; push_cast; exact pos.le
    exact_mod_cast this
  obtain ⟨pair, near⟩ := sum_near fa lo hi p
  have near := cast_within near
  push_cast at near
  rw [real_rv, real_rv, poly_cast, ra] at near
  push_cast at near
  rw [ra] at near
  have s := series_near pos half
  have whole : realPair (sum a) = ((val (sum a).hi + val (sum a).lo : ℤ) : ℝ)/2^149*(2^0/2^0) := by
    unfold realPair real; push_cast; ring
  have E : ((sumError a : ℚ) : ℝ) ≤ 5 := by
    have : sumError a ≤ 5 := by unfold sumError; split <;> norm_num
    exact_mod_cast this
  have total : |realPair (sum a) - sinh (real a)| ≤ (((sumError a : ℚ) : ℝ) + 0.02)/2^48*real a := by
    have a1 := abs_le.mp near
    have a2 := abs_le.mp s
    rw [show (((sumError a : ℚ) : ℝ) + 0.02)/2^48*real a = ((sumError a : ℚ) : ℝ)/2^48*real a + 0.02/2^48*real a by ring]
    unfold realPair
    rw [abs_le]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  have V0 : 0 < realPair (sum a) := by
    have l := sinh_line pos.le
    have b : (((sumError a : ℚ) : ℝ) + 0.02)/2^48*real a ≤ 1/2*real a := by
      refine mul_le_mul_of_nonneg_right ?_ pos.le
      rw [div_le_iff₀ (by positivity)]; norm_num; linarith
    linarith [(abs_le.mp total).1]
  refine ⟨_, ?_, total⟩
  have ne : val (sum a).hi + val (sum a).lo ≠ 0 := by
    intro z; rw [whole, z] at V0; simp at V0
  rw [whole]
  exact rounds_code ne (by rw [pow_zero, Nat.mul_one]; exact add_code pair.hi pair.lo ne)

/-! The branches for magnitudes. -/

/-- `2^-12 ≤ a < 1/4`. -/
theorem patch_rounds {a : W} (fa : finite a) {g : ℕ} {s : ℤ} (g1 : 26 ≤ g) (g2 : g ≤ 35) (s1 : 2^23 ≤ s)
    (s2 : s < 2^24) (e : val a = s*2^(149-g)) (w : wordOf g s = a) (soft : a ∉ hardWords)
    (o : outcome a = near a) : Nearest (sinh (real a)) (near a) := by
  have hX := word_real (by omega) e
  obtain ⟨Z1, Z2⟩ := scale_bounds hX (by omega) (by omega)
  have G : (0:ℝ) < 2^g := by positivity
  have pos : 0 < real a := by
    by_contra m
    have : real a*2^g ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp m) G.le
    rw [hX] at this
    have : s ≤ 0 := by exact_mod_cast this
    omega
  rw [abs_of_pos pos] at Z1 Z2
  have quarter : (2:ℝ)^24/2^g ≤ 1/4 := by
    rw [div_le_iff₀ G]
    calc (2:ℝ)^24 = 1/4*2^26 := by norm_num
      _ ≤ _ := by gcongr; norm_num
  have size : (val a).natAbs = s.natAbs*2^(149-g) := by rw [e, Int.natAbs_mul, Int.natAbs_pow]; rfl
  have lo : 2^136 ≤ (val a).natAbs := by
    rw [size]
    calc 2^136 ≤ 2^23*2^(149-g) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have hi := size_bound (n := 147) e (by omega) (by omega)
  obtain ⟨V, N, err⟩ := near_value fa lo (hi.trans (by norm_num)) pos (by linarith)
  have E : ((sumError a : ℚ) : ℝ) = 2.4 := by unfold sumError; rw [ite_eq_left hi]; norm_num
  rw [E] at err
  have line := sinh_line pos.le
  have tiny : (2.4 + 0.02)/2^48*real a ≤ real a/2^40 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num; linarith
  have V0 : 0 < V := by
    have := (abs_le.mp (err.trans tiny)).1
    norm_num at this; linarith
  have x4 : |real a| ≤ 1/4 := by rw [abs_of_pos pos]; exact Z2.trans quarter
  obtain ⟨r, mem, rg, rlo, rhi⟩ := find_patch g1 g2 s1 s2
  obtain ⟨swept, points⟩ := all_patches r mem
  have fit := List.all_eq_true.mp patches_fit r mem
  unfold patchFits Patch.ok AsIf.Expm1.small at fit
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fit
  obtain ⟨⟨⟨⟨⟨rd, rrel⟩, rpos⟩, rmix⟩, ⟨⟨ok, -⟩, endA⟩, endB⟩, sz1, sz2, sz3⟩ := fit
  have rmix : r.mix = pairMix true := rmix
  rw [← sinh_mix, ← rmix]
  have hX' := hX
  rw [← rg] at hX'
  by_cases sk : (s - r.lo).toNat ∈ r.skip
  · have p := point_sound (by rw [rg]; exact w) soft (of_pointRange points sk rlo rhi)
    rw [o] at p
    exact point_nearest hX' (x4.trans (by norm_num)) V0 N p
  have G' : (0:ℝ) < 2^r.g := by positivity
  obtain ⟨K0, b1, b2⟩ := range_of_ends hX' rlo rhi endA endB (end_bound sz1 sz3) (end_bound sz2 sz3)
    (by rw [rmix]; exact climb true (by have : (0:ℝ) ≤ r.lo := by exact_mod_cast rpos.le
                                        positivity))
  have K1 : (0:ℝ) < 2^r.K := by positivity
  have two : mixAt r.mix (real a) = 2*sinh (real a) := by rw [← sinh_mix, rmix]; ring
  have := patch_nearest (j := 1) (W := 2*V) (e2 := 2*((2.4 + 0.02)/2^48*real a)) x4 hX' ok (by omega) swept rlo rhi sk
    le_rfl K0 b1 b2
    (by rw [two, ← mul_sub, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]; gcongr)
    (by
      rw [rmix, (weights true).1, (weights true).2, rd, rrel, pow_one, rg, abs_of_pos pos]
      have cube : real a^3 ≤ real a := by
        rw [pow_succ]; exact mul_le_of_le_one_left pos.le (pow_le_one₀ pos.le (by linarith))
      generalize (2:ℝ)^24/2^g = Z at *
      calc (1 + 1)*(real a^3/2^63) + 2*((2.4 + 0.02)/2^48*real a) ≤
            (1 + 1)*(Z/2^63) + 2*((2.4 + 0.02)/2^48*Z) := by gcongr; exact cube.trans Z2
        _ = Z*((1 + 1)/2^63 + 2*((2.4 + 0.02)/2^48)) := by ring
        _ < Z*(20/2^50) := mul_lt_mul_of_pos_left (by norm_num) (lt_of_lt_of_le pos Z2)
        _ = _ := by push_cast; ring)
    (by
      calc _ ≤ 2*(real a/2^40) := by gcongr
        _ ≤ 2^r.K*4/2^40 := by
          have : 2*real a ≤ 2^r.K*4 := by
            calc 2*real a ≤ mixAt r.mix (real a) := by rw [two]; linarith
              _ ≤ _ := b2.trans (by gcongr; norm_num)
          rw [← mul_div_assoc]; gcongr
        _ = 2^r.K*(4/2^40) := by ring
        _ ≤ 2^r.K*(1/2^28) := mul_le_mul_of_nonneg_left (by norm_num) K1.le
        _ = _ := by ring)
    (by rw [pow_one, mul_div_cancel_left₀ _ (by norm_num)]; exact plain V0 N)
  rwa [pow_one] at this

/-- `1/4 ≤ a ≤ 1/2`: the polynomial, and a span. -/
theorem span_rounds {a : W} (fa : finite a) {s : ℤ} (s1 : 2^23 ≤ s) (s2 : s ≤ 2^24) (e : val a = s*2^124)
    (w : wordOf 25 s = a) (soft : a ∉ hardWords) (o : outcome a = near a) :
    Nearest (sinh (real a)) (near a) := by
  have hX := word_real (g := 25) (by omega) e
  obtain ⟨Z1, Z2⟩ := scale_bounds hX (by omega) (by omega)
  have pos : 0 < real a := by
    by_contra m
    have : real a*2^25 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp m) (by positivity)
    rw [hX] at this
    have : s ≤ 0 := by exact_mod_cast this
    omega
  rw [abs_of_pos pos] at Z1 Z2
  norm_num at Z1 Z2
  have size : (val a).natAbs = s.natAbs*2^124 := by rw [e, Int.natAbs_mul, Int.natAbs_pow]; rfl
  obtain ⟨V, N, err⟩ := near_value fa (by omega) (by omega) pos (by linarith)
  have E : ((sumError a : ℚ) : ℝ) ≤ 4.4 := by
    have : sumError a ≤ 44/10 := by unfold sumError; split <;> norm_num
    have : ((sumError a : ℚ) : ℝ) ≤ ((44/10 : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith
  have err : |V - sinh (real a)| ≤ 4.42/2^48*real a := err.trans (by gcongr; linarith)
  have line := sinh_line pos.le
  have tiny : 4.42/2^48*real a ≤ real a/2^40 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num; linarith
  have V0 : 0 < V := by
    have := (abs_le.mp (err.trans tiny)).1
    norm_num at this; linarith
  have x40 : |real a| ≤ 40 := by rw [abs_of_pos pos]; linarith
  obtain ⟨r, mem, rg, rlo, rhi⟩ := find_span (g := 25) (s := s) (by omega) le_rfl (by unfold first; simpa using s1)
    (by unfold last; simp; omega)
  obtain ⟨swept, points⟩ := all_spans r mem
  have fit := List.all_eq_true.mp spans_fit r mem
  unfold spanFits Span.ok AsIf.Expm1.small at fit
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fit
  obtain ⟨⟨⟨⟨⟨r1, r2⟩, rpos⟩, rmix⟩, ⟨ok, endA⟩, endB⟩, sz1, sz2, sz3⟩ := fit
  have rmix : r.mix = pairMix true := rmix
  rw [← sinh_mix, ← rmix]
  have hX' := hX
  rw [← rg] at hX'
  by_cases sk : (s - r.lo).toNat ∈ r.skip
  · have p := point_sound (by rw [rg]; exact w) soft (of_pointRange points sk rlo rhi)
    rw [o] at p
    exact point_nearest hX' (x40.trans (by norm_num)) V0 N p
  have G' : (0:ℝ) < 2^r.g := by positivity
  obtain ⟨K0, b1, b2⟩ := range_of_ends hX' rlo rhi endA endB (end_bound sz1 sz3) (end_bound sz2 sz3)
    (by rw [rmix]; exact climb true (by have : (0:ℝ) ≤ r.lo := by exact_mod_cast rpos.le
                                        positivity))
  have K1 : (0:ℝ) < 2^r.K := by positivity
  have two : mixAt r.mix (real a) = 2*sinh (real a) := by rw [← sinh_mix, rmix]; ring
  have := span_nearest (j := 1) (W := 2*V) (e2 := 2*(4.42/2^48*real a)) x40 ok swept rlo rhi sk
    (by
      unfold Span.step
      rw [← hX, rg]; push_cast; norm_num; ring)
    le_rfl K0 b1 b2
    (by rw [two, ← mul_sub, abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num)]; gcongr)
    (by
      have c1 : (r.r1 : ℝ) = 17 := by rw [r1, rg]; norm_num [rate]
      have c2 : (r.r2 : ℝ) = 0 := by rw [r2]; norm_num
      rw [rmix, (weights true).1, (weights true).2, c1, c2]
      have a1 := quadratic_le_exp_of_nonneg pos.le
      have a2 : exp (-real a) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      rw [show 0.9/2^48*(1*exp (real a) + 1*exp (-real a)) + 2*(4.42/2^48*real a) =
        (3.6*exp (real a) + 3.6*exp (-real a) + 35.36*real a)/2^50 by norm_num; ring]
      refine div_lt_div_of_pos_right ?_ (by positivity)
      have a3 := mul_nonneg (show 0 ≤ 1/2 - real a by linarith) (show 0 ≤ 22 - 6.598*(real a + 1/2) by linarith)
      nlinarith)
    (by
      calc _ ≤ 2*(real a/2^40) := by gcongr
        _ ≤ 2^r.K*4/2^40 := by
          have : 2*real a ≤ 2^r.K*4 := by
            calc 2*real a ≤ mixAt r.mix (real a) := by rw [two]; linarith
              _ ≤ _ := b2.trans (by gcongr; norm_num)
          rw [← mul_div_assoc]; gcongr
        _ = 2^r.K*(4/2^40) := by ring
        _ ≤ 2^r.K*(1/2^28) := mul_le_mul_of_nonneg_left (by norm_num) K1.le
        _ = _ := by ring)
    (by rw [pow_one, mul_div_cancel_left₀ _ (by norm_num)]; exact plain V0 N)
  rwa [pow_one] at this

/-- `1/2 < a < 18`: the core and its reciprocal. -/
theorem middle_rounds {a : W} (fa : finite a) {g : ℕ} {s : ℤ} (g1 : 19 ≤ g) (g2 : g ≤ 24) (s1 : first g ≤ s)
    (s2 : s < last g) (e : val a = s*2^(149-g)) (w : wordOf g s = a) (soft : a ∉ hardWords)
    (o : outcome a = both true a) : Nearest (sinh (real a)) (both true a) := by
  have hX := word_real (by omega) e
  have t1 : 2^23 ≤ s := by unfold first at s1; split at s1 <;> omega
  have t2 : s < 2^24 := by unfold last at s2; split at s2 <;> [omega; split at s2 <;> omega]
  obtain ⟨Z1, Z2⟩ := scale_bounds hX (by omega) (by omega)
  have G : (0:ℝ) < 2^g := by positivity
  have pos : 0 < real a := by
    by_contra m
    have : real a*2^g ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp m) G.le
    rw [hX] at this
    have : s ≤ 0 := by exact_mod_cast this
    omega
  rw [abs_of_pos pos] at Z1 Z2
  obtain ⟨r, mem, rg, rlo, rhi⟩ := find_span g1 (by omega) s1 s2
  obtain ⟨swept, points⟩ := all_spans r mem
  have fit := List.all_eq_true.mp spans_fit r mem
  unfold spanFits at fit
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at fit
  obtain ⟨⟨⟨⟨⟨r1, -⟩, rpos⟩, rmix⟩, ok⟩, sz⟩ := fit
  have rmix' : r.mix = pairMix true := rmix
  have size := size_bound (n := 149 + (24-g)) e (by omega) (by omega)
  have E0 := exp_pos (real a)
  have M0 := exp_pos (-real a)
  -- `e^-2x` in each binade.
  have go {c : ℝ} (lo : 1/2 ≤ real a) (hi : real a ≤ 18.1) (hc : exp (-real a) ≤ c*exp (real a))
      (wide : 3.6*(1 + c) + 4*((20.2 + 5*2^(24-g)) + (43.5 + 5*2^(24-g))*c) < 0.988*r.r1) :
      Nearest (sinh (real a)) (both true a) := by
    rw [← sinh_mix]
    refine both_nearest true fa g1 g2 rg hX size lo hi rlo rhi ok sz swept rmix' rpos.le hc wide fun sk => ?_
    have p := point_sound (by rw [rg]; exact w) soft (of_pointRange points sk rlo rhi)
    rwa [o] at p
  have power {c : ℝ} (h : 1/c ≤ exp (2*real a)) (c0 : 0 < c) : exp (-real a) ≤ c*exp (real a) := by
    have : exp (real a) = exp (2*real a)*exp (-real a) := by rw [← exp_add]; congr 1; ring
    rw [this, ← mul_assoc]
    refine le_mul_of_one_le_left M0.le ?_
    calc (1:ℝ) = c*(1/c) := by field_simp
      _ ≤ _ := by gcongr
  have e1 : (2.707:ℝ) ≤ exp 1 := by
    have l := ln2_bounds
    have q := quadratic_le_exp_of_nonneg (show 0 ≤ 1 - log 2 by linarith [l.2])
    have sq : (0.306:ℝ)^2 ≤ (1 - log 2)^2 := by gcongr; linarith [l.2]
    have e : exp 1 = 2*exp (1 - log 2) := by rw [exp_sub, exp_log (by norm_num)]; ring
    rw [e]; norm_num at sq ⊢; linarith [l.2]
  have grow (n : ℕ) (h : (n:ℝ) ≤ 2*real a) : (2.707:ℝ)^n ≤ exp (2*real a) := by
    calc (2.707:ℝ)^n ≤ (exp 1)^n := by gcongr
      _ = exp (1*n) := by rw [exp_mul, rpow_natCast]
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  rw [rg] at r1
  rcases (by omega : g = 24 ∨ g = 23 ∨ g = 22 ∨ g = 21 ∨ g = 20 ∨ g = 19) with c | c | c | c | c | c <;> subst c <;>
    norm_num [rate] at r1 Z1 Z2
  · have p := grow 1 (by push_cast; linarith)
    exact go (c := 1/2.7) (by linarith) (by norm_num; linarith) (power (by norm_num at p ⊢; linarith) (by norm_num))
      (by rw [r1]; norm_num)
  · have p := grow 2 (by push_cast; linarith)
    exact go (c := 1/7.2) (by linarith) (by norm_num; linarith) (power (by norm_num at p ⊢; linarith) (by norm_num))
      (by rw [r1]; norm_num)
  · have p := grow 4 (by push_cast; linarith)
    exact go (c := 1/50) (by linarith) (by norm_num; linarith) (power (by norm_num at p ⊢; linarith) (by norm_num))
      (by rw [r1]; norm_num)
  · have p := grow 8 (by push_cast; linarith)
    exact go (c := 1/2800) (by linarith) (by norm_num; linarith) (power (by norm_num at p ⊢; linarith) (by norm_num))
      (by rw [r1]; norm_num)
  · have p := grow 8 (by push_cast; linarith)
    exact go (c := 1/2800) (by linarith) (by norm_num; linarith) (power (by norm_num at p ⊢; linarith) (by norm_num))
      (by rw [r1]; norm_num)
  · have p := grow 8 (by push_cast; linarith)
    refine go (c := 1/2800) (by linarith) ?_ (power (by norm_num at p ⊢; linarith) (by norm_num)) (by rw [r1]; norm_num)
    have : (s:ℝ) ≤ ((18*2^19 : ℤ) : ℝ) := by exact_mod_cast (show s ≤ 18*2^19 by simpa [last] using s2.le)
    rw [← hX] at this
    norm_num at this ⊢; linarith

/-- `18 ≤ a` below the overflow. -/
theorem large_rounds {a : W} (fa : finite a) (low : a.toNat < 2^31) (h1 : 0x41900000 ≤ a.toNat)
    (h2 : a.toNat < 0x42b2d4fd) (soft : a ∉ hardWords) : Nearest (sinh (real a)) (top a) := by
  obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := Exp.word_at (x := a) (by omega) (by omega)
  rw [Nat.mod_eq_of_lt low] at hg hs
  have spos : 0 ≤ s := by omega
  have hX := word_real (by omega) e
  have not_top : a ∉ topHard := fun m =>
    soft (List.contains_iff_mem.mp (List.all_eq_true.mp top_hard a m))
  have x18 : 18 ≤ real a := by
    have G : (0:ℝ) < 2^g := by positivity
    have : (18*2^g : ℤ) ≤ s := by
      rcases (by omega : g = 19 ∨ g = 18 ∨ g = 17) with c | c | c <;> subst c <;> omega
    have : ((18*2^g : ℤ) : ℝ) ≤ s := by exact_mod_cast this
    push_cast at this
    rw [← hX] at this
    exact le_of_mul_le_mul_right this G
  obtain ⟨-, Z2⟩ := scale_bounds hX (by omega) (by omega)
  rw [abs_of_nonneg (by linarith)] at Z2
  have x128 : real a ≤ 128 := by
    refine Z2.trans ?_
    rw [div_le_iff₀ (by positivity)]
    calc (2:ℝ)^24 = 128*2^17 := by norm_num
      _ ≤ _ := by gcongr <;> [norm_num; omega]
  rw [← sinh_mix]
  rcases (by omega : g = 19 ∨ g = 18 ∨ (g = 17 ∧ s < 11629080) ∨ (g = 17 ∧ 11629080 ≤ s)) with c | c | ⟨c, t⟩ | ⟨c, t⟩ <;>
    subst c
  · exact top_nearest true fa (g := 19) (r := Exp.p4) (e := 5) rfl (by omega) (by decide +kernel) (by omega) (by decide +kernel)
      (by decide +kernel) Exp.p4_clear (show (8388608:ℤ) ≤ s by omega) (show s < 16777216 by omega) hX
      (size_bound e (by omega) (by omega)) x18 x128 fun sk =>
        of_topRange top4_points sk (show (8388608:ℤ) ≤ s by omega) (show s < 16777216 by omega) (by omega) w not_top
  · exact top_nearest true fa (g := 18) (r := Exp.p5) (e := 6) rfl (by omega) (by decide +kernel) (by omega) (by decide +kernel)
      (by decide +kernel) Exp.p5_clear (show (8388608:ℤ) ≤ s by omega) (show s < 16777216 by omega) hX
      (size_bound e (by omega) (by omega)) x18 x128 fun sk =>
        of_topRange top5_points sk (show (8388608:ℤ) ≤ s by omega) (show s < 16777216 by omega) (by omega) w not_top
  · exact top_nearest true fa (g := 17) (r := Exp.p6) (e := 7) rfl (by omega) (by decide +kernel) (by omega) (by decide +kernel)
      (by decide +kernel) Exp.p6_clear (show (8388608:ℤ) ≤ s by omega) (show s < 11629080 by omega) hX
      (size_bound e (by omega) (by omega)) x18 x128 fun sk =>
        of_topRange top6_points sk (show (8388608:ℤ) ≤ s by omega) (show s < 11629080 by omega) (by omega) w not_top
  · exact top_nearest true fa (g := 17) (r := topRun) (e := 7) rfl (by omega) (by decide +kernel) (by omega) (by decide +kernel)
      (by decide +kernel) topRun_clear (show (11629080:ℤ) ≤ s by omega) (show s < 11719933 by omega) hX
      (size_bound e (by omega) (by omega)) x18 x128 fun sk =>
        of_topRange topRun_points sk (show (11629080:ℤ) ≤ s by omega) (show s < 11719933 by omega) (by omega) w not_top

/-- **Every magnitude with an ordinary result.** -/
theorem ordinary_rounds {a : W} (fa : finite a) (low : a.toNat < 2^31) (h1 : 0x39800000 ≤ a.toNat)
    (h2 : a.toNat < 0x42b2d4fd) (soft : a ∉ hardWords) : Nearest (sinh (real a)) (outcome a) := by
  by_cases n : a.toNat ≤ 0x3f000000
  · have o : outcome a = near a := by
      unfold outcome; rw [BitVec.ule, decide_eq_true (by exact n), cond_t]
    rw [o]
    obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := Exp.word_at (x := a) (by omega) (by omega)
    rw [Nat.mod_eq_of_lt low] at hg hs
    by_cases q : a.toNat = 0x3f000000
    · -- `1/2` is the end of the last span.
      have g24 : g = 24 := by omega
      have se : s = 2^23 := by omega
      subst g24 se
      exact span_rounds fa (s := 2^24) (by omega) (by omega) (by rw [e]; norm_num) (by rw [← w]; decide) soft o
    by_cases g25 : g = 25
    · subst g25; exact span_rounds fa (by omega) (by omega) e w soft o
    · exact patch_rounds fa (by omega) (by omega) (by omega) (by omega) e w soft o
  have o1 : outcome a = cond (BitVec.ule 0x41900000#32 a) (top a) (both true a) := by
    unfold outcome; rw [BitVec.ule, decide_eq_false (by exact n), cond_f]
  by_cases m : 0x41900000 ≤ a.toNat
  · rw [o1, BitVec.ule, decide_eq_true (by exact m), cond_t]
    exact large_rounds fa low m h2 soft
  · rw [BitVec.ule, decide_eq_false (by exact m), cond_f] at o1
    rw [o1]
    obtain ⟨g, s, hg, hs, sg, s1, s2, e, w⟩ := Exp.word_at (x := a) (by omega) (by omega)
    rw [Nat.mod_eq_of_lt low] at hg hs
    exact middle_rounds fa (by omega) (by omega) (by unfold first; split <;> omega)
      (by unfold last; split <;> [omega; split <;> omega]) e w soft o1

/-- `|x| < 2^-12`: the result is `x`. -/
theorem tiny_rounds {x : W} (n0 : x.toNat % 2^31 ≠ 0) (h : x.toNat % 2^31 < 0x39800000) :
    Rounds (sinh (real x)) x := by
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
  generalize real x = X at *
  have small : |X| ≤ 1 := by norm_num at x1; linarith
  have b1 := exp_bound small (show 0 < 4 by norm_num)
  have b2 := exp_bound (x := -X) (by rwa [abs_neg]) (show 0 < 4 by norm_num)
  rw [abs_neg] at b2
  norm_num [Finset.sum_range_succ, Nat.factorial] at b1 b2
  have t : |X|^4*(5/96) ≤ |X|^3*(1/30) := by
    rw [pow_succ |X| 3, mul_assoc]; gcongr; linarith
  have cube : |X^3| = |X|^3 := abs_pow X 3
  have c3 := abs_le.mp cube.le
  have a1 := abs_le.mp (b1.trans t)
  have a2 := abs_le.mp (b2.trans t)
  have near : |sinh X - X| ≤ |X|^3*(1/5) := by
    rw [sinh_eq, abs_le]; ring_nf at a1 a2 c3 ⊢; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, c3.1, c3.2]
  refine lt_of_le_of_lt near ?_
  calc |X|^3*(1/5) = |X| * (|X|^2*(1/5)) := by ring
    _ < |X| * ((1/2^12)^2*(1/5)) := by gcongr
    _ ≤ |X| * (1/2^25) := mul_le_mul_of_nonneg_left (by norm_num) x0.le
    _ = _ := by ring

/-- `a ≥ 89.416`: overflow. -/
theorem high_rounds {a : W} (h : 0x42b2d4fd ≤ a.toNat) (h' : a.toNat < 2^31) :
    Nearest (sinh (real a)) 0x7f800000#32 := by
  have T : (0:ℝ) < 2^149 := by positivity
  have v : 0xb2d4fd*2^132 ≤ val a := by
    have c := (val_code a).1
    have d := (val_code a).2.1 h'
    have : value F.n 0x42b2d4fd ≤ value F.n (a.toNat % 2^31) := value_le.mpr (by omega)
    rw [show value F.n 0x42b2d4fd = 0xb2d4fd*2^132 by decide +kernel, ← c] at this
    omega
  have X : (0xb2d4fd/2^17 : ℝ) ≤ real a := by
    unfold real
    rw [le_div_iff₀ T]
    have : ((0xb2d4fd*2^132 : ℤ) : ℝ) ≤ (val a : ℝ) := by exact_mod_cast v
    refine le_trans (le_of_eq ?_) this
    push_cast; norm_num
  have l := abs_le.mp ln2_near
  have n : 129*(ln2 + 1/2^99) + 1/2^18 ≤ 0xb2d4fd/2^17 := by unfold ln2; norm_num
  have e : (2:ℝ)^129*(1 + 1/2^18) ≤ exp (real a) := by
    have p : (2:ℝ)^129 = exp (log 2*(129:ℕ)) := by rw [exp_mul, exp_log (by norm_num), rpow_natCast]
    have b := add_one_le_exp ((1:ℝ)/2^18)
    calc _ ≤ exp (log 2*(129:ℕ))*exp (1/2^18) := by rw [← p]; gcongr; linarith
      _ = exp (log 2*(129:ℕ) + 1/2^18) := (exp_add _ _).symm
      _ ≤ _ := exp_le_exp.mpr (by push_cast; linarith [l.2])
  have m : exp (-real a) ≤ 1 := exp_le_one_iff.mpr (by norm_num at X; linarith)
  refine nearest_top ?_
  rw [sinh_eq]
  norm_num at e ⊢; linarith

/-- The inputs of the table. -/
theorem hard_rounds {a : W} (h : a ∈ hardWords) : Nearest (sinh (real a)) (as_if_sinhf_cr a) ∧
    as_if_sinhf_cr (0x80000000#32 ||| a) = 0x80000000#32 ||| as_if_sinhf_cr a := by
  have ok := List.all_eq_true.mp entries_ok a h
  rw [Bool.and_eq_true, beq_iff_eq] at ok
  refine ⟨?_, ok.2⟩
  have ok := ok.1
  unfold hardOk at ok
  extract_lets g s at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨e, g17, hg⟩, b⟩ := ok
  have hX := word_real hg e
  obtain ⟨-, Z2⟩ := scale_bounds hX (by omega) (by omega)
  have x128 : |real a| ≤ 128 := by
    refine Z2.trans ?_
    rw [div_le_iff₀ (by positivity)]
    calc (2:ℝ)^24 = 128*2^17 := by norm_num
      _ ≤ _ := by gcongr; norm_num
  have := nearest_of_between (den := 2) (by norm_num) hX x128 b
  rw [← sinh_mix]
  exact_mod_cast this

end AsIfReal.Sinh

namespace AsIfReal
open AsIf AsIf.Hyp AsIf.Sinh AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1 AsIfReal.Hyp AsIfReal.Sinh

set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

/-- **`as_if_sinhf_cr` is correctly rounded.** For every finite input other than a zero, subnormals
included, the result is the binary32 number nearest to `sinh x`, ties to even, with the sign of the
exact value and with overflow to infinity. A zero gives itself, with its sign. -/
theorem sinhf_correct {x : BitVec 32} (fx : finite x) :
    (real x = 0 ∧ as_if_sinhf_cr x = x) ∨ Rounds (sinh (real x)) (as_if_sinhf_cr x) := by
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
  have pos : 0 < sinh |real x| := by
    have c := (val_code x).1
    have : 0 < (val x).natAbs := by
      rw [c]
      by_contra m
      have : x.toNat % 2^31 ≤ 0 := value_le.mp (by rw [show value F.n 0 = 0 by decide +kernel]; omega)
      omega
    have : real x ≠ 0 := by
      unfold real
      have : (val x : ℝ) ≠ 0 := by exact_mod_cast (show val x ≠ 0 by omega)
      positivity
    exact lt_of_lt_of_le (abs_pos.mpr this) (sinh_line (abs_nonneg _))
  by_cases high : 0x42b2d4fd ≤ x.toNat % 2^31
  · rw [of_high high (by omega)]
    exact signed_rounds sinh_neg pos (by rw [← ra]; exact high_rounds (by omega) (by omega))
  by_cases hard : (x &&& 0x7fffffff#32) ∈ hardWords
  · obtain ⟨N, S⟩ := hard_rounds hard
    have e : as_if_sinhf_cr x = (x &&& 0x80000000#32) ||| as_if_sinhf_cr (x &&& 0x7fffffff#32) := by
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
    exact signed_rounds sinh_neg pos (by rw [← ra]; exact N)
  · rw [ordinary (by omega) (by omega) hard]
    exact signed_rounds sinh_neg pos (by rw [← ra]; exact ordinary_rounds fa (by omega) (by omega) (by omega) hard)

/-- The remaining inputs: an infinity gives itself, and a NaN gives a NaN. -/
theorem sinhf_special : as_if_sinhf_cr 0x7f800000#32 = 0x7f800000#32 ∧
    as_if_sinhf_cr 0xff800000#32 = 0xff800000#32 ∧
    ∀ x : BitVec 32, 0x7f800000 < x.toNat % 2^31 → 0x7f800000 < (as_if_sinhf_cr x).toNat % 2^31 := by
  refine ⟨of_high (by decide) (by decide), of_high (by decide) (by decide), fun x h => ?_⟩
  rw [Sinh.of_nan h]
  change 0x7f800000 < (add x x).toNat % 2^31
  have nan : Fused.read F x.toNat = .nan := by
    unfold Fused.read
    rw [F_sign, F_inf]
    exact ite_eq_left h
  unfold add
  rw [nan]
  decide +kernel

end AsIfReal
