import AsIf.Math64.Parts
import AsIf.Math64.Pow
import AsIfReal.Math64.LogRound
import AsIfReal.Math64.PowExp
import AsIfReal.Math64.PowLn
import AsIfReal.Math64.PowNear
import AsIfReal.Math64.RoundTest

/-!
**Correct rounding of `pow`**, `kernels/math64/pow.h`, for all 2¹²⁸ pairs of words:

* `pow_correct`: a finite `x > 0` and a finite `y`.
* `pow_negative`: a finite `x < 0` and an integer `y`.
* `pow_special`: every other pair.

The program has a loop without a bound for pairs next to a midpoint. The theorems say that it ends.
-/

namespace AsIfReal.Math64
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

namespace Pow
open AsIf.Math64.Pow LogRound

/-! The sizes of `y`, `log x` and their product. -/

theorem point_power {b : ℕ} (h1 : 1 ≤ b) (h2 : b ≤ 2046) :
    point .binary64 (b*2^52) = 2^((b:ℤ) - 1023) := by
  rw [PowerRound.point_normal (by omega) (by omega), Nat.mul_mod_left,
    Nat.mul_div_cancel _ (by norm_num), show ((2^52 + 0 : ℕ) : ℝ) = 2^(52:ℤ) by norm_num,
    ← zpow_add₀ (by norm_num)]
  congr 1
  ring

theorem size (y : W64) : |real64 y| = point .binary64 (y.toNat % 2^63) := (real64_code y).1

theorem large {y : W64} (h : 0x43f0000000000000 ≤ y.toNat % 2^63) : 2^64 ≤ |real64 y| := by
  have := point_le (f := .binary64) (show 1087*2^52 ≤ y.toNat % 2^63 by omega)
  rw [point_power (by norm_num) (by norm_num)] at this
  rw [size]
  exact le_trans (by norm_num) this

theorem not_large {y : W64} (h : y.toNat % 2^63 < 0x43f0000000000000) : |real64 y| ≤ 2^64 := by
  have := point_le (f := .binary64) (show y.toNat % 2^63 ≤ 1087*2^52 by omega)
  rw [point_power (by norm_num) (by norm_num)] at this
  rw [size]
  exact this.trans (by norm_num)

theorem not_tiny {y : W64} (h : 0x3bf0000000000000 ≤ y.toNat % 2^63) : 1/2^64 ≤ |real64 y| := by
  have := point_le (f := .binary64) (show 959*2^52 ≤ y.toNat % 2^63 by omega)
  rw [point_power (by norm_num) (by norm_num)] at this
  rw [size]
  exact le_trans (by norm_num) this

theorem tiny_y {y : W64} (h : y.toNat % 2^63 < 0x3bf0000000000000) : |real64 y| ≤ 1/2^64 := by
  have := point_le (f := .binary64) (show y.toNat % 2^63 ≤ 959*2^52 by omega)
  rw [point_power (by norm_num) (by norm_num)] at this
  rw [size]
  exact this.trans (by norm_num)

variable {a x y : W64}

/-- `log x` for a positive finite `x ≠ 1`. -/
theorem log_word (a0 : 0 < a.toNat) (a1 : a.toNat < 0x7ff0000000000000) (ne : real64 a ≠ 1) :
    0 < real64 a ∧ 1/2^53 ≤ |log (real64 a)| ∧ |log (real64 a)| ≤ 750 ∧
      Approx (1/2^52) (9/8/2^76) (asif_m64_pow_ln (asif_m64_normalize a)) (log (real64 a)) := by
  have X := LogCore.normalize_real a0 a1
  obtain ⟨m1, m2, e1, -⟩ := normalize_eq a0 a1
  obtain ⟨p, s1, s2⟩ := log_size m1 m2 (by omega) (by omega) X ne
  exact ⟨p, s1, s2, PowLn.pow_ln m1 m2 e1 X ne⟩

/-- The exponent `t` of the program. -/
theorem exponent (a0 : 0 < a.toNat) (a1 : a.toNat < 0x7ff0000000000000) (ne : real64 a ≠ 1)
    (fy : finite y) (y1 : 1/2^64 ≤ |real64 y|) (y2 : |real64 y| ≤ 2^64) :
    Approx (1/2^51) (1.1251/2^76)
      (asif_m64_dd_mul_d (asif_m64_pow_ln (asif_m64_normalize a)) y)
      (log (real64 a) * real64 y) := by
  obtain ⟨-, l1, l2, l⟩ := log_word a0 a1 ne
  have low {n : ℕ} (h : n ≤ 400) : (1:ℝ)/2^400 ≤ 1/2^n :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)
  have up {n : ℕ} (h : n ≤ 400) : (2:ℝ)^n ≤ 2^400 := pow_le_pow_right₀ (by norm_num) h
  refine l.mul_d fy ⟨(low (by norm_num)).trans l1, l2.trans (le_trans (by norm_num)
    (up (n := 10) (by norm_num)))⟩ ⟨(low (by norm_num)).trans y1, y2.trans (up (by norm_num))⟩
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The constants of the two comparisons. -/
theorem constants : (finite 0x40862e6666666666#64 ∧
      709.79 ≤ real64 0x40862e6666666666#64 ∧ real64 0x40862e6666666666#64 ≤ 709.8) ∧
    (finite (dneg 0x408749999999999a#64) ∧
      -745.21 ≤ real64 (dneg 0x408749999999999a#64) ∧
      real64 (dneg 0x408749999999999a#64) ≤ -745.2) := by
  refine ⟨⟨by unfold finite; decide, ?_⟩, ⟨finite_dneg.mpr (by unfold finite; decide), ?_⟩⟩
  · rw [ExpCore.const (m := 0x162e6666666666) (k := 1031) (n := 43) (by decide +kernel)
      (by norm_num)]
    constructor <;> norm_num
  · rw [real64_dneg, ExpCore.const (m := 0x1749999999999a) (k := 1031) (n := 43)
      (by decide +kernel) (by norm_num)]
    constructor <;> norm_num

/-- The exponents from which on the result is infinite or zero. -/
theorem borders : (2:ℝ)^1024 ≤ exp 709.785 ∧ exp (-745.15) ≤ 2^(-1075:ℤ) := by
  obtain ⟨l1, l2⟩ := (abs_le.mp ExpTable.ln2_near)
  unfold ExpTable.ln2 at l1 l2
  norm_num at l1 l2
  constructor
  · rw [← exp_log (show (0:ℝ) < 2^1024 by positivity), log_pow]
    refine exp_le_exp.mpr ?_
    norm_num
    linarith
  · rw [← exp_log (show (0:ℝ) < 2^(-1075:ℤ) by positivity), log_zpow]
    refine exp_le_exp.mpr ?_
    norm_num
    linarith

theorem nearest_one : Nearest64 1 0x3ff0000000000000#64 := by
  have h := nearest_point (f := .binary64) (m := 0x3ff0000000000000) (by decide +kernel)
  have e : point .binary64 0x3ff0000000000000 = 1 := by
    rw [show 0x3ff0000000000000 = 1023*2^52 by norm_num, point_power (by norm_num) (by norm_num)]
    norm_num
  rw [e] at h
  exact h

/-- Numbers next to 1 round to 1. -/
theorem nearest_one_of {v : ℝ} (h1 : 1 - 1/2^54 < v) (h2 : v < 1 + 1/2^53) :
    Nearest64 v 0x3ff0000000000000#64 := by
  have c1 : cut .binary64 (0x3ff0000000000000-1) = 1 - 1/2^54 := by
    rw [cut_eq, show 0x3ff0000000000000 - 1 + 1 = 1023*2^52 by norm_num,
      point_power (by norm_num) (by norm_num),
      PowerRound.point_normal (by norm_num) (by norm_num)]
    norm_num
  have c2 : cut .binary64 0x3ff0000000000000 = 1 + 1/2^53 := by
    rw [cut_eq, show 0x3ff0000000000000 = 1023*2^52 by norm_num,
      point_power (by norm_num) (by norm_num),
      PowerRound.point_normal (by norm_num) (by norm_num)]
    norm_num
  have h := (RoundTest.nearest_iff (f := .binary64) (v := v) (m := 0x3ff0000000000000)
    (by norm_num) (by decide +kernel)).mpr
    ⟨.inl (by rw [c1]; exact h1), not_or.mpr ⟨by rw [c2]; exact not_lt.mpr h2.le,
      fun e => absurd e.1 (by rw [c2]; exact h2.ne')⟩⟩
  exact h

/-- **The main path**, for `a = |x|`. -/
theorem core_spec (sign : W64) (a0 : 0 < a.toNat) (a1 : a.toNat < 0x7ff0000000000000)
    (ne : real64 a ≠ 1) (y1 : 0x3bf0000000000000 ≤ y.toNat % 2^63)
    (y2 : y.toNat % 2^63 < 0x43f0000000000000) :
    ∃ r, Nearest64 (real64 a ^ real64 y) r ∧
      ∃ N, ∀ fuel ≥ N, core fuel sign a y = some (sign ||| r) := by
  have fy : finite y := lt_trans y2 (by decide +kernel)
  have h := exponent a0 a1 ne fy (not_tiny y1) (not_large y2)
  obtain ⟨p, -⟩ := log_word a0 a1 ne
  obtain ⟨⟨fA, A1, A2⟩, fB, B1, B2⟩ := constants
  obtain ⟨hi, lo⟩ := borders
  have v := rpow_def_of_pos p (real64 y)
  unfold core
  dsimp only
  generalize asif_m64_dd_mul_d (asif_m64_pow_ln (asif_m64_normalize a)) y = t at *
  generalize log (real64 a) * real64 y = T at *
  obtain ⟨⟨⟨f1, f2⟩, low⟩, near⟩ := h
  have n := abs_le.mp near
  have l := abs_le.mp low
  unfold realDD at n
  by_cases c1 : dlt 0x40862e6666666666#64 t.hi = true
  · have g := (dlt_iff fA f1).mp c1
    refine ⟨0x7ff0000000000000#64, ExpStep.nearest_inf (hi.trans ?_), 0, fun fuel _ => by
      rw [c1, Bool.cond_true]⟩
    rw [v]
    refine exp_le_exp.mpr ?_
    rw [abs_of_nonneg (show 0 ≤ real64 t.hi by linarith)] at l
    rcases abs_cases T with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at n <;> norm_num at n l ⊢ <;> linarith
  have n1 : real64 t.hi ≤ 709.8 := (not_lt.mp (mt (dlt_iff fA f1).mpr c1)).trans A2
  rw [Bool.not_eq_true] at c1
  by_cases c2 : dlt t.hi (dneg 0x408749999999999a#64) = true
  · have g := (dlt_iff f1 fB).mp c2
    refine ⟨0#64, ExpStep.nearest_zero (le_trans ?_ lo), 0, fun fuel _ => by
      rw [c1, c2, Bool.cond_false, Bool.cond_true, BitVec.or_zero]⟩
    rw [v]
    refine exp_le_exp.mpr ?_
    rw [abs_of_nonpos (show real64 t.hi ≤ 0 by linarith)] at l
    rcases abs_cases T with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at n <;> norm_num at n l ⊢ <;> linarith
  have n2 : -745.21 ≤ real64 t.hi := B1.trans (not_lt.mp (mt (dlt_iff f1 fB).mpr c2))
  rw [Bool.not_eq_true] at c2
  have H : |real64 t.hi| ≤ 745.21 := abs_le.mpr ⟨by linarith, by linarith⟩
  have T1 : |T| ≤ 745.22 := by
    rcases abs_cases T with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at n ⊢ <;> norm_num at n l H ⊢ <;> linarith
  have g := PowExp.pow_exp (T := T) f1 f2 (H.trans (by norm_num))
    (low.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
    (near.trans ((mul_le_mul_of_nonneg_left T1 (by norm_num)).trans (by norm_num)))
  rw [← v] at g
  rw [c1, c2]
  generalize asif_m64_pow_exp t = r at *
  by_cases s : r.sure = 0#32
  · obtain ⟨g1, g2, g3⟩ := g.2 s
    obtain ⟨w, hw, N, hN⟩ := PowNear.near_spec g1 a0 a1 ne (by omega) y2 g2.le g3.le
    refine ⟨w, hw, N, fun fuel hf => ?_⟩
    rw [Bool.cond_false, Bool.cond_false, s, bne_self_eq_false, Bool.cond_false, hN fuel hf]
  · exact ⟨r.c, g.1 s, 0, fun fuel _ => by
      rw [Bool.cond_false, Bool.cond_false, bne_iff_ne.mpr s, Bool.cond_true]⟩

/-- `|y| < 2^-64`. -/
theorem tiny_spec (a0 : 0 < a.toNat) (a1 : a.toNat < 0x7ff0000000000000) (ne : real64 a ≠ 1)
    (h : y.toNat % 2^63 < 0x3bf0000000000000) :
    Nearest64 (real64 a ^ real64 y) 0x3ff0000000000000#64 := by
  obtain ⟨p, -, l, -⟩ := log_word a0 a1 ne
  rw [rpow_def_of_pos p]
  have T : |log (real64 a) * real64 y| ≤ 750*(1/2^64) := by
    rw [abs_mul]; exact mul_le_mul l (tiny_y h) (abs_nonneg _) (by norm_num)
  generalize log (real64 a) * real64 y = T' at *
  obtain ⟨t1, t2⟩ := abs_le.mp T
  have e1 := add_one_le_exp T'
  have e2 := add_one_le_exp (-T')
  have e3 : exp T' * exp (-T') = 1 := by rw [← exp_add]; simp
  refine nearest_one_of (by norm_num at t1 t2 ⊢; linarith) ?_
  have : exp T' * (1 - 750*(1/2^64)) ≤ 1 := by
    rw [← e3]; exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  norm_num at this ⊢
  linarith

/-- `|y| ≥ 2^64`. -/
theorem large_spec (a0 : 0 < a.toNat) (a1 : a.toNat < 0x7ff0000000000000) (ne : real64 a ≠ 1)
    (y1 : 0x43f0000000000000 ≤ y.toNat % 2^63) :
    Nearest64 (real64 a ^ real64 y) (if 0x3ff0000000000000 < a.toNat ↔ y.toNat < 2^63 then
      0x7ff0000000000000#64 else 0#64) := by
  obtain ⟨p, l, -⟩ := log_word a0 a1 ne
  have big : (2:ℝ)^11 ≤ |log (real64 a) * real64 y| := by
    rw [abs_mul]
    calc (2:ℝ)^11 = 1/2^53*2^64 := by norm_num
      _ ≤ _ := mul_le_mul l (large y1) (by positivity) (abs_nonneg _)
  obtain ⟨hi, lo⟩ := borders
  have one : 0x3ff0000000000000 < a.toNat ↔ 0 < log (real64 a) := by
    rw [log_pos_iff p.le, ← real64_one, real64_pos (w := a) (by omega), real64_pos (by decide),
      ← not_le, ← not_le, not_iff_not]
    exact point_le_iff.symm
  have pos : y.toNat < 2^63 ↔ 0 < real64 y := by
    obtain ⟨s1, s2⟩ := real64_sign (x := y) (by omega)
    constructor
    · exact s1
    · intro h
      by_contra c
      linarith [s2 (not_lt.mp c)]
  have y0 : real64 y ≠ 0 := by
    intro e
    have := large y1
    rw [e, abs_zero] at this
    norm_num at this
  have l0 : log (real64 a) ≠ 0 := by
    intro e
    rw [e, abs_zero] at l
    norm_num at l
  rw [rpow_def_of_pos p]
  by_cases c : 0 < log (real64 a) ↔ 0 < real64 y
  · rw [ite_eq_left ((one.trans c).trans pos.symm)]
    refine ExpStep.nearest_inf (hi.trans (exp_le_exp.mpr ?_))
    have : 0 < log (real64 a) * real64 y := by
      by_cases d : 0 < real64 y
      · exact mul_pos (c.mpr d) d
      · exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.mp (mt c.mp d)) l0)
          (lt_of_le_of_ne (not_lt.mp d) y0)
    rw [abs_of_pos this] at big
    exact le_trans (by norm_num) big
  · rw [ite_eq_right fun e => c ((one.symm.trans e).trans pos)]
    refine ExpStep.nearest_zero ((exp_le_exp.mpr ?_).trans lo)
    have : log (real64 a) * real64 y < 0 := by
      by_cases d : 0 < real64 y
      · exact mul_neg_of_neg_of_pos
          (lt_of_le_of_ne (not_lt.mp fun e => c (iff_of_true e d)) l0) d
      · refine mul_neg_of_pos_of_neg ?_ (lt_of_le_of_ne (not_lt.mp d) y0)
        by_contra e
        exact c (iff_of_false e d)
    rw [abs_of_neg this] at big
    norm_num at big ⊢
    linarith

/-! Parity and signs. -/

/-- The parity of a finite `y ≠ 0`, as the program computes it. -/
theorem parity_real (fy : finite y) (y0 : y.toNat % 2^63 ≠ 0) :
    (parity y = 0#32 ∧ ∀ n : ℤ, real64 y ≠ n) ∨
    (parity y = 1#32 ∧ ∃ n : ℤ, real64 y = n ∧ n % 2 = 1) ∨
    (parity y = 2#32 ∧ ∃ n : ℤ, real64 y = n ∧ n % 2 = 0) := by
  have fy' : y.toNat % 2^63 < 0x7ff0000000000000 := fy
  have low := Math64.Pow.and_low y
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = 2^1074 := ⟨_, rfl⟩
  have D : (0:ℝ) < T := by exact_mod_cast Math64.Pow.unit_pos hT
  have h := parity_spec (u := y &&& 0x7fffffffffffffff#64) hT (by omega) (by omega)
  change (parity y = _ ∧ _) ∨ (parity y = _ ∧ _) ∨ (parity y = _ ∧ _) at h
  rw [low] at h
  obtain ⟨g, s⟩ : ∃ g : ℤ, (g = 1 ∨ g = -1) ∧
      real64 y = g * ((value (2^52) (y.toNat % 2^63) : ℝ)/T) := by
    have c := real64_split y
    have hT' : (T:ℝ) = 2^1074 := by rw [hT, Nat.cast_pow, Nat.cast_ofNat]
    rw [← hT'] at c
    by_cases p : y.toNat < 2^63
    · exact ⟨1, .inl rfl, by rw [c.1 p, Int.cast_one, one_mul]⟩
    · exact ⟨-1, .inr rfl, by rw [c.2 (not_lt.mp p), Int.cast_neg, Int.cast_one, neg_one_mul]⟩
  obtain ⟨g1, s⟩ := s
  clear hT
  generalize value (2^52) (y.toNat % 2^63) = V at *
  have whole (z : V % T = 0) : real64 y = ((g * (V / T : ℕ) : ℤ) : ℝ) := by
    have e : (V:ℝ) = (V / T : ℕ) * T := by
      exact_mod_cast (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero z)).symm
    rw [s, e, mul_div_cancel_right₀ _ D.ne', Int.cast_mul, Int.cast_natCast]
  rcases h with ⟨h, z⟩ | ⟨h, z, o⟩ | ⟨h, z, o⟩
  · refine .inl ⟨h, fun n e => z ?_⟩
    have q : (V:ℝ) = ((g * n : ℤ) : ℝ) * T := by
      rw [s] at e
      push_cast
      rw [← e]
      rcases g1 with g1 | g1 <;> rw [g1] <;> push_cast <;> field_simp
    have q : (V:ℤ) = T * (g * n) := by rw [mul_comm]; exact_mod_cast q
    exact Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp ⟨_, q⟩)
  · refine .inr (.inl ⟨h, _, whole z, ?_⟩)
    generalize V / T = W at o ⊢
    rcases g1 with g1 | g1 <;> rw [g1] <;> omega
  · refine .inr (.inr ⟨h, _, whole z, ?_⟩)
    generalize V / T = W at o ⊢
    rcases g1 with g1 | g1 <;> rw [g1] <;> omega

/-- The sign of a nonzero finite word. -/
theorem sign_real (x0 : x.toNat % 2^63 ≠ 0) : real64 x < 0 ↔ 2^63 ≤ x.toNat := by
  obtain ⟨p, n⟩ := real64_sign (x := x) (Nat.pos_of_ne_zero x0)
  constructor
  · intro h
    by_contra c
    linarith [p (not_le.mp c)]
  · exact n

theorem zero_real : real64 x = 0 ↔ x.toNat % 2^63 = 0 := by
  constructor
  · intro h
    by_contra c
    obtain ⟨p, n⟩ := real64_sign (x := x) (Nat.pos_of_ne_zero c)
    rcases Nat.lt_or_ge x.toNat (2^63) with l | l
    · linarith [p l]
    · linarith [n l]
  · intro h
    have := size x
    rw [h] at this
    unfold point at this
    simpa [value] using this

/-- The word without its sign bit. -/
theorem magnitude (x : W64) : real64 (x &&& 0x7fffffffffffffff#64) = |real64 x| := by
  have low := Math64.Pow.and_low x
  rw [real64_pos (by omega), low, size]

/-- The sign of the result is that of `x` for an odd `y`. -/
theorem sign_even (h : parity y ≠ 1#32) : signWord x y = 0#64 := by
  unfold signWord
  rw [beq_false_of_ne h, Bool.cond_false]

theorem sign_plus (h : x.toNat < 2^63) : signWord x y = 0#64 := by
  unfold signWord
  rw [and_high, decide_eq_false (by omega), Bool.cond_false]
  cases parity y == 1#32 <;> rfl

/-- **The magnitude of the result**, for a finite `x ≠ 0` with `|x| ≠ 1` and a finite `y ≠ 0` that
is an integer if `x < 0`. -/
theorem body (fx : finite x) (fy : finite y) (x0 : x.toNat % 2^63 ≠ 0) (y0 : y.toNat % 2^63 ≠ 0)
    (ne : x.toNat % 2^63 ≠ 0x3ff0000000000000) (h : x.toNat < 2^63 ∨ parity y ≠ 0#32) :
    ∃ r, Nearest64 (|real64 x| ^ real64 y) r ∧
      ∃ N, ∀ fuel ≥ N, as_if_pow_cr fuel x y = some (signWord x y ||| r) := by
  have fx' : x.toNat % 2^63 < 0x7ff0000000000000 := fx
  have fy' : y.toNat % 2^63 < 0x7ff0000000000000 := fy
  have low := Math64.Pow.and_low x
  have ne' : real64 (x &&& 0x7fffffffffffffff#64) ≠ 1 := by
    intro e
    have := congrArg BitVec.toNat (eq_one (by omega) e)
    rw [low] at this
    exact ne this
  have x1 : x ≠ 0x3ff0000000000000#64 := by
    intro e; rw [e] at ne; exact ne (by decide)
  rw [← magnitude]
  by_cases big : 0x43f0000000000000 ≤ y.toNat % 2^63
  · refine ⟨_, large_spec (by omega) (by omega) ne' big, 0, fun fuel _ => ?_⟩
    rw [zero_or_inf y0 x1 fx'.le fy'.le ne (.inr (.inr big)), low]
  have big := not_le.mp big
  by_cases tiny : y.toNat % 2^63 < 0x3bf0000000000000
  · refine ⟨_, tiny_spec (by omega) (by omega) ne' tiny, 0, fun fuel _ => ?_⟩
    have p : parity y = 0#32 := by
      have no {n : ℤ} (e : real64 y = n) : False := by
        have t := tiny_y tiny
        rw [e, ← Int.cast_abs] at t
        have : |n| < 1 := by
          have : ((|n| : ℤ) : ℝ) < 1 := t.trans_lt (by norm_num)
          exact_mod_cast this
        rw [Int.abs_lt_one_iff.mp this, Int.cast_zero] at e
        exact y0 (zero_real.mp e)
      rcases parity_real fy y0 with ⟨p, -⟩ | ⟨-, n, e, -⟩ | ⟨-, n, e, -⟩
      · exact p
      · exact (no e).elim
      · exact (no e).elim
    rw [main_path y0 x0 fx' big ne h, ite_eq_left tiny, sign_even (by rw [p]; decide),
      BitVec.zero_or]
  · obtain ⟨r, hr, N, hN⟩ := core_spec (signWord x y) (a := x &&& 0x7fffffffffffffff#64)
      (by omega) (by omega) ne' (not_lt.mp tiny) big
    refine ⟨r, hr, N, fun fuel hf => ?_⟩
    rw [main_path y0 x0 fx' big ne h, ite_eq_right tiny, hN fuel hf]

/-- `0/0` is the NaN of the model. -/
theorem invalid (fx : finite x) : ddiv (dsub x x) (dsub x x) = 0x7ff8000000000000#64 := by
  have z : (dsub x x).toNat % 2^63 = 0 := by
    obtain ⟨-, e⟩ := dsub_spec fx fx (by rw [sub_self, abs_zero]; positivity)
    rw [sub_self, abs_zero, zero_div, sub_zero] at e
    exact zero_real.mp (abs_nonpos_iff.mp e)
  generalize dsub x x = t at *
  exact Parts.div_self (.inl z)

end Pow

open _root_.AsIf.Math64.Pow _root_.AsIfReal.Math64.Pow LogRound

/-- **`pow` is correctly rounded** for every finite `x > 0` and every finite `y`: the program ends
with the nearest binary64 number to the real power `x^y`, ties to even, also for subnormal results.
It is `+∞` when the power is at or above the midpoint that follows the largest number. -/
theorem pow_correct {x y : W64} (fx : finite x) (fy : finite y) (x0 : 0 < real64 x) :
    ∃ r, Nearest64 (real64 x ^ real64 y) r ∧ ∃ N, ∀ fuel ≥ N, as_if_pow_cr fuel x y = some r := by
  obtain ⟨p, t⟩ := positive fx x0
  by_cases y0 : y.toNat % 2^63 = 0
  · rw [zero_real.mpr y0, rpow_zero]
    exact ⟨_, nearest_one, 0, fun _ _ => zero_right y0⟩
  by_cases x1 : x = 0x3ff0000000000000#64
  · rw [x1, real64_one, one_rpow]
    exact ⟨_, nearest_one, 0, fun _ _ => one_left⟩
  have m : x.toNat ≠ 0x3ff0000000000000 := fun h => x1 (BitVec.eq_of_toNat_eq h)
  obtain ⟨r, hr, N, hN⟩ := body fx fy (by omega) y0 (by omega) (.inl (by omega))
  rw [abs_of_pos x0] at hr
  refine ⟨r, hr, N, fun fuel hf => ?_⟩
  rw [hN fuel hf, sign_plus (by omega), BitVec.zero_or]

/-- **`pow` with a negative `x`** and an integer `y`, both finite: the sign is that of the exact
power, and the magnitude is the nearest one. An odd `y` gives `-0` on underflow and `-∞` on
overflow. -/
theorem pow_negative {x y : W64} {n : ℤ} (fx : finite x) (fy : finite y) (x0 : real64 x < 0)
    (hn : real64 y = n) :
    ∃ r, Rounds64 (real64 x ^ n) r ∧ ∃ N, ∀ fuel ≥ N, as_if_pow_cr fuel x y = some r := by
  have fy' : y.toNat % 2^63 < 0x7ff0000000000000 := fy
  have z : x.toNat % 2^63 ≠ 0 := fun h => by rw [zero_real.mpr h] at x0; exact lt_irrefl _ x0
  have s := (sign_real z).mp x0
  by_cases y0 : y.toNat % 2^63 = 0
  · rw [zero_real.mpr y0] at hn
    have : n = 0 := by exact_mod_cast hn.symm
    rw [this, zpow_zero]
    exact ⟨_, .inl ⟨one_pos, nearest_one⟩, 0, fun _ _ => zero_right y0⟩
  have neg : real64 x = -|real64 x| := by rw [abs_of_neg x0, neg_neg]
  have pos : 0 < |real64 x| := abs_pos.mpr x0.ne
  have x1 : x ≠ 0x3ff0000000000000#64 := by
    intro e; rw [e] at s; exact absurd s (by decide)
  -- The result for each parity, from the magnitude.
  have finish {m : W64} (hm : Nearest64 (|real64 x| ^ n) m) (hp : parity y ≠ 0#32) :
      Rounds64 (real64 x ^ n) (signWord x y ||| m) := by
    have V0 := zpow_pos pos n
    have m1 : m.toNat < 2^63 := lt_of_le_of_lt hm.1 (by decide +kernel)
    rw [neg]
    generalize |real64 x| = a at *
    rcases parity_real fy y0 with ⟨h, -⟩ | ⟨h, k, e, o⟩ | ⟨h, k, e, o⟩
    · exact absurd h hp
    · have : k = n := by rw [hn] at e; exact_mod_cast e.symm
      subst this
      unfold signWord
      rw [and_high, decide_eq_true s, Bool.cond_true, h, beq_self_eq_true, Bool.cond_true,
        (Int.odd_iff.mpr o).neg_zpow]
      refine .inr ⟨by linarith, ?_, ?_⟩
      · rw [or_high m1]; exact Nat.le_add_right _ _
      · rw [or_high m1, neg_neg, show Format.binary64.sign = 2^63 from rfl, Nat.add_sub_cancel_left]
        exact hm
    · have : k = n := by rw [hn] at e; exact_mod_cast e.symm
      subst this
      rw [sign_even (by rw [h]; decide), BitVec.zero_or, (Int.even_iff.mpr o).neg_zpow]
      exact .inl ⟨V0, hm⟩
  have hp : parity y ≠ 0#32 := by
    rcases parity_real fy y0 with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd hn (h n)
    · rw [h]; decide
    · rw [h]; decide
  by_cases m : x.toNat % 2^63 = 0x3ff0000000000000
  · refine ⟨_, finish ?_ hp, 0, fun _ _ => minus_one y0 fy'.le x1 m hp⟩
    rw [← magnitude, (low_eq (k := 0x3ff0000000000000) (by decide)).mpr m]
    rw [show BitVec.ofNat 64 0x3ff0000000000000 = 0x3ff0000000000000#64 from rfl, real64_one,
      one_zpow]
    exact nearest_one
  · obtain ⟨r, hr, N, hN⟩ := body fx fy z y0 m (.inr hp)
    rw [hn, rpow_intCast] at hr
    exact ⟨_, finish hr hp, N, hN⟩

/-- `y` is a finite odd integer. -/
def IsOdd64 (y : W64) : Prop := finite y ∧ ∃ n : ℤ, real64 y = n ∧ n % 2 = 1

open Classical in
/-- **`pow` for all pairs that are not in `pow_correct` or `pow_negative`**, in the order of the
cases:

* `x^0 = 1` and `1^y = 1`, also for a NaN.
* Any other pair with a NaN gives the NaN `0x7ff8000000000000`.
* A finite `x < 0` and a finite `y` that is not an integer give this NaN too.
* `(-1)^y = 1` for an infinite `y`.
* What is left has `x = ±0`, `x = ±∞` or `y = ±∞`. The magnitude is `∞` if `|x| > 1` and `y > 0`,
  or if `|x| < 1` and `y < 0`, and else 0. The result is negative if `x` has a sign bit and `y` is
  an odd integer. -/
theorem pow_special {x y : W64} (fuel : ℕ) (h : ¬ (finite x ∧ finite y ∧
      (0 < real64 x ∨ real64 x < 0 ∧ ∃ n : ℤ, real64 y = n))) :
    as_if_pow_cr fuel x y = some (
      if y.toNat % 2^63 = 0 ∨ x = 0x3ff0000000000000#64 then 0x3ff0000000000000#64
      else if 0x7ff0000000000000 < x.toNat % 2^63 ∨ 0x7ff0000000000000 < y.toNat % 2^63 then
        0x7ff8000000000000#64
      else if finite x ∧ real64 x < 0 ∧ finite y then 0x7ff8000000000000#64
      else if x.toNat % 2^63 = 0x3ff0000000000000 then 0x3ff0000000000000#64
      else (if 2^63 ≤ x.toNat ∧ IsOdd64 y then 0x8000000000000000#64 else 0#64) |||
        (if 0x3ff0000000000000 < x.toNat % 2^63 ↔ y.toNat < 2^63 then 0x7ff0000000000000#64
          else 0#64)) := by
  by_cases c1 : y.toNat % 2^63 = 0 ∨ x = 0x3ff0000000000000#64
  · rw [ite_eq_left c1]
    rcases c1 with c | c
    · exact zero_right c
    · rw [c]; exact one_left
  rw [ite_eq_right c1]
  obtain ⟨y0, x1⟩ := not_or.mp c1
  by_cases c2 : 0x7ff0000000000000 < x.toNat % 2^63 ∨ 0x7ff0000000000000 < y.toNat % 2^63
  · rw [ite_eq_left c2, nan y0 x1 c2]
    exact congrArg some (nan_result c2 0#64).1
  rw [ite_eq_right c2]
  obtain ⟨x2, y2⟩ := not_or.mp c2
  have x2 := not_lt.mp x2
  have y2 := not_lt.mp y2
  by_cases c3 : finite x ∧ real64 x < 0 ∧ finite y
  · rw [ite_eq_left c3]
    obtain ⟨fx, sx, fy⟩ := c3
    have z : x.toNat % 2^63 ≠ 0 := fun h => by rw [zero_real.mpr h] at sx; exact lt_irrefl _ sx
    have hp : parity y = 0#32 := by
      rcases parity_real fy y0 with ⟨p, -⟩ | ⟨-, n, e, -⟩ | ⟨-, n, e, -⟩
      · exact p
      · exact absurd ⟨fx, fy, .inr ⟨sx, n, e⟩⟩ h
      · exact absurd ⟨fx, fy, .inr ⟨sx, n, e⟩⟩ h
    rw [no_power y0 z fx ((sign_real z).mp sx) hp, invalid fx]
  rw [ite_eq_right c3]
  -- An infinite `y` counts as even, and the program finds the odd integers.
  have inf {w : W64} (le : w.toNat % 2^63 ≤ 0x7ff0000000000000) (n : ¬ finite w) :
      w.toNat % 2^63 = 0x7ff0000000000000 := le_antisymm le (not_lt.mp n)
  have odd : (parity y == 1#32) = decide (IsOdd64 y) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    by_cases fy : finite y
    · rcases parity_real fy y0 with ⟨p, no⟩ | ⟨p, n, e, o⟩ | ⟨p, n, e, o⟩
      · refine iff_of_false (by rw [p]; decide) ?_
        rintro ⟨-, n, e, -⟩
        exact no n e
      · exact iff_of_true p ⟨fy, n, e, o⟩
      · refine iff_of_false (by rw [p]; decide) ?_
        rintro ⟨-, k, e', o'⟩
        have : k = n := by rw [e] at e'; exact_mod_cast e'.symm
        omega
    · have := inf y2 fy
      exact iff_of_false (by rw [parity_large (by omega)]; decide) fun q => fy q.1
  by_cases c4 : x.toNat % 2^63 = 0x3ff0000000000000
  · rw [ite_eq_left c4]
    have fx : finite x := by
      have : x.toNat % 2^63 < 0x7ff0000000000000 := by omega
      exact this
    have s : 2^63 ≤ x.toNat := by
      by_contra q
      refine x1 (BitVec.eq_of_toNat_eq ?_)
      rw [show (0x3ff0000000000000#64).toNat = 0x3ff0000000000000 by rfl]; omega
    have fy : ¬ finite y := fun fy => c3 ⟨fx, (sign_real (by omega)).mpr s, fy⟩
    have p := parity_large (y := y) (by have := inf y2 fy; omega)
    rw [minus_one y0 y2 x1 c4 (by rw [p]; decide), sign_even (by rw [p]; decide), BitVec.zero_or]
  rw [ite_eq_right c4]
  have rest : x.toNat % 2^63 = 0 ∨ x.toNat % 2^63 = 0x7ff0000000000000 ∨
      0x43f0000000000000 ≤ y.toNat % 2^63 := by
    by_cases fx : finite x
    · by_cases fy : finite y
      · refine .inl ?_
        by_contra q1
        have n0 : real64 x ≠ 0 := mt zero_real.mp q1
        have n1 : ¬ real64 x < 0 := fun q => c3 ⟨fx, q, fy⟩
        exact h ⟨fx, fy, .inl (lt_of_le_of_ne (not_lt.mp n1) n0.symm)⟩
      · exact .inr (.inr (by have := inf y2 fy; omega))
    · exact .inr (.inl (inf x2 fx))
  rw [zero_or_inf y0 x1 x2 y2 c4 rest]
  have w : signWord x y = if 2^63 ≤ x.toNat ∧ IsOdd64 y then 0x8000000000000000#64 else 0#64 := by
    unfold signWord
    rw [odd, and_high]
    by_cases b : IsOdd64 y
    · rw [decide_eq_true b, Bool.cond_true]
      by_cases a : 2^63 ≤ x.toNat
      · rw [decide_eq_true a, ite_eq_left ⟨a, b⟩, Bool.cond_true]
      · rw [decide_eq_false a, ite_eq_right fun q => a q.1, Bool.cond_false]
    · rw [decide_eq_false b, Bool.cond_false, ite_eq_right fun q => b q.2]
  rw [w]

end AsIfReal.Math64
