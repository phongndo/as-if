import AsIfReal.Exp2m1Real
import AsIfReal.Exp10
import AsIf.MathCore.Exp10m1Link

/-!
The real side of the checks of `as_if_exp10m1f_cr`: `ln 10` to 101 bits, the Maclaurin polynomial and the
series up to `|X| = 0.29` (`exp2m1f` stops at `1/4`), and the point checks, ranges, patches and lines with
the base `ln 10`.
-/

namespace AsIfReal.Exp10m1
open AsIf AsIf.Hyp AsIf.MathCore AsIf.EFT.Lane AsIf.Grid Real AsIfReal.Expm1
open AsIf.Exp (LN LN2 taylor offset inCell units gapOf precise)
open AsIf.Expm1 (coeffs)
open AsIfReal.Exp2m1 (exp_bent exp_sub_exp psits_real)

set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false

/-! `ln 10`. -/

/-- `rate/2^100` is `ln 10 = 3 ln 2 + ln(5/4)` within `0.3/2^100`. -/
theorem rate_tight : |log 10 - (AsIf.Exp10m1.rate:ℝ)/2^100| ≤ 3/10/2^100 := by
  have h2 := abs_log_sub_add_sum_range_le (show |(1/2:ℝ)| < 1 by rw [abs_of_pos] <;> norm_num) 110
  have h5 := abs_log_sub_add_sum_range_le (show |(1/5:ℝ)| < 1 by rw [abs_of_pos] <;> norm_num) 60
  have split : log 10 = -3*log (1 - 1/2) - log (1 - 1/5) := by
    have a : log ((2:ℝ)^3) = 3*log 2 := by rw [log_pow]; norm_num
    have b : log (1 - 1/2 : ℝ) = -log 2 := by rw [show (1:ℝ) - 1/2 = 2⁻¹ by norm_num, log_inv]
    rw [b, show -3*-log 2 = 3*log (2:ℝ) by ring, ← a, ← log_div (by norm_num) (by norm_num)]
    norm_num
  have sum : |3*(∑ i ∈ Finset.range 110, (1/2:ℚ)^(i+1)/(i+1)) + (∑ i ∈ Finset.range 60, (1/5:ℚ)^(i+1)/(i+1)) -
      2918873375210475425442079017697/2^100| ≤ 2942/10000/2^100 := by decide +kernel
  have sum : |3*(∑ i ∈ Finset.range 110, (1/2:ℝ)^(i+1)/(i+1)) + (∑ i ∈ Finset.range 60, (1/5:ℝ)^(i+1)/(i+1)) -
      (AsIf.Exp10m1.rate:ℝ)/2^100| ≤ 2942/10000/2^100 := by
    have := (Rat.cast_le (K := ℝ)).mpr sum
    simp only [Rat.cast_abs, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_sum, Rat.cast_div, Rat.cast_pow,
      Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat] at this
    unfold AsIf.Exp10m1.rate
    rw [Nat.cast_ofNat]
    exact this
  rw [abs_of_pos (show (0:ℝ) < 1/2 by norm_num)] at h2
  rw [abs_of_pos (show (0:ℝ) < 1/5 by norm_num)] at h5
  have e2 : ((1:ℝ)/2)^(110+1)/(1-1/2) ≤ 1/2^110 := by norm_num
  have e5 : ((1:ℝ)/5)^(60+1)/(1-1/5) ≤ 1/2^110 := by norm_num
  rw [split]
  generalize ∑ i ∈ Finset.range 110, (1/2:ℝ)^(i+1)/(i+1) = a at *
  generalize ∑ i ∈ Finset.range 60, (1/5:ℝ)^(i+1)/(i+1) = b at *
  generalize log (1 - 1/2 : ℝ) = p at *
  generalize log (1 - 1/5 : ℝ) = q at *
  rw [abs_le] at *
  constructor <;> nlinarith [h2.1, h2.2, h5.1, h5.2, sum.1, sum.2]

/-- The multiplier of the patches, `ln 10` in units of `2^-60`. -/
theorem mul_tight : |log 10 - (2654699869899991814:ℝ)/2^60| ≤ 28/100/2^60 := by
  have a := abs_le.mp rate_tight
  have b : |(AsIf.Exp10m1.rate:ℝ)/2^100 - 2654699869899991814/2^60| ≤ 2712/10000/2^60 := by
    unfold AsIf.Exp10m1.rate; rw [Nat.cast_ofNat, abs_le]; constructor <;> norm_num
  have b := abs_le.mp b
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- The pair `ln10_df` of the C code. -/
theorem pair_tight : |(4828871/2^21 - 9000285/2^48 : ℝ) - log 10| ≤ 32/100/2^48 := by
  have a := abs_le.mp rate_tight
  have b : |(4828871/2^21 - 9000285/2^48 : ℝ) - (AsIf.Exp10m1.rate:ℝ)/2^100| ≤ 3112/10000/2^48 := by
    unfold AsIf.Exp10m1.rate; rw [Nat.cast_ofNat, abs_le]; constructor <;> norm_num
  have b := abs_le.mp b
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]

theorem rate_bounds : 23025/10000 ≤ (AsIf.Exp10m1.rate:ℝ)/2^100 ∧ (AsIf.Exp10m1.rate:ℝ)/2^100 ≤ 23026/10000 := by
  unfold AsIf.Exp10m1.rate; rw [Nat.cast_ofNat]; constructor <;> norm_num

/-! The exponential up to `0.29`. -/

theorem exp_29 {X : ℝ} (h : X ≤ 29/100) : exp X ≤ 134/100 := by
  have b := (abs_le.mp (exp_bent (t := 29/100) (by norm_num) (by norm_num)).1).2
  have b' : exp (29/100) ≤ 134/100 := by norm_num at b ⊢; linarith
  exact (exp_le_exp.mpr h).trans b'

/-- `macl_near` up to `|X| = 0.29`. -/
theorem macl_wide {X : ℝ} (h : |X| ≤ 29/100) :
    |macl ⟨1, 0, 0⟩ X 0 inverse/2^100 - exp X| ≤ |X|^3/2^61 := by
  have b := exp_bound (h.trans (by norm_num)) (show 0 < 15 by norm_num)
  have t : |X|^15*((Nat.succ 15 : ℕ)/((Nat.factorial 15 : ℕ)*(15:ℕ)) : ℝ) ≤ |X|^3*(3/2^63) := by
    calc _ = |X|^3*(|X|^12*((Nat.succ 15 : ℕ)/((Nat.factorial 15 : ℕ)*(15:ℕ)) : ℝ)) := by ring
      _ ≤ |X|^3*((29/100)^12*((Nat.succ 15 : ℕ)/((Nat.factorial 15 : ℕ)*(15:ℕ)) : ℝ)) := by gcongr
      _ ≤ _ := by gcongr; norm_num [Nat.factorial]
  have b := abs_le.mp (b.trans t)
  have pw (i : ℕ) (hi : 3 ≤ i) : |X^i| ≤ |X|^3 := by
    rw [abs_pow]; exact pow_le_pow_of_le_one (abs_nonneg _) (h.trans (by norm_num)) hi
  have term {a b : ℝ} (i : ℕ) (hi : 3 ≤ i) (n : |a - b| ≤ 1/2^100) :
      -(1/2^100*|X|^3) ≤ (a - b)*X^i ∧ (a - b)*X^i ≤ 1/2^100*|X|^3 := by
    rw [← abs_le, abs_mul]; gcongr; exact pw i hi
  have t3 := term 3 (by norm_num) (a := 211275100038038233582783867563/2^100) (b := 1/6) (by norm_num [abs_le])
  have t4 := term 4 (by norm_num) (a := 52818775009509558395695966891/2^100) (b := 1/24) (by norm_num [abs_le])
  have t5 := term 5 (by norm_num) (a := 10563755001901911679139193378/2^100) (b := 1/120) (by norm_num [abs_le])
  have t6 := term 6 (by norm_num) (a := 1760625833650318613189865563/2^100) (b := 1/720) (by norm_num [abs_le])
  have t7 := term 7 (by norm_num) (a := 251517976235759801884266509/2^100) (b := 1/5040) (by norm_num [abs_le])
  have t8 := term 8 (by norm_num) (a := 31439747029469975235533314/2^100) (b := 1/40320) (by norm_num [abs_le])
  have t9 := term 9 (by norm_num) (a := 3493305225496663915059257/2^100) (b := 1/362880) (by norm_num [abs_le])
  have t10 := term 10 (by norm_num) (a := 349330522549666391505926/2^100) (b := 1/3628800) (by norm_num [abs_le])
  have t11 := term 11 (by norm_num) (a := 31757320231787853773266/2^100) (b := 1/39916800) (by norm_num [abs_le])
  have t12 := term 12 (by norm_num) (a := 2646443352648987814439/2^100) (b := 1/479001600) (by norm_num [abs_le])
  have t13 := term 13 (by norm_num) (a := 203572565588383678034/2^100) (b := 1/6227020800) (by norm_num [abs_le])
  have t14 := term 14 (by norm_num) (a := 14540897542027405574/2^100) (b := 1/87178291200) (by norm_num [abs_le])
  have e : macl ⟨1, 0, 0⟩ X 0 inverse/2^100 = ∑ m ∈ Finset.range 15, X^m/(m.factorial : ℝ) + (
      (211275100038038233582783867563/2^100 - 1/6)*X^3 +
      (52818775009509558395695966891/2^100 - 1/24)*X^4 +
      (10563755001901911679139193378/2^100 - 1/120)*X^5 +
      (1760625833650318613189865563/2^100 - 1/720)*X^6 +
      (251517976235759801884266509/2^100 - 1/5040)*X^7 +
      (31439747029469975235533314/2^100 - 1/40320)*X^8 +
      (3493305225496663915059257/2^100 - 1/362880)*X^9 +
      (349330522549666391505926/2^100 - 1/3628800)*X^10 +
      (31757320231787853773266/2^100 - 1/39916800)*X^11 +
      (2646443352648987814439/2^100 - 1/479001600)*X^12 +
      (203572565588383678034/2^100 - 1/6227020800)*X^13 +
      (14540897542027405574/2^100 - 1/87178291200)*X^14) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, inverse, macl, Mix.sign,
      Nat.reduceAdd, Nat.reduceMod, Nat.reduceBEq, Bool.cond_true, Bool.cond_false, Nat.zero_mod]
    push_cast; ring
  have n : 12*(1/2^100*|X|^3) ≤ |X|^3*(1/2^64) := by
    have : (12:ℝ)*(1/2^100) ≤ 1/2^64 := by norm_num
    calc _ = |X|^3*(12*(1/2^100)) := by ring
      _ ≤ _ := by gcongr
  have s : |X|^3*(3/2^63) + |X|^3*(1/2^64) ≤ |X|^3/2^61 := by
    rw [show |X|^3/2^61 = |X|^3*(1/2^61) by ring, ← mul_add]; gcongr; norm_num
  rw [e, abs_le]
  constructor <;> linarith [b.1, b.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2, t7.1, t7.2, t8.1, t8.2,
    t9.1, t9.2, t10.1, t10.2, t11.1, t11.2, t12.1, t12.2, t13.1, t13.2, t14.1, t14.2]

/-- `tail_series` up to `|X| = 0.29`. -/
theorem tail_wide {X : ℝ} (h : |X| ≤ 29/100) :
    |X + X*X*poly coeffs X - (exp X - 1)| ≤ X^2*(|X|^9*(2.734/10^8) + 1/2^90) := by
  have b := exp_bound (h.trans (by norm_num)) (show 0 < 11 by norm_num)
  have t : |X|^11*((Nat.succ 11 : ℕ)/((Nat.factorial 11 : ℕ)*(11:ℕ)) : ℝ) ≤ X^2*(|X|^9*(2.734/10^8)) := by
    rw [← sq_abs X]
    calc _ = |X|^2*(|X|^9*((Nat.succ 11 : ℕ)/((Nat.factorial 11 : ℕ)*(11:ℕ)) : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by norm_num [Nat.factorial]) (by positivity))
        (by positivity)
  have b := abs_le.mp (b.trans t)
  have pw (i : ℕ) : |X^i| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (h.trans (by norm_num))
  have X2 : 0 ≤ X^2 := by positivity
  have term {a b : ℝ} (i : ℕ) (n : |a - b| ≤ 1/2^100) :
      -(1/2^100*X^2) ≤ (a - b)*X^i*X^2 ∧ (a - b)*X^i*X^2 ≤ 1/2^100*X^2 := by
    rw [← abs_le, abs_mul, abs_of_nonneg X2, abs_mul]
    calc |a - b| * |X^i| * X^2 ≤ 1/2^100*1*X^2 := by gcongr; exact pw i
      _ = _ := by ring
  have t0 := term 0 (a := 633825300114114700748351602688/2^100) (b := 1/2) (by norm_num [abs_le])
  have t1 := term 1 (a := 211275100038038233582783867563/2^100) (b := 1/6) (by norm_num [abs_le])
  have t2 := term 2 (a := 52818775009509558395695966891/2^100) (b := 1/24) (by norm_num [abs_le])
  have t3 := term 3 (a := 10563755001901911679139193378/2^100) (b := 1/120) (by norm_num [abs_le])
  have t4 := term 4 (a := 1760625833650318613189865563/2^100) (b := 1/720) (by norm_num [abs_le])
  have t5 := term 5 (a := 251517976235759801884266509/2^100) (b := 1/5040) (by norm_num [abs_le])
  have t6 := term 6 (a := 31439747029469975235533314/2^100) (b := 1/40320) (by norm_num [abs_le])
  have t7 := term 7 (a := 3493305225496663915059257/2^100) (b := 1/362880) (by norm_num [abs_le])
  have t8 := term 8 (a := 349330522549666391505926/2^100) (b := 1/3628800) (by norm_num [abs_le])
  have e : X + X*X*poly coeffs X = ∑ m ∈ Finset.range 11, X^m/(m.factorial : ℝ) - 1 + (
      (633825300114114700748351602688/2^100 - 1/2)*X^0*X^2 +
      (211275100038038233582783867563/2^100 - 1/6)*X^1*X^2 +
      (52818775009509558395695966891/2^100 - 1/24)*X^2*X^2 +
      (10563755001901911679139193378/2^100 - 1/120)*X^3*X^2 +
      (1760625833650318613189865563/2^100 - 1/720)*X^4*X^2 +
      (251517976235759801884266509/2^100 - 1/5040)*X^5*X^2 +
      (31439747029469975235533314/2^100 - 1/40320)*X^6*X^2 +
      (3493305225496663915059257/2^100 - 1/362880)*X^7*X^2 +
      (349330522549666391505926/2^100 - 1/3628800)*X^8*X^2) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, coeffs, inverse, List.drop, List.take, poly]
    push_cast; ring
  have n : 9*(1/2^100*X^2) ≤ X^2*(1/2^90) := by
    calc _ = X^2*(9*(1/2^100)) := by ring
      _ ≤ _ := by gcongr; norm_num
  rw [e, abs_le, mul_add]
  constructor <;> linarith [b.1, b.2, t0.1, t0.2, t1.1, t1.2, t2.1, t2.2, t3.1, t3.2, t4.1, t4.2, t5.1, t5.2, t6.1, t6.2, t7.1, t7.2,
    t8.1, t8.2]

/-! Point checks with the base `ln 10`. -/

/-- The exponent `s*ln 10/2^g` against the one of the point checks. -/
theorem scale_of {g : ℕ} {s : ℤ} (g1 : 18 ≤ g) (g2 : g ≤ 60) (hs : s.natAbs ≤ 2^24) :
    |s*log 10/2^g - s*(AsIf.Exp10m1.rate*2^(60-g) : ℕ)/2^160| ≤ 1/2^90 := by
  have r := rate_tight
  have G : (0:ℝ) < 2^g := by positivity
  have e : (s:ℝ)*log 10/2^g - s*(AsIf.Exp10m1.rate*2^(60-g) : ℕ)/2^160 =
      s/2^g*(log 10 - (AsIf.Exp10m1.rate:ℝ)/2^100) := by
    rw [show (2:ℝ)^160 = 2^100*(2^(60-g)*2^g) by rw [← pow_add, ← pow_add]; congr 1; omega]
    push_cast; field_simp
  rw [e, abs_mul]
  have a : |(s:ℝ)/2^g| ≤ 2^24/2^18 := by
    rw [abs_div, abs_of_pos G]
    have : |(s:ℝ)| ≤ 2^24 := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hs
    calc |(s:ℝ)|/2^g ≤ 2^24/2^g := by gcongr
      _ ≤ 2^24/2^18 := div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by norm_num) g1)
  calc _ ≤ 2^24/2^18*(3/10/2^100) := mul_le_mul a r (abs_nonneg _) (by positivity)
    _ ≤ _ := by norm_num

/-- The exponent of an input of the spans is at most 128. -/
theorem small_exponent {g : ℕ} {z : ℤ} (g1 : 18 ≤ g) (hz : z.natAbs ≤ 2^24) (top : g = 18 → z.natAbs ≤ 0x9a209b) :
    |(z:ℝ)*log 10/2^g| ≤ 128 := by
  have l := ln10_bounds
  have G0 : (0:ℝ) < 2^g := by positivity
  have L0 : (0:ℝ) < log 10 := by linarith [l.1]
  rw [abs_div, abs_mul, abs_of_pos G0, abs_of_pos L0, div_le_iff₀ G0]
  rcases Nat.lt_or_ge g 19 with g18 | g19
  · have e : g = 18 := by omega
    have : |(z:ℝ)| ≤ 0x9a209b := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast top e
    rw [e]
    calc |(z:ℝ)| * log 10 ≤ 0x9a209b*2.3026 := mul_le_mul this (by linarith [l.2]) L0.le (by norm_num)
      _ ≤ _ := by norm_num
  · have : |(z:ℝ)| ≤ 2^24 := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hz
    have g' : (2:ℝ)^19 ≤ 2^g := pow_le_pow_right₀ (by norm_num) g19
    calc |(z:ℝ)| * log 10 ≤ 2^24*2.3026 := mul_le_mul this (by linarith [l.2]) L0.le (by norm_num)
      _ ≤ 128*2^19 := by norm_num
      _ ≤ _ := by gcongr

/-- A range whose ends lie in a binade. `X` is `s*ln 10/2^g`. -/
theorem prange_of_ends {m : Mix} {g : ℕ} {lo hi s K : ℤ} (g1 : 18 ≤ g) (g2 : g ≤ 60) (h1 : lo ≤ s) (h2 : s < hi)
    (la : lo.natAbs ≤ 2^24) (lb : (hi-1).natAbs ≤ 2^24) (ta : g = 18 → lo.natAbs ≤ 0x9a209b)
    (tb : g = 18 → (hi-1).natAbs ≤ 0x9a209b)
    (a : Power.sits AsIf.Exp10m1.rate m g lo K = true) (b : Power.sits AsIf.Exp10m1.rate m g (hi-1) K = true)
    (mono : Straight m ((lo:ℝ)*log 10/2^g) (((hi-1 : ℤ) : ℝ)*log 10/2^g)) : -125 ≤ K ∧
      2^K*(1 - 1/2^27) ≤ mixAt m (s*log 10/2^g) ∧ mixAt m (s*log 10/2^g) ≤ 2^K*(2*(1 + 1/2^27) + 1/2^40) := by
  have l := ln10_bounds
  have G0 : (0:ℝ) < 2^g := by positivity
  have L0 : (0:ℝ) < log 10 := by linarith [l.1]
  obtain ⟨hK, a1, a2⟩ := psits_real (small_exponent g1 la ta) (scale_of g1 g2 la) a
  obtain ⟨-, b1, b2⟩ := psits_real (small_exponent g1 lb tb) (scale_of g1 g2 lb) b
  have x1 : (lo:ℝ)*log 10/2^g ≤ s*log 10/2^g := by
    have : (lo:ℝ) ≤ s := by exact_mod_cast h1
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this L0.le) G0.le
  have x2 : (s:ℝ)*log 10/2^g ≤ ((hi-1 : ℤ) : ℝ)*log 10/2^g := by
    have : (s:ℝ) ≤ ((hi-1 : ℤ) : ℝ) := by exact_mod_cast (by omega : s ≤ hi-1)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this L0.le) G0.le
  have n1 : (2:ℝ)^K*(1 - 1/2^27) ≤ 2^K*(1 - 1/2^28) := by gcongr <;> norm_num
  have n2 : (2:ℝ)^K*(2*(1 + 1/2^28)) ≤ 2^K*(2*(1 + 1/2^27) + 1/2^40) := by gcongr 2^K*?_; norm_num
  refine ⟨hK, ?_⟩
  rcases mono with mono | mono
  · have u := mono _ _ le_rfl x1 x2
    have v := mono _ _ x1 x2 le_rfl
    constructor <;> linarith
  · have u := mono _ _ le_rfl x1 x2
    have v := mono _ _ x1 x2 le_rfl
    constructor <;> linarith

set_option exponentiation.threshold 2000 in
/-- **A single input near 0**, checked by the Maclaurin series of `betweenNear`, for `|x| ≤ 1/8`. -/
theorem pnear_of_between {m : Mix} {g : ℕ} {s : ℤ} {y : BitVec 32} (ab : |(m.a:ℝ)| + |(m.b:ℝ)| ≤ 1)
    (g27 : 27 ≤ g) (ok : Power.betweenNear AsIf.Exp10m1.rate m g s y.toNat = true) :
    Nearest (mixAt m (s*log 10/2^g)) y := by
  unfold Power.betweenNear at ok
  extract_lets P d at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨-, sabs⟩, pos⟩, top⟩, lo⟩, hi⟩ := ok
  have l := ln10_bounds
  have r := rate_tight
  have R1 := rate_bounds
  have G : (0:ℝ) < 2^g := by positivity
  have R0 : (0:ℝ) ≤ (AsIf.Exp10m1.rate:ℝ)/2^100 := by positivity
  have sa : |(s:ℝ)| ≤ 2^24 := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast sabs
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (s:ℝ)*((AsIf.Exp10m1.rate:ℝ)/2^100)/2^g := ⟨_, rfl⟩
  have sg : |(s:ℝ)/2^g| ≤ 2^24/2^g := by
    rw [abs_div, abs_of_pos G]; gcongr
  have q : (2:ℝ)^24/2^g ≤ 1/8 := by
    rw [div_le_iff₀ G]
    calc (2:ℝ)^24 = 1/8*2^27 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) g27) (by norm_num)
  have hXY : |Y - s*log 10/2^g| ≤ 1/2^(77+g) := by
    rw [hY, show (s:ℝ)*((AsIf.Exp10m1.rate:ℝ)/2^100)/2^g - s*log 10/2^g =
      s/2^g*((AsIf.Exp10m1.rate:ℝ)/2^100 - log 10) by ring, abs_mul, abs_sub_comm]
    calc _ ≤ 2^24/2^g*(3/10/2^100) := mul_le_mul sg r (abs_nonneg _) (by positivity)
      _ = (3/10/2^76)*(1/2^g) := by ring
      _ ≤ (1/2^77)*(1/2^g) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by rw [pow_add]; ring
  have Yb : |Y| ≤ 23026/10000*(2^24/2^g) := by
    rw [hY, mul_div_right_comm, abs_mul, abs_of_nonneg R0]
    calc |(s:ℝ)/2^g| * ((AsIf.Exp10m1.rate:ℝ)/2^100) ≤ 2^24/2^g*(23026/10000) :=
          mul_le_mul sg R1.2 R0 (by positivity)
      _ = _ := by ring
  have Y29 : |Y| ≤ 29/100 := by
    have := mul_le_mul_of_nonneg_left q (show (0:ℝ) ≤ 23026/10000 by norm_num)
    linarith
  have Xb : |(s:ℝ)*log 10/2^g| ≤ 29/100 := by
    rw [mul_div_right_comm, abs_mul, abs_of_pos (by linarith [l.1] : (0:ℝ) < log 10)]
    calc _ ≤ 1/8*2.3026 := mul_le_mul (sg.trans q) (by linarith [l.2]) (by linarith [l.1]) (by norm_num)
      _ ≤ _ := by norm_num
  -- The value of the series.
  have hY' : Y*2^(g+100) = (((AsIf.Exp10m1.rate:ℤ)*s : ℤ) : ℝ) := by
    rw [hY, pow_add]; push_cast; field_simp
  have ser := series_real (m := m) hY' inverse 0
  have len : inverse.length = 15 := rfl
  rw [len] at ser
  have eP : ((P:ℤ):ℝ) = 2^(1500+14*g)*(macl m Y 0 inverse/2^100) := by
    have ser' : ((P:ℤ):ℝ)*2^(g+100) = 2^((g+100)*15)*macl m Y 0 inverse := ser
    have e1 : (2:ℝ)^((g+100)*15) = 2^(g+100)*2^(1400+14*g) := by rw [← pow_add]; congr 1; ring
    have e2 : (2:ℝ)^(1500+14*g) = 2^(1400+14*g)*2^100 := by rw [← pow_add]; congr 1; ring
    rw [e1] at ser'
    have : ((P:ℤ):ℝ) = 2^(1400+14*g)*macl m Y 0 inverse := by
      apply mul_right_cancel₀ (show (2:ℝ)^(g+100) ≠ 0 by positivity)
      rw [ser']; ring
    rw [this, e2]; field_simp
  have ed : ((d:ℤ):ℝ) = 2^(1500+14*g)*(2^15/2^(3*g) + 1/2^(75+g)) := by
    have : ((d:ℤ):ℝ) = (((2^(1515 + 11*g) + 2^(1425 + 13*g) : ℕ) : ℤ) : ℝ) := rfl
    rw [this]; push_cast
    rw [mul_add, show (2:ℝ)^(1500+14*g)*(2^15/2^(3*g)) = 2^(1515+11*g) by
        rw [mul_div_assoc', div_eq_iff (by positivity), ← pow_add, ← pow_add]; congr 1; ring,
      show (2:ℝ)^(1500+14*g)*(1/2^(75+g)) = 2^(1425+13*g) by
        rw [mul_one_div, div_eq_iff (by positivity), ← pow_add]; congr 1; ring]
  have em (i : ℕ) : ((mid i : ℤ) : ℝ)*(((2^(1350 + 14*g) : ℕ) : ℤ) : ℝ) = 2^(1500+14*g)*cut i := by
    unfold cut; push_cast
    rw [show (2:ℝ)^(1500+14*g) = 2^150*2^(1350+14*g) by rw [← pow_add]; congr 1; ring]
    field_simp
  have lo := (Int.cast_lt (R := ℝ)).mpr lo
  have hi := (Int.cast_lt (R := ℝ)).mpr hi
  rw [Int.cast_add, Int.cast_mul, em, ed, eP] at lo
  rw [Int.cast_add, Int.cast_mul, em, ed, eP] at hi
  have B0 : (0:ℝ) < 2^(1500+14*g) := by positivity
  generalize (2:ℝ)^(1500+14*g) = B at *
  have lo' : cut (y.toNat-1) + (2^15/2^(3*g) + 1/2^(75+g)) < macl m Y 0 inverse/2^100 :=
    lt_of_mul_lt_mul_left (by linarith) B0.le
  have hi' : macl m Y 0 inverse/2^100 + (2^15/2^(3*g) + 1/2^(75+g)) < cut y.toNat :=
    lt_of_mul_lt_mul_left (by linarith) B0.le
  -- The error of the series, and the change of `ln 10`.
  have n1 : |macl m Y 0 inverse/2^100 - mixAt m Y| ≤ |Y|^3/2^61 := by
    rw [macl_split]
    have p := macl_wide Y29
    have q' := macl_wide (X := -Y) (by rw [abs_neg]; exact Y29)
    rw [abs_neg] at q'
    unfold mixAt
    generalize macl ⟨1, 0, 0⟩ Y 0 inverse/2^100 = u at *
    generalize macl ⟨1, 0, 0⟩ (-Y) 0 inverse/2^100 = v at *
    rw [show m.a*u + m.b*v + m.c - (m.a*exp Y + m.b*exp (-Y) + m.c) = m.a*(u - exp Y) + m.b*(v - exp (-Y)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc _ ≤ |(m.a:ℝ)| * (|Y|^3/2^61) + |(m.b:ℝ)| * (|Y|^3/2^61) := by gcongr
      _ = (|(m.a:ℝ)| + |(m.b:ℝ)|)*(|Y|^3/2^61) := by ring
      _ ≤ 1*(|Y|^3/2^61) := by gcongr
      _ = _ := one_mul _
  have d0 : (1:ℝ)/2^(77+g) ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have n2 : |mixAt m Y - mixAt m (s*log 10/2^g)| ≤ 134/100*(2/2^(77+g)) := by
    unfold mixAt
    rw [show m.a*exp Y + m.b*exp (-Y) + m.c - (m.a*exp (s*log 10/2^g) + m.b*exp (-(s*log 10/2^g)) + m.c) =
      m.a*(exp Y - exp (s*log 10/2^g)) + m.b*(exp (-Y) - exp (-(s*log 10/2^g))) by ring]
    have sq : ((1:ℝ)/2^(77+g))^2 ≤ 1/2^(77+g) := by
      rw [sq]; exact mul_le_of_le_one_left (by positivity) d0
    have e1 := exp_sub_exp (exp_29 (le_of_abs_le Xb)) hXY d0
    have e2 := exp_sub_exp (X := -(s*log 10/2^g)) (Y := -Y) (exp_29 (by have := neg_le_abs ((s:ℝ)*log 10/2^g); linarith))
      (by rw [show -Y - -((s:ℝ)*log 10/2^g) = -(Y - s*log 10/2^g) by ring, abs_neg]; exact hXY) d0
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have two : (1:ℝ)/2^(77+g) + (1/2^(77+g))^2 ≤ 2/2^(77+g) := by
      rw [show (2:ℝ)/2^(77+g) = 1/2^(77+g) + 1/2^(77+g) by ring]; linarith
    have f1 : |exp Y - exp (s*log 10/2^g)| ≤ 134/100*(2/2^(77+g)) :=
      e1.trans (mul_le_mul_of_nonneg_left two (by norm_num))
    have f2 : |exp (-Y) - exp (-(s*log 10/2^g))| ≤ 134/100*(2/2^(77+g)) :=
      e2.trans (mul_le_mul_of_nonneg_left two (by norm_num))
    calc _ ≤ |(m.a:ℝ)| * (134/100*(2/2^(77+g))) + |(m.b:ℝ)| * (134/100*(2/2^(77+g))) := by gcongr
      _ = (|(m.a:ℝ)| + |(m.b:ℝ)|)*(134/100*(2/2^(77+g))) := by ring
      _ ≤ 1*(134/100*(2/2^(77+g))) := by gcongr
      _ = _ := one_mul _
  have Y3 : |Y|^3/2^61 ≤ 2^15/2^(3*g) := by
    have h3 : |Y|^3 ≤ (23026/10000*(2^24/2^g))^3 := pow_le_pow_left₀ (abs_nonneg _) Yb 3
    have e : (23026/10000*((2:ℝ)^24/2^g))^3/2^61 = (23026/10000)^3*2^11/2^(3*g) := by
      rw [mul_pow, div_pow ((2:ℝ)^24) ((2:ℝ)^g) 3, ← pow_mul, ← pow_mul]; field_simp; ring
    calc |Y|^3/2^61 ≤ (23026/10000*(2^24/2^g))^3/2^61 := by gcongr
      _ = (23026/10000)^3*2^11/2^(3*g) := e
      _ ≤ _ := by gcongr; norm_num
  have small : 134/100*(2/(2:ℝ)^(77+g)) ≤ 1/2^(75+g) := by
    rw [show (2:ℝ)^(77+g) = 4*2^(75+g) by rw [show 77+g = 2+(75+g) by ring, pow_add]; norm_num]
    have Q0 : (0:ℝ) < 2^(75+g) := by positivity
    generalize (2:ℝ)^(75+g) = Q at *
    rw [show 134/100*(2/(4*Q)) = (67/100)*(1/Q) by field_simp; ring]
    have : 0 < 1/Q := by positivity
    linarith
  have err := abs_le.mp ((abs_sub_le (macl m Y 0 inverse/2^100) (mixAt m Y) (mixAt m (s*log 10/2^g))).trans
    (add_le_add (n1.trans Y3) (n2.trans small)))
  refine nearest_between top pos ?_ ?_ <;> linarith [err.1, err.2]

/-! Patches up to `|X| = 0.29`. -/

/-- `ppatch_nearest` with `macl_wide`: the polynomial uses the exponent `X'' = mul*s/2^h`, the function the
exact exponent `X`. -/
theorem ppatch_wide {r : Power.Patch} {s : ℤ} {X W e2 : ℝ} {y : BitVec 32} (h26 : 26 ≤ r.h)
    (h : |(r.mul:ℝ)*s/2^r.h| ≤ 29/100) (ok : r.sound = true) (swept : r.swept = true) (lo : r.lo ≤ s)
    (hi : s < r.hi) (soft : (s - r.lo).toNat ∉ r.skip) (K0 : -125 ≤ r.K)
    (r1 : 2^r.K*(1 - 1/2^27) ≤ mixAt r.mix X) (r2 : mixAt r.mix X ≤ 2^r.K*(2*(1 + 1/2^27) + 1/2^40))
    (hW : |W - mixAt r.mix X| ≤ e2)
    (room : (|(r.mix.a:ℝ)| + |(r.mix.b:ℝ)|)*(|(r.mul:ℝ)*s/2^r.h|^3/2^61) +
      |mixAt r.mix ((r.mul:ℝ)*s/2^r.h) - mixAt r.mix X| + e2 < r.rel*2^r.K/2^50)
    (small : e2 ≤ 2^r.K/2^28) (N : Nearest W y) : Nearest (mixAt r.mix X) y := by
  generalize hX'' : (r.mul:ℝ)*s/2^r.h = X'' at *
  have G0 : (0:ℝ) < 2^r.h := by positivity
  have hX : X''*2^r.h = ((r.mul*s : ℤ) : ℝ) := by rw [← hX'']; push_cast; field_simp
  have len : inverse.length = 15 := rfl
  have val : ((Poly.eval (r.mix.series r.h 0 inverse) (r.mul*s) : ℤ) : ℝ)/2^(100 + 14*r.h) =
      macl r.mix X'' 0 inverse/2^100 := by
    have h' := series_real (m := r.mix) hX inverse 0
    rw [len, show r.h*15 = 14*r.h + r.h by ring, pow_add] at h'
    have h' : ((Poly.eval (r.mix.series r.h 0 inverse) (r.mul*s) : ℤ) : ℝ) =
        2^(14*r.h)*macl r.mix X'' 0 inverse := by
      apply mul_right_cancel₀ G0.ne'; rw [h']; ring
    rw [h', pow_add]; field_simp
  have near : |((Poly.eval (r.mix.series r.h 0 inverse) (r.mul*s) : ℤ) : ℝ)/2^(100 + 14*r.h) -
      mixAt r.mix X| ≤ (|(r.mix.a:ℝ)| + |(r.mix.b:ℝ)|)*(|X''|^3/2^61) + |mixAt r.mix X'' - mixAt r.mix X| := by
    rw [val]
    have m1 : |macl r.mix X'' 0 inverse/2^100 - mixAt r.mix X''| ≤
        (|(r.mix.a:ℝ)| + |(r.mix.b:ℝ)|)*(|X''|^3/2^61) := by
      rw [macl_split]
      have p := macl_wide h
      have q := macl_wide (X := -X'') (by rwa [abs_neg])
      rw [abs_neg] at q
      unfold mixAt
      generalize macl ⟨1, 0, 0⟩ X'' 0 inverse/2^100 = u at *
      generalize macl ⟨1, 0, 0⟩ (-X'') 0 inverse/2^100 = v at *
      rw [show r.mix.a*u + r.mix.b*v + r.mix.c - (r.mix.a*exp X'' + r.mix.b*exp (-X'') + r.mix.c) =
        r.mix.a*(u - exp X'') + r.mix.b*(v - exp (-X'')) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, add_mul]
      gcongr
    calc _ ≤ |macl r.mix X'' 0 inverse/2^100 - mixAt r.mix X''| + |mixAt r.mix X'' - mixAt r.mix X| :=
          abs_sub_le _ _ _
      _ ≤ _ := by gcongr
  have ht : 0 ≤ 76 + 14*(r.h:ℤ) + r.K := by omega
  have far : ∀ z : ℤ, z % 2 = 1 → (r.rel:ℝ)*2^r.K/2^50 ≤
      |((Poly.eval (r.mix.series r.h 0 inverse) (r.mul*s) : ℤ) : ℝ)/2^(100 + 14*r.h) - z*(2^r.K/2^24)| := by
    intro z hz
    have f := (Nat.cast_le (α := ℝ)).mpr (Power.Patch.clear ok swept lo hi soft hz)
    rw [Nat.cast_natAbs, Int.cast_abs] at f
    have h1 : (2:ℝ)^(76 + 14*(r.h:ℤ) + r.K).toNat = 2^(76 + 14*r.h)*2^r.K := split_power (by push_cast; ring) ht
    have h4 : (((2:ℤ)^(76 + 14*(r.h:ℤ) + r.K).toNat : ℤ) : ℝ) = 2^(76 + 14*r.h)*2^r.K := by
      rw [Int.cast_pow, Int.cast_ofNat, h1]
    have h6 : (2:ℝ)^(50 + 14*(r.h:ℤ) + r.K).toNat = 2^(50 + 14*r.h)*2^r.K :=
      split_power (by push_cast; ring) (by omega)
    have h5 : ((r.rel*2^(50 + 14*(r.h:ℤ) + r.K).toNat : ℕ) : ℝ) = r.rel*2^r.K/2^50*2^(100 + 14*r.h) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h6,
        show (2:ℝ)^(100 + 14*r.h) = 2^50*2^(50 + 14*r.h) by rw [← pow_add]; congr 1; ring]
      field_simp
    rw [Int.cast_sub, Int.cast_mul, h4, h5] at f
    have S : (0:ℝ) < 2^(100 + 14*r.h) := by positivity
    have e (P : ℝ) : P/2^(100 + 14*r.h) - z*(2^r.K/2^24) = (P - z*(2^(76 + 14*r.h)*2^r.K))/2^(100 + 14*r.h) := by
      rw [show 100 + 14*r.h = 24 + (76 + 14*r.h) by ring, pow_add 2 24]; field_simp
    rw [e, abs_div, abs_of_pos S, le_div_iff₀ S]
    exact f
  have key := transfer (j := 0) (D := (r.rel:ℝ)*2^r.K/2^50) (by norm_num) K0 r1 r2 near hW far room small
    (by rwa [pow_zero, div_one])
  rwa [pow_zero, div_one] at key

/-! Lines. -/

/-- `|10^x - 1|*2^g` for `|x| = m/2^g` against the value `a ± a^2/2^(g+1)` of a line. -/
theorem line_value {m g : ℕ} {t F : ℝ} (neg : Bool) (ht : t = m*log 10/2^g) (t1 : t ≤ 1)
    (hF : F = if neg then 1 - exp (-t) else exp t - 1) :
    |F*2^g - ((((AsIf.Exp10m1.rate*m : ℕ) : ℝ))/2^100 +
      (if neg then -1 else 1)*(((((AsIf.Exp10m1.rate*m : ℕ) : ℝ))/2^100)^2/2^(g+1)))| ≤
      2/9*t^3*2^g + m/2^101 + m^2/2^(100+g) := by
  have r := rate_tight
  have l := ln10_bounds
  have R1 := rate_bounds
  have G : (0:ℝ) < 2^g := by positivity
  have M0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have t0 : 0 ≤ t := by rw [ht]; exact div_nonneg (mul_nonneg M0 (by linarith [l.1])) G.le
  have tg : t*2^g = m*log 10 := by rw [ht]; field_simp
  have eq : ((AsIf.Exp10m1.rate*m : ℕ) : ℝ)/2^100 = m*((AsIf.Exp10m1.rate : ℝ)/2^100) := by push_cast; ring
  rw [eq]
  have R0 : (0:ℝ) ≤ (AsIf.Exp10m1.rate : ℝ)/2^100 := by positivity
  generalize (AsIf.Exp10m1.rate : ℝ)/2^100 = R at *
  have d0 : |m*log 10 - m*R| ≤ (m:ℝ)*(3/10/2^100) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg M0]; gcongr
  have d1 : |m*log 10 - m*R| ≤ (m:ℝ)/2^101 := by
    refine d0.trans ?_
    rw [show (m:ℝ)/2^101 = m*(1/2^101) by ring]
    exact mul_le_mul_of_nonneg_left (by norm_num) M0
  have d2 : |(m*log 10)^2 - (m*R)^2| ≤ 2*(m:ℝ)^2/2^100 := by
    have e : (m*log 10)^2 - (m*R)^2 = (m*log 10 - m*R)*(m*log 10 + m*R) := by ring
    rw [e, abs_mul]
    have s1 : |m*log 10 + m*R| ≤ 5*m := by
      rw [abs_of_nonneg (add_nonneg (mul_nonneg M0 (by linarith [l.1])) (mul_nonneg M0 R0))]
      have a1 : (m:ℝ)*log 10 ≤ m*(5/2) := mul_le_mul_of_nonneg_left (by linarith [l.2]) M0
      have a2 : (m:ℝ)*R ≤ m*(5/2) := mul_le_mul_of_nonneg_left (by linarith) M0
      linarith
    calc |m*log 10 - m*R| * |m*log 10 + m*R| ≤ m*(3/10/2^100)*(5*m) := by gcongr
      _ ≤ _ := by
        rw [show (m:ℝ)*(3/10/2^100)*(5*m) = 3/2/2^100*m^2 by ring, show 2*(m:ℝ)^2/2^100 = 2/2^100*m^2 by ring]
        gcongr; norm_num
  obtain ⟨e1, e2⟩ := exp_bent t0 t1
  have G1 : (0:ℝ) < 2^(g+1) := by positivity
  have split (σ : ℝ) (V : ℝ) : V*2^g - (m*R + σ*((m*R)^2/2^(g+1))) =
      (V - (t + σ*(t^2/2)))*2^g + (m*log 10 - m*R) + σ*(((m*log 10)^2 - (m*R)^2)/2^(g+1)) := by
    rw [← tg, pow_succ]; field_simp; ring
  have b3 : |((m*log 10)^2 - (m*R)^2)/2^(g+1)| ≤ (m:ℝ)^2/2^(100+g) := by
    rw [abs_div, abs_of_pos G1, div_le_div_iff₀ G1 (by positivity)]
    have : (2:ℝ)^(100+g) = 2^99*2^(g+1) := by rw [← pow_add]; congr 1; ring
    rw [this]
    calc |(m*log 10)^2 - (m*R)^2| * (2^99*2^(g+1)) ≤ 2*(m:ℝ)^2/2^100*(2^99*2^(g+1)) := by gcongr
      _ = (m:ℝ)^2*2^(g+1) := by field_simp
  have b1 : |(F - (t + (if neg then -1 else 1)*(t^2/2)))*2^g| ≤ 2/9*t^3*2^g := by
    rw [abs_mul, abs_of_pos G]
    gcongr
    cases neg
    · rw [ite_eq_right Bool.false_ne_true] at hF
      rw [ite_eq_right Bool.false_ne_true, hF,
        show exp t - 1 - (t + 1*(t^2/2)) = exp t - 1 - (t + t^2/2) by ring]
      exact e1
    · rw [ite_eq_left rfl] at hF
      rw [ite_eq_left rfl, hF, show 1 - exp (-t) - (t + -1*(t^2/2)) = 1 - exp (-t) - (t - t^2/2) by ring]
      exact e2
  rw [split]
  have sg : |(if neg then (-1:ℝ) else 1)| = 1 := by cases neg <;> simp
  calc _ ≤ |(F - (t + (if neg then -1 else 1)*(t^2/2)))*2^g| + |m*log 10 - m*R| +
        |(if neg then (-1:ℝ) else 1)*(((m*log 10)^2 - (m*R)^2)/2^(g+1))| := abs_add_three _ _ _
    _ ≤ _ := by
      rw [abs_mul _ (((m*log 10)^2 - (m*R)^2)/2^(g+1)), sg, one_mul]
      gcongr

end AsIfReal.Exp10m1
