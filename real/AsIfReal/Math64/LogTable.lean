import AsIf.Math64.Source.LogCore
import AsIfReal.Math64.Near
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
The constants of `kernels/math64/log_core.h`: each row of the table holds a short number `c` and
`-log c` to 95 bits, `log 2` and its inverse are pairs of words, and the polynomial is the start of
the series of `log (1+r)`.
-/

namespace AsIfReal.Math64.LogCore
open AsIf AsIf.Grid AsIf.Math64 AsIf.Float64 Real

set_option exponentiation.threshold 2200
set_option maxRecDepth 10000

/-- The word in column `j` of row `i`. -/
def cell (i j : ℕ) : W64 := (ASIF_M64_LN_CELLS.getD i default).getD j default

/-- `256*c` in row `i`. -/
def num (i : ℕ) : ℕ := (val (cell i 0) * 256 / 2^1074).toNat

/-- `1` for the rows with `m < 1`. -/
def low (i : ℕ) : ℕ := (i + 80) / 128

/-! Logarithms of fractions. -/

/-- The first `n` terms of the series of `log a - log b`. -/
def atanhSum (a b n : ℕ) : ℚ :=
  2*∑ k ∈ Finset.range n, (((a:ℚ) - b)/(a + b))^(2*k+1)/(2*k+1)

theorem atanhSum_near {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) :
    |log (a/b) - (atanhSum a b n : ℚ)| ≤
      2*(|((a:ℝ) - b)/(a + b)|^(2*n+1)/(1 - (((a:ℝ) - b)/(a + b))^2)) := by
  have a0 : (0:ℝ) < a := by exact_mod_cast ha
  have b0 : (0:ℝ) < b := by exact_mod_cast hb
  have s : (0:ℝ) < a + b := by positivity
  have x1 : |((a:ℝ) - b)/(a + b)| < 1 := by
    rw [abs_div, abs_of_pos s, div_lt_one s, abs_lt]; constructor <;> linarith
  have h := sum_range_sub_log_div_le x1 n
  have e : (1 + ((a:ℝ) - b)/(a + b))/(1 - ((a:ℝ) - b)/(a + b)) = a/b := by
    rw [show 1 + ((a:ℝ) - b)/(a + b) = 2*a/(a + b) by field_simp; ring,
      show 1 - ((a:ℝ) - b)/(a + b) = 2*b/(a + b) by field_simp; ring,
      div_div_div_cancel_right₀ s.ne', mul_div_mul_left _ _ two_ne_zero]
  rw [e] at h
  have c : ((atanhSum a b n : ℚ) : ℝ) =
      2*∑ k ∈ Finset.range n, (((a:ℝ) - b)/(a + b))^(2*k+1)/(2*k+1) := by
    unfold atanhSum; push_cast; rfl
  rw [c, show ∀ S : ℝ, log (a/b) - 2*S = 2*(1/2*log (a/b) - S) by intro S; ring, abs_mul, abs_two]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- `log 2`, in units of `2^-120`. -/
def ln2 : ℕ := 921350637599661305226344307672478455

theorem ln2_near : |log 2 - (ln2 : ℝ)/2^120| ≤ 1/2^118 := by
  have h := atanhSum_near (a := 2) (b := 1) (n := 38) (by norm_num) (by norm_num)
  have s : |atanhSum 2 1 38 - (ln2:ℚ)/2^120| ≤ 1/2^119 := by decide +kernel
  have s := (Rat.cast_le (K := ℝ)).mpr s
  push_cast at s h
  rw [div_one] at h
  have t : 2*(|((2:ℝ) - 1)/(2 + 1)|^(2*38+1)/(1 - (((2:ℝ) - 1)/(2 + 1))^2)) ≤ 1/2^120 := by
    rw [abs_of_nonneg (by norm_num)]; norm_num
  have h := h.trans t
  generalize ((atanhSum 2 1 38 : ℚ) : ℝ) = S at *
  rw [abs_le] at *
  constructor <;> linarith [h.1, h.2, s.1, s.2]

/-- The two words that stand for `log 2`. -/
def twoHi : W64 := 0x3fe62e42fefa3800#64
def twoLo : W64 := 0x3d2ef35793c76730#64

/-- Rows: the words are finite, `c` is a multiple of `2^-8` or `2^-7`, `hi` is a multiple of
`2^-42`, `hi + lo` is `-log c`, the ends of the cell give a small `r`, and `hi` is not less than
`r`. -/
theorem rows : ∀ i < 128, (finite (cell i 0) ∧ finite (cell i 1) ∧ finite (cell i 2)) ∧
    (val (cell i 0) * 256 = num i * 2^1074 ∧ (low i = 0 ∨ num i % 2 = 0)) ∧
    (val (cell i 1) % 2^1032 = 0 ∧ |val (cell i 1)| ≤ 2^1073 ∧ |val (cell i 2)| ≤ 2^1031) ∧
    |(num i : ℤ) * (128 + i) - 2^(15 + low i)| ≤ 2^(8 + low i) ∧
    |(num i : ℤ) * (129 + i) - 2^(15 + low i)| ≤ 2^(8 + low i) ∧
    ((num i = 256 ∧ cell i 1 = 0#64 ∧ cell i 2 = 0#64) ∨ (num i ≠ 256 ∧ 1 ≤ i ∧ i ≤ 125 ∧
      |(num i : ℤ) * (128 + i) - 2^(15 + low i)| * 2^1074 ≤ |val (cell i 1)| * 2^(15 + low i) ∧
      |(num i : ℤ) * (129 + i) - 2^(15 + low i)| * 2^1074 ≤ |val (cell i 1)| * 2^(15 + low i))) ∧
    180 ≤ num i ∧ num i ≤ 380 := by
  unfold finite
  decide +kernel

theorem logs : ∀ i < 128, |atanhSum (num i) 256 22 * 2^1074 + (val (cell i 1) + val
    (cell i 2) : ℤ)| ≤
    2^977 := by
  decide +kernel

/-- `hi + lo` is `-log c` in every row. -/
theorem row_log {i : ℕ} (hi : i < 128) :
    |real64 (cell i 1) + real64 (cell i 2) + log ((num i : ℝ)/256)| ≤ 1/2^96 := by
  have l := (Rat.cast_le (K := ℝ)).mpr (logs i hi)
  obtain ⟨-, -, -, -, -, -, n1, n2⟩ := rows i hi
  have s := atanhSum_near (a := num i) (b := 256) (n := 22) (by omega) (by norm_num)
  rw [Rat.cast_abs, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_pow, Rat.cast_ofNat,
    Rat.cast_intCast, Int.cast_add] at l
  have p : (0:ℝ) < 2^1074 := two_pow_pos _
  have e : (2:ℝ)^977 = 1/2^97 * 2^1074 := by
    rw [show 1074 = 97 + 977 from rfl, pow_add (2:ℝ) 97 977]; field_simp
  rw [e] at l
  unfold real64
  generalize (2:ℝ)^1074 = D at *
  have l : |((atanhSum (num i) 256 22 : ℚ) : ℝ) + ((val (cell i 1) : ℝ)/D + (val
      (cell i 2) : ℝ)/D)| ≤
      1/2^97 := by
    rw [show ((atanhSum (num i) 256 22 : ℚ) : ℝ) + ((val (cell i 1) : ℝ)/D + (val
        (cell i 2) : ℝ)/D) =
      (((atanhSum (num i) 256 22 : ℚ) : ℝ)*D + ((val (cell i 1) : ℝ) + (val (cell i 2) : ℝ)))/D by
        field_simp, abs_div, abs_of_pos p, div_le_iff₀ p]
    exact l
  have t : 2*(|((num i : ℝ) - 256)/(num i + 256)|^(2*22+1)/(1 -
      (((num i : ℝ) - 256)/(num i + 256))^2)) ≤
      1/2^98 := by
    have n1 : (180:ℝ) ≤ num i := by exact_mod_cast n1
    have n2 : (num i : ℝ) ≤ 380 := by exact_mod_cast n2
    have hx : |((num i : ℝ) - 256)/(num i + 256)| ≤ 1/5 := by
      rw [abs_div, abs_of_pos (show (0:ℝ) < num i + 256 by linarith), div_le_iff₀ (by linarith),
          abs_le]
      constructor <;> linarith
    generalize ((num i : ℝ) - 256)/(num i + 256) = x at *
    have x2 : x^2 ≤ 1/25 := by
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg x) hx 2).trans (by norm_num)
    calc _ ≤ 2*((1/5:ℝ)^(2*22+1)/(1 - 1/25)) := by gcongr
      _ ≤ _ := by norm_num
  push_cast at s
  have s := s.trans t
  generalize ((atanhSum (num i) 256 22 : ℚ) : ℝ) = S at *
  rw [abs_le] at *
  constructor <;> linarith [s.1, s.2, l.1, l.2]

/-! The series. -/

/-- The polynomial of `asif_m64_ln_tail`. -/
noncomputable def tail (r : ℝ) : ℝ :=
  1/3 - r/4 + r^2/5 - r^3/6 + r^4/7 - r^5/8 + r^6/9 - r^7/10

theorem log_series {r : ℝ} (h : |r| ≤ 1/2^7) :
    |log (1+r) - (r - r^2/2 + r^3*tail r)| ≤ 128/127*|r|^11 := by
  have s := abs_log_sub_add_sum_range_le (show |-r| < 1 by
    rw [abs_neg]; exact h.trans_lt (by norm_num)) 10
  rw [abs_neg, sub_neg_eq_add] at s
  have e : ∑ i ∈ Finset.range 10, (-r)^(i+1)/((i:ℝ)+1) = -(r - r^2/2 + r^3*tail r) := by
    unfold tail
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring
  rw [e] at s
  rw [show log (1+r) - (r - r^2/2 + r^3*tail r) = -(r - r^2/2 + r^3*tail r) + log (1+r) by ring]
  refine s.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have p : 0 ≤ |r|^11 := by positivity
  nlinarith

end AsIfReal.Math64.LogCore
