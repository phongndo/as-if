import AsIf.Math64.HyperSide
import AsIfReal.Math64.TrigSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
The numbers that `kernels/math64/hyper_side.h` computes are close to `ln 2`, to the remainder of an
argument and to `e^ρ` and `e^-ρ`. The errors are at most `2^21` units of the last place, for every
number `n` of limbs.
-/

namespace AsIfReal.Math64.HyperSeries
open AsIf.Math64 AsIf.Math64.TrigSide AsIf.Math64.HyperSide AsIfReal.Math64.TrigSeries Real

set_option exponentiation.threshold 700

/-! `ln 2` -/

/-- The sum that `twoSum` rounds. -/
noncomputable def twoReal : ℕ → ℕ → ℝ
  | 0, _ => 0
  | m+1, j => twoReal m (j+1)/9 + 1/(2*j+1)

theorem twoSum_near (u m j : ℕ) :
    (twoSum u m j : ℝ) ≤ u * twoReal m j ∧ u * twoReal m j ≤ twoSum u m j + 2.25 := by
  induction m generalizing j with
  | zero => norm_num [twoSum, twoReal]
  | succ m ih =>
    obtain ⟨a1, a2⟩ := div_near u (show 0 < 2*j+1 by omega)
    obtain ⟨b1, b2⟩ := div_near (twoSum u m (j+1)) (show 0 < 9 by omega)
    obtain ⟨c1, c2⟩ := ih (j+1)
    have e : (u:ℝ) * (twoReal m (j+1)/9 + 1/(2*j+1)) = u * twoReal m (j+1)/9 + u/(2*j+1) := by ring
    rw [twoSum, twoReal, e]
    push_cast at a1 a2 b1 b2 ⊢
    constructor <;> linarith

theorem twoReal_sum (m j : ℕ) :
    twoReal m j = ∑ i ∈ Finset.range m, (1:ℝ)/((2*(j+i)+1) * 9^i) := by
  induction m generalizing j with
  | zero => simp [twoReal]
  | succ m ih =>
    rw [Finset.sum_range_succ', twoReal, ih, Finset.sum_div]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      rw [div_div, pow_succ, show (j:ℝ) + (i+1) = j+1+i by ring, mul_assoc]
    · simp

theorem two_series : HasSum (fun i : ℕ => (1:ℝ)/((2*((0:ℕ)+i)+1) * 9^i)) (3/2 * log 2) := by
  have h := (hasSum_log_sub_log_of_abs_lt_one (x := 1/3) (by norm_num [abs_of_pos])).mul_left (3/2)
  have e : log (1 + 1/3) - log (1 - 1/3) = log 2 := by
    rw [← log_div (by norm_num) (by norm_num)]
    norm_num
  rw [e] at h
  convert h using 2 with i
  rw [pow_succ, pow_mul, show ((1:ℝ)/3)^2 = 1/9 by norm_num, one_div_pow]
  push_cast
  field_simp
  ring

theorem twoReal_near (m : ℕ) :
    twoReal m 0 ≤ 3/2 * log 2 ∧ 3/2 * log 2 ≤ twoReal m 0 + 2 * (1/9)^m := by
  have t0 : ∀ i : ℕ, (0:ℝ) ≤ 1/((2*((0:ℕ)+i)+1) * 9^i) := fun i => by positivity
  have p : (0:ℝ) ≤ (1/9)^m := by positivity
  rw [twoReal_sum]
  refine ⟨sum_le_hasSum _ (fun i _ => t0 i) two_series, ?_⟩
  have b := norm_sub_le_of_geometric_bound_of_hasSum (r := 1/9) (C := 1) (by norm_num) (fun i => ?_)
    two_series m
  · rw [Real.norm_eq_abs, abs_le] at b
    norm_num at b ⊢
    linarith [b.1]
  · rw [Real.norm_of_nonneg (t0 i), one_mul, one_div_pow]
    gcongr
    have : (1:ℝ) ≤ 2*((0:ℕ)+i)+1 := by
      have : (0:ℝ) ≤ i := by positivity
      push_cast
      linarith
    nlinarith [show (0:ℝ) < 9^i by positivity]

/-- The series, for any number of limbs. -/
theorem sum_near {n : ℕ} (hn : 0 < n) :
    ((twoSum (one n) (21*n) 0 * 2 / 3 : ℕ) : ℝ) ≤ one n * log 2 ∧
      one n * log 2 ≤ ((twoSum (one n) (21*n) 0 * 2 / 3 : ℕ) : ℝ) + 3 := by
  have o := one_real n
  obtain ⟨a1, a2⟩ := twoSum_near (one n) (21*n) 0
  obtain ⟨b1, b2⟩ := twoReal_near (21*n)
  have c := one_small (b := 9) (k := 21) hn (by norm_num)
  push_cast at c
  have d1 := mul_le_mul_of_nonneg_left b1 o.le
  have d2 := mul_le_mul_of_nonneg_left b2 o.le
  rw [mul_add] at d2
  obtain ⟨e1, e2⟩ := div_near (twoSum (one n) (21*n) 0 * 2) (show 0 < 3 by omega)
  push_cast at e1 e2 ⊢
  constructor <;> linarith

/-- The table holds the first digits of the number that the series gives with 9 limbs. -/
theorem table_check : big ASIF_M64_LN2 * 2^64 ≤ twoSum (one 9) (21*9) 0 * 2 / 3 ∧
    twoSum (one 9) (21*9) 0 * 2 / 3 + 3 ≤ (big ASIF_M64_LN2 + 1) * 2^64 := by decide +kernel

theorem table_near : (big ASIF_M64_LN2 : ℝ) ≤ 2^448 * log 2 ∧
    2^448 * log 2 ≤ (big ASIF_M64_LN2 : ℝ) + 1 := by
  obtain ⟨a, b⟩ := table_check
  obtain ⟨c, d⟩ := sum_near (n := 9) (by norm_num)
  have e : (one 9 : ℝ) = 2^448 * 2^64 := by rw [one, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
  rw [e] at c d
  generalize twoSum (one 9) (21*9) 0 * 2 / 3 = y at *
  generalize big ASIF_M64_LN2 = x at *
  have a : (x:ℝ) * 2^64 ≤ y := by exact_mod_cast a
  have b : (y:ℝ) + 3 ≤ (x + 1) * 2^64 := by exact_mod_cast b
  clear e
  generalize (2:ℝ)^448 = u at *
  rw [mul_right_comm] at c d
  constructor
  · exact le_of_mul_le_mul_right (a.trans c) (by positivity)
  · exact le_of_mul_le_mul_right (d.trans b) (by positivity)

/-- `ln 2` within 3 units. -/
theorem twoNat_near {n : ℕ} (hn : 0 < n) :
    (twoNat n : ℝ) ≤ one n * log 2 ∧ one n * log 2 ≤ twoNat n + 3 := by
  unfold twoNat
  split_ifs with h
  · obtain ⟨a, b⟩ := table_near
    have e : (2:ℝ)^448 = one n * 2^(64*(8-n)) := by
      rw [one]; push_cast; rw [← pow_add]; congr 1; omega
    rw [e] at a b
    obtain ⟨c, d⟩ := div_near (big ASIF_M64_LN2) (Nat.two_pow_pos (64*(8-n)))
    push_cast at c d
    have p : (1:ℝ) ≤ 2^(64*(8-n)) := one_le_pow₀ (by norm_num)
    clear e
    generalize (2:ℝ)^(64*(8-n)) = w at *
    have w0 : 0 < w := by linarith
    have a' : (big ASIF_M64_LN2 : ℝ)/w ≤ one n * log 2 := by
      rw [div_le_iff₀ w0]; linarith
    have b' : (one n : ℝ) * log 2 ≤ (big ASIF_M64_LN2 : ℝ)/w + 1 := by
      rw [← sub_le_iff_le_add, le_div_iff₀ w0]; linarith
    constructor <;> linarith
  · exact sum_near hn

/-! The remainder -/

/-- The multiple of `ln 2`, which does not depend on the number of limbs. -/
theorem splitNat_near {n x : ℕ} :
    (splitNat n x : ℝ) ≤ (x:ℝ)/one n * (5909/4096) ∧
      (x:ℝ)/one n * (5909/4096) < splitNat n x + 1 := by
  have o := one_real n
  obtain ⟨a, b⟩ := div_near (x * 5909) (show 0 < one n * 4096 by have := TrigSide.one_pos n; omega)
  have e : ((x * 5909 : ℕ) : ℝ)/((one n * 4096 : ℕ) : ℝ) = (x:ℝ)/one n * (5909/4096) := by
    push_cast; field_simp
  rw [e] at a b
  rw [splitNat, Nat.div_div_eq_div_mul]
  constructor <;> linarith

/-- The remainder is from 0 to 4/5, and known within 8865 units. -/
theorem split_near {n x : ℕ} (hn : 2 ≤ n) (lt : x < 2048 * one n) :
    twoNat n * splitNat n x ≤ x ∧
    0 ≤ (x:ℝ)/one n - splitNat n x * log 2 ∧ (x:ℝ)/one n - splitNat n x * log 2 ≤ 4/5 ∧
    one n * ((x:ℝ)/one n - splitNat n x * log 2) ≤ ((x - twoNat n * splitNat n x : ℕ) : ℝ) ∧
    ((x - twoNat n * splitNat n x : ℕ) : ℝ) ≤
      one n * ((x:ℝ)/one n - splitNat n x * log 2) + 8865 := by
  have o := one_real n
  obtain ⟨k1, k2⟩ := splitNat_near (n := n) (x := x)
  have kl : (splitNat n x : ℝ) ≤ 2955 := by exact_mod_cast (splitNat_lt lt).le
  obtain ⟨l1, l2⟩ := twoNat_near (n := n) (by omega)
  have X1 : (x:ℝ)/one n ≤ 2048 := by
    rw [div_le_iff₀ o]; exact_mod_cast lt.le
  have X0 : 0 ≤ (x:ℝ)/one n := by positivity
  have e : (one n : ℝ) * ((x:ℝ)/one n) = x := mul_div_cancel₀ _ o.ne'
  have k0 : (0:ℝ) ≤ splitNat n x := by positivity
  have g1 := log_two_gt_d9
  have g2 := log_two_lt_d9
  generalize splitNat n x = k at *
  generalize (x:ℝ)/one n = X at *
  have ρ0 : 0 ≤ X - k * log 2 := by
    have : (k:ℝ) * log 2 ≤ X * (5909/4096) * 0.6931471808 := by gcongr
    linarith
  have ρ1 : X - k * log 2 ≤ 4/5 := by
    have : (X * (5909/4096) - 1) * log 2 ≤ k * log 2 := by gcongr; linarith
    have : X * (5909/4096) * 0.6931471803 ≤ X * (5909/4096) * log 2 := by gcongr
    linarith
  have up : (twoNat n : ℝ) * k ≤ one n * (k * log 2) := by
    calc (twoNat n : ℝ) * k ≤ one n * log 2 * k := by gcongr
      _ = one n * (k * log 2) := by ring
  have low : (one n : ℝ) * (k * log 2) ≤ twoNat n * k + 8865 := by
    calc (one n : ℝ) * (k * log 2) = one n * log 2 * k := by ring
      _ ≤ (twoNat n + 3) * k := by gcongr
      _ ≤ twoNat n * k + 8865 := by linarith
  have le : twoNat n * k ≤ x := by
    have : (twoNat n : ℝ) * k ≤ x := by
      rw [← e]
      have := mul_nonneg o.le ρ0
      linarith
    exact_mod_cast this
  refine ⟨le, ρ0, ρ1, ?_, ?_⟩ <;> rw [Nat.cast_sub le, mul_sub, e] <;> push_cast <;> linarith

/-! The series of the exponential -/

/-- The number that `expSum` rounds. -/
noncomputable def expReal (y : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | m+1, j => 1 + y * expReal y m (j+1) / (j+1)

theorem expReal_mem {y : ℝ} (hy : |y| ≤ 1/256) (m j : ℕ) :
    0 ≤ expReal y m j ∧ expReal y m j ≤ 2 := by
  induction m generalizing j with
  | zero => norm_num [expReal]
  | succ m ih =>
    obtain ⟨a, b⟩ := ih (j+1)
    have j1 : (1:ℝ) ≤ j+1 := by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
    have : |y * expReal y m (j+1) / (j+1)| ≤ 1 := by
      rw [abs_div, abs_mul, abs_of_nonneg a, abs_of_nonneg (by linarith : (0:ℝ) ≤ j+1),
        div_le_iff₀ (by linarith)]
      have : |y| * expReal y m (j+1) ≤ 1/256 * 2 := by gcongr
      linarith
    rw [abs_le] at this
    rw [expReal]
    constructor <;> linarith [this.1, this.2]

/-- The sign of the exponent. -/
def sg (minus : Bool) : ℝ := cond minus (-1) 1

theorem abs_sg (minus : Bool) : |sg minus| = 1 := by cases minus <;> simp [sg]

/-- Each step divides the error of the steps before it by 256 or more. -/
theorem expSum_near {minus : Bool} {u x : ℕ} (hu : 0 < u) (hx : 256*x ≤ u) (m j : ℕ) :
    |(expSum minus u x m j : ℝ) - u * expReal (sg minus * (x/u)) m j| ≤ 2 := by
  have u0 : (0:ℝ) < u := by exact_mod_cast hu
  have X0 : (0:ℝ) ≤ x/u := by positivity
  have X1 : (x:ℝ)/u ≤ 1/256 := by
    rw [div_le_iff₀ u0]
    have : (256:ℝ)*x ≤ u := by exact_mod_cast hx
    linarith
  induction m generalizing j with
  | zero => norm_num [expSum, expReal]
  | succ m ih =>
    have ih := ih (j+1)
    have j1 : (1:ℝ) ≤ j+1 := by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
    obtain ⟨-, le⟩ := expSum_le (minus := minus) hu (by omega : 2*x ≤ u) m j
    rw [expSum, expReal]
    rw [Nat.div_div_eq_div_mul] at le ⊢
    obtain ⟨a1, a2⟩ := div_near (expSum minus u x m (j+1) * x) (show 0 < u*(j+1) by positivity)
    generalize expSum minus u x m (j+1) * x / (u*(j+1)) = p at *
    have e : ((expSum minus u x m (j+1) * x : ℕ) : ℝ)/((u*(j+1) : ℕ) : ℝ) =
        expSum minus u x m (j+1) * ((x:ℝ)/u) / (j+1) := by push_cast; field_simp
    rw [e] at a1 a2
    generalize (expSum minus u x m (j+1) : ℝ) = w at *
    generalize (x:ℝ)/u = X at *
    generalize expReal (sg minus * X) m (j+1) = g at *
    have near : |w * X / (j+1) - u * (X * g) / (j+1)| ≤ 2 * (1/256) := by
      rw [← sub_div, show w * X - u * (X * g) = (w - u*g) * X by ring, abs_div, abs_mul,
        abs_of_nonneg X0, abs_of_nonneg (by linarith : (0:ℝ) ≤ j+1)]
      refine (div_le_self (by positivity) j1).trans ?_
      gcongr
    rw [abs_le] at near ⊢
    have s : (u:ℝ) * (1 + sg minus * X * g / (j+1)) = u + sg minus * (u * (X * g) / (j+1)) := by
      ring
    rw [s]
    cases minus
    · rw [Bool.cond_false, sg, Bool.cond_false, Nat.cast_add]
      constructor <;> linarith [near.1, near.2]
    · rw [Bool.cond_true, sg, Bool.cond_true, Nat.cast_sub le]
      constructor <;> linarith [near.1, near.2]

theorem expReal_sum (y : ℝ) (m j : ℕ) : expReal y m j =
    ∑ i ∈ Finset.range (m+1), y^i * (j.factorial : ℝ)/((j+i).factorial : ℝ) := by
  induction m generalizing j with
  | zero => simp [expReal, Nat.factorial_ne_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ', expReal, ih, add_comm]
    congr 1
    · rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show j + 1 + i = j + (i+1) by ring, Nat.factorial_succ, pow_succ]
      push_cast
      have : (j:ℝ) + 1 ≠ 0 := by positivity
      field_simp
    · simp [Nat.factorial_ne_zero]

theorem factorial_six (n : ℕ) : 2^(16*n) ≤ 2^32 * (6*n).factorial := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | h
    · norm_num [Nat.factorial]
    · have g : 2^16 ≤ (6*n+5+1)*((6*n+4+1)*((6*n+3+1)*((6*n+2+1)*((6*n+1+1)*(6*n+0+1))))) := by
        calc 2^16 ≤ 12*(11*(10*(9*(8*7)))) := by norm_num
          _ ≤ _ := by gcongr <;> omega
      rw [show 6*(n+1) = 6*n+5+1 by ring, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ,
        show 16*(n+1) = 16*n + 16 by ring, pow_add]
      calc 2^(16*n) * 2^16 ≤ 2^32 * (6*n).factorial *
          ((6*n+5+1)*((6*n+4+1)*((6*n+3+1)*((6*n+2+1)*((6*n+1+1)*(6*n+0+1)))))) :=
            Nat.mul_le_mul ih g
        _ = _ := by ring

/-- The terms after the first `6n+1` are less than a unit. -/
theorem exp_rest {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : |y| ≤ 1/256) :
    |one n * expReal y (6*n) 0 - one n * exp y| ≤ 1 := by
  have o := one_real n
  have b := Real.exp_bound (x := y) (by linarith) (n := 6*n+1) (by omega)
  have e : expReal y (6*n) 0 = ∑ m ∈ Finset.range (6*n+1), y^m/(m.factorial : ℝ) := by
    rw [expReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  rw [← e] at b
  rw [← mul_sub, abs_mul, abs_of_pos o, abs_sub_comm]
  have f0 : (0:ℝ) < ((6*n).factorial : ℝ) := by positivity
  have c : |y|^(6*n+1) * (((6*n+1).succ : ℝ)/(((6*n+1).factorial : ℝ) * ((6*n+1 : ℕ) : ℝ))) ≤
      (1/2^(48*n)) * (1/((6*n).factorial : ℝ)) := by
    have p1 : |y|^(6*n+1) ≤ 1/2^(48*n) * (1/256) := by
      calc |y|^(6*n+1) ≤ (1/256)^(6*n+1) := by gcongr
        _ = 1/2^(48*n) * (1/256) := by
          rw [pow_succ, one_div_pow, show (256:ℝ) = 2^8 by norm_num, ← pow_mul,
            show 8*(6*n) = 48*n by ring]
    have p2 : (((6*n+1).succ : ℝ)/(((6*n+1).factorial : ℝ) * ((6*n+1 : ℕ) : ℝ))) ≤
        2 * (1/((6*n).factorial : ℝ)) := by
      have q : (1:ℝ) ≤ ((6*n+1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 6*n+1)
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      generalize ((6*n+1 : ℕ) : ℝ) = N at q ⊢
      rw [div_le_iff₀ (by positivity), show 2 * (1/((6*n).factorial : ℝ)) *
        (N * ((6*n).factorial : ℝ) * N) = 2 * (N * N) by field_simp]
      nlinarith
    calc _ ≤ (1/2^(48*n) * (1/256)) * (2 * (1/((6*n).factorial : ℝ))) := by gcongr
      _ = (1/2^(48*n)) * (1/((6*n).factorial : ℝ)) * (1/128) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (by norm_num)
  refine (mul_le_mul_of_nonneg_left (b.trans c) o.le).trans ?_
  have g : (2:ℝ)^(16*n) ≤ 2^32 * ((6*n).factorial : ℝ) := by exact_mod_cast factorial_six n
  have t : (one n : ℝ) * 2^64 = 2^(16*n) * 2^(48*n) := by
    have := one_top hn
    rw [← pow_add, show 16*n + 48*n = 64*n by ring, mul_comm]
    exact_mod_cast this.symm
  rw [← mul_assoc, mul_one_div, mul_one_div, div_div, div_le_one (by positivity)]
  have w : (0:ℝ) < 2^(48*n) := by positivity
  have : (one n : ℝ) * 2^64 ≤ 2^32 * ((6*n).factorial : ℝ) * 2^(48*n) := by
    rw [t]; gcongr
  have := mul_pos w f0
  linarith

/-- The start of the squares. -/
theorem expStart_near {minus : Bool} {n r : ℕ} (hn : 0 < n) (hr : r ≤ one n) :
    |(expStart minus n r : ℝ) - one n * exp (sg minus * (((r/2^8 : ℕ) : ℝ)/one n))| ≤ 3 := by
  have o := one_real n
  have hx : 256 * (r/2^8) ≤ one n := by omega
  have y : |sg minus * (((r/2^8 : ℕ) : ℝ)/one n)| ≤ 1/256 := by
    rw [abs_mul, abs_sg, one_mul, abs_of_nonneg (by positivity), div_le_iff₀ o]
    have : (256:ℝ) * ((r/2^8 : ℕ) : ℝ) ≤ one n := by exact_mod_cast hx
    linarith
  have a := expSum_near (minus := minus) (TrigSide.one_pos n) hx (6*n) 0
  have b := exp_rest hn y
  rw [expStart]
  rw [abs_le] at a b ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2]

/-! The squares -/

theorem exp_half_le {y : ℝ} (h : y ≤ 1/2) : exp y ≤ 2 := by
  have a : exp y ≤ exp (1/2) := exp_le_exp.mpr h
  have b : exp (1/2) * exp (1/2) = exp 1 := by rw [← exp_add]; norm_num
  have c := exp_one_lt_d9
  have d := exp_pos (1/2 : ℝ)
  nlinarith

/-- A square multiplies the error by at most 5. -/
theorem squares_near {u w : ℕ} {y : ℝ} (hu : 2^64 ≤ u) (hy : |y| ≤ 1/256)
    (h : |(w:ℝ) - u * exp y| ≤ 3) {j : ℕ} (hj : j ≤ 8) :
    |(squares u w j : ℝ) - u * exp (2^j * y)| ≤ 3 * 5^j := by
  have U : (2:ℝ)^64 ≤ u := by exact_mod_cast hu
  have u0 : (0:ℝ) < u := by linarith
  induction j with
  | zero => simpa [squares] using h
  | succ j ih =>
    have ih := ih (by omega)
    have five : (5:ℝ)^j ≤ 5^7 := pow_le_pow_right₀ (by norm_num) (by omega)
    have five' : (1:ℝ) ≤ 5^j := one_le_pow₀ (by norm_num)
    have two : (2:ℝ)^j ≤ 2^7 := pow_le_pow_right₀ (by norm_num) (by omega)
    have small : exp (2^j * y) ≤ 2 := by
      refine exp_half_le ?_
      calc 2^j * y ≤ 2^j * |y| := by gcongr; exact le_abs_self y
        _ ≤ 2^7 * (1/256) := by gcongr
        _ = 1/2 := by norm_num
    have sq : exp (2^(j+1) * y) = exp (2^j * y) * exp (2^j * y) := by
      rw [← exp_add]; congr 1; ring
    have v0 := exp_pos (2^j * y)
    obtain ⟨a1, a2⟩ := div_near (squares u w j * squares u w j) (show 0 < u by omega)
    rw [squares, sq]
    rw [Nat.cast_mul] at a1 a2
    have s0 : (0:ℝ) ≤ squares u w j := by positivity
    generalize (squares u w j : ℝ) = s at *
    generalize exp (2^j * y) = v at *
    have main : |s * s / u - u * (v * v)| ≤ (3 * 5^j) * 4.5 := by
      rw [show s * s / u - u * (v * v) = (s - u*v) * ((s + u*v)/u) by field_simp; ring, abs_mul]
      have : |(s + u*v)/u| ≤ 4.5 := by
        rw [abs_of_nonneg (by positivity), div_le_iff₀ u0]
        rw [abs_le] at ih
        have : (u:ℝ) * v ≤ u * 2 := by gcongr
        linarith [ih.2]
      gcongr
    rw [abs_le] at main ⊢
    rw [pow_succ]
    constructor <;> linarith [main.1, main.2]

theorem abs_exp_sub_le {a b : ℝ} (hb : b ≤ 1) (h : |a - b| ≤ 1) :
    |exp a - exp b| ≤ 6 * |a - b| := by
  have e : exp a - exp b = exp b * (exp (a - b) - 1) := by
    rw [mul_sub, ← exp_add, mul_one]; congr 2; ring
  have c : exp b ≤ 3 := (exp_le_exp.mpr hb).trans (by linarith [exp_one_lt_d9])
  rw [e, abs_mul, abs_of_pos (exp_pos b)]
  calc exp b * |exp (a - b) - 1| ≤ 3 * (2 * |a - b|) := by
        gcongr; exact abs_exp_sub_one_le h
    _ = _ := by ring

/-- `e^ρ` and `e^-ρ` within `2^21` units, for a `ρ` that is known within 8865 units. -/
theorem expNat_near {minus : Bool} {n r : ℕ} {ρ : ℝ} (hn : 2 ≤ n) (hr : r ≤ one n) (ρ0 : 0 ≤ ρ)
    (ρ1 : ρ ≤ 4/5) (lo : one n * ρ ≤ r) (hi : r ≤ one n * ρ + 8865) :
    |(expNat minus n r : ℝ) - one n * exp (sg minus * ρ)| ≤ 2^21 := by
  have o := one_real n
  have big : (2:ℝ)^64 ≤ one n := by exact_mod_cast one_big hn
  have y : |sg minus * (((r/2^8 : ℕ) : ℝ)/one n)| ≤ 1/256 := by
    rw [abs_mul, abs_sg, one_mul, abs_of_nonneg (by positivity), div_le_iff₀ o]
    have : 256 * (r/2^8) ≤ one n := by omega
    have : (256:ℝ) * ((r/2^8 : ℕ) : ℝ) ≤ one n := by exact_mod_cast this
    linarith
  have a := squares_near (one_big hn) y (expStart_near (by omega) hr) (j := 8) le_rfl
  obtain ⟨q1, q2⟩ := div_near r (show 0 < 2^8 by norm_num)
  push_cast at q1 q2
  have d : |2^8 * (sg minus * (((r/2^8 : ℕ) : ℝ)/one n)) - sg minus * ρ| ≤ 9121/(one n : ℝ) := by
    rw [show 2^8 * (sg minus * (((r/2^8 : ℕ) : ℝ)/one n)) - sg minus * ρ =
      sg minus * ((2^8 * ((r/2^8 : ℕ) : ℝ) - one n * ρ)/one n) by field_simp, abs_mul, abs_sg,
      one_mul, abs_div, abs_of_pos o]
    gcongr
    rw [abs_le]
    constructor <;> linarith
  have s : sg minus * ρ ≤ 1 := by
    have := le_abs_self (sg minus * ρ)
    rw [abs_mul, abs_sg, one_mul, abs_of_nonneg ρ0] at this
    linarith
  have l := abs_exp_sub_le s (d.trans (by rw [div_le_one o]; linarith))
  have l := scale_near o (l.trans (mul_le_mul_of_nonneg_left d (by norm_num)))
  rw [show (one n : ℝ) * (6 * (9121/one n)) = 54726 by field_simp; norm_num] at l
  rw [expNat]
  rw [abs_le] at a l ⊢
  constructor <;> linarith [a.1, a.2, l.1, l.2]

theorem squares_fit {n r : ℕ} (hn : 2 ≤ n) (rest : r ≤ one n) :
    (∀ j ≤ 8, squares (one n) (expStart false n r) j ≤ 3 * one n) ∧
      ∀ j ≤ 8, squares (one n) (expStart true n r) j ≤ 2 * one n := by
  have o := one_real n
  have big : (2:ℝ)^64 ≤ one n := by exact_mod_cast one_big hn
  have y (minus : Bool) : |sg minus * (((r/2^8 : ℕ) : ℝ)/one n)| ≤ 1/256 := by
    rw [abs_mul, abs_sg, one_mul, abs_of_nonneg (by positivity), div_le_iff₀ o]
    have : 256 * (r/2^8) ≤ one n := by omega
    have : (256:ℝ) * ((r/2^8 : ℕ) : ℝ) ≤ one n := by exact_mod_cast this
    linarith
  have near (minus : Bool) {j : ℕ} (hj : j ≤ 8) := squares_near (one_big hn) (y minus)
    (expStart_near (by omega) rest) hj
  have five {j : ℕ} (hj : j ≤ 8) : (3:ℝ) * 5^j ≤ 2^21 := by
    have : (5:ℝ)^j ≤ 5^8 := pow_le_pow_right₀ (by norm_num) hj
    linarith
  have X0 : (0:ℝ) ≤ ((r/2^8 : ℕ) : ℝ)/one n := by positivity
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have a := near false hj
    have b := five hj
    have e : exp (2^j * (sg false * (((r/2^8 : ℕ) : ℝ)/one n))) ≤ exp 1 := by
      refine exp_le_exp.mpr ?_
      have h := (abs_le.mp (y false)).2
      have two : (2:ℝ)^j ≤ 2^8 := pow_le_pow_right₀ (by norm_num) hj
      calc 2^j * (sg false * (((r/2^8 : ℕ) : ℝ)/one n)) ≤ 2^8 * (1/256) := by
            gcongr
            simpa [sg] using X0
        _ = 1 := by norm_num
    have e := mul_le_mul_of_nonneg_left (e.trans exp_one_lt_d9.le) o.le
    have : (squares (one n) (expStart false n r) j : ℝ) ≤ ((3 * one n : ℕ) : ℝ) := by
      push_cast
      linarith [(abs_le.mp a).2]
    exact_mod_cast this
  · have a := near true hj
    have b := five hj
    have e : exp (2^j * (sg true * (((r/2^8 : ℕ) : ℝ)/one n))) ≤ 1 := by
      rw [exp_le_one_iff, sg, Bool.cond_true]
      have : (0:ℝ) ≤ 2^j * (((r/2^8 : ℕ) : ℝ)/one n) := by positivity
      linarith
    have e := mul_le_mul_of_nonneg_left e o.le
    have : (squares (one n) (expStart true n r) j : ℝ) ≤ ((2 * one n : ℕ) : ℝ) := by
      push_cast
      linarith [(abs_le.mp a).2]
    exact_mod_cast this

/-- No number leaves the space of `n` limbs. -/
theorem fits {n x : ℕ} (hn : 2 ≤ n) (lt : x < 2048 * one n) : Fits n x := by
  have o := one_real n
  have big : (2:ℝ)^64 ≤ one n := by exact_mod_cast one_big hn
  obtain ⟨le, ρ0, ρ1, lo, hi⟩ := split_near hn lt
  have rest : x - twoNat n * splitNat n x ≤ one n := by
    have := mul_le_mul_of_nonneg_left ρ1 o.le
    have : ((x - twoNat n * splitNat n x : ℕ) : ℝ) ≤ one n := by linarith
    exact_mod_cast this
  obtain ⟨up, down⟩ := squares_fit hn rest
  exact ⟨lt, le, rest, up, down⟩

end AsIfReal.Math64.HyperSeries
