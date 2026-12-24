import AsIfReal.Math64.DoubleDouble
import AsIfReal.Math64.Program
import AsIf.Math64.Source.Expm1Core

/-!
**`(e^x - 1)/x` next to 0.** `asif_m64_expm1_ratio` is within `2^-67` of it for `|x| ≤ 1/16`:
`ratio_spec`. The kernel checks the rounding errors against the polynomial with the terms up to
`x^10/11!`, and the rest of the series is below `2^-72`.
-/

namespace AsIfReal.Math64.Expm1Ratio
open AsIf AsIf.Math64 AsIf.Float64 AsIf.Float64.Program Real

set_option exponentiation.threshold 4000
set_option maxRecDepth 10000

/-- The operations of `asif_m64_expm1_ratio`. Register 0 holds `x`. -/
def program : List Op := [
  .const 0x3f81111111111111#64, .const 0x3fa5555555555555#64, -- 1, 2: 1/5!, 1/4!
  .const 0x3f2a01a01a01a01a#64, .const 0x3f56c16c16c16c17#64, -- 3, 4: 1/7!, 1/6!
  .const 0x3ec71de3a556c734#64, .const 0x3efa01a01a01a01a#64, -- 5, 6: 1/9!, 1/8!
  .const 0x3e5ae64567f544e4#64, .const 0x3e927e4fb7789f5c#64, -- 7, 8: 1/11!, 1/10!
  .const 0x3fc5555555555555#64, .const 0x3c65555555555555#64, -- 9, 10: 1/6
  .const 0x3ff0000000000000#64, .const 0x3fe0000000000000#64, -- 11, 12: 1, 1/2
  .twoProd 0 0, -- 13, 14: s
  .fused 0 1 2, .fused 0 3 4, .fused 0 5 6, .fused 0 7 8, -- 15 to 18: a, b, c, d
  .mul 13 13, .fused 13 18 17, .fused 13 16 15, .fused 19 20 21, -- 22: q
  .twoProd 13 9, .fused 14 9 24, .fused 13 10 25, -- 23, 26: p.hi, l
  .scale 0 12, .fastTwoSum 11 27, .fastTwoSum 28 23, -- 28, 29: u and 30, 31: v
  .mul 0 13, .add 29 26, .add 31 33, .fused 32 22 34] -- 35: the low word

theorem ratio_run (x : W64) : asif_m64_expm1_ratio x =
    ⟨reg (run program [x]) 30, reg (run program [x]) 35⟩ := by
  obtain ⟨R, hR⟩ : ∃ R, run program [x] = R := ⟨_, rfl⟩
  obtain ⟨h, c, old⟩ := trace (n := 1) hR rfl (by decide)
  have h0 : x = reg R 0 := old 0 (by decide)
  rw [hR]
  clear hR old
  subst h0
  simp only [program, Consts, Nat.reduceAdd, and_true] at c
  simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and, c] at h
  simp only [asif_m64_expm1_ratio, h]

/-- `1/(n+1)!` in units of `2^-320`, for `n ≤ 10`. -/
def coefficients : List Int := [2^320, 2^320/2, 2^320/6, 2^320/24, 2^320/120, 2^320/720, 2^320/5040,
  2^320/40320, 2^320/362880, 2^320/3628800, 2^320/39916800]

def box : List Range := [(0, 2^316)]

/-- The error, and the size of the low word. -/
def claims : List Claim := [
  (.sub (.add (.var 30) (.var 35)) (.poly coefficients (.var 0)), 0, 2^253),
  (.var 35, 0, 2^305)]

theorem accepts : analyze (2^200) program box claims = true := by decide +kernel

/-- The checker does not accept half of this error. -/
theorem rejects : analyze (2^200) program box [
    (.sub (.add (.var 30) (.var 35)) (.poly coefficients (.var 0)), 0, 2^252)] = false := by
  decide +kernel

/-! The series. -/

/-- A polynomial with real coefficients. -/
noncomputable def plain : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c::l, x => c + x*plain l x

/-- Coefficients that are cut to multiples of `2^-320`. -/
theorem plain_near {x : ℝ} (h : |x| ≤ 1/2) {l : List ℤ} {m : List ℝ}
    (near : List.Forall₂ (fun (c:ℤ) r => |(c:ℝ)/2^320 - r| ≤ 1/2^320) l m) :
    |hornerReal l x - plain m x| ≤ 2/2^320 := by
  induction near with
  | nil => simp only [hornerReal, plain, sub_zero, abs_zero]; positivity
  | @cons c r l m a _ ih =>
    simp only [hornerReal, plain]
    have : |x*(hornerReal l x - plain m x)| ≤ 1/2*(2/2^320) := by
      rw [abs_mul]; exact mul_le_mul h ih (abs_nonneg _) (by norm_num)
    calc |(c:ℝ)/2^320 + x*hornerReal l x - (r + x*plain m x)| =
        |((c:ℝ)/2^320 - r) + x*(hornerReal l x - plain m x)| := by congr 1; ring
      _ ≤ 1/2^320 + 1/2*(2/2^320) := (abs_add_le _ _).trans (add_le_add a this)
      _ = 2/2^320 := by ring

/-- The start of the series of `(e^x - 1)/x`. -/
noncomputable def start : List ℝ := [1, 1/2, 1/6, 1/24, 1/120, 1/720, 1/5040, 1/40320, 1/362880,
  1/3628800, 1/39916800]

theorem coefficients_near :
    List.Forall₂ (fun (c:ℤ) r => |(c:ℝ)/2^320 - r| ≤ 1/2^320) coefficients start := by
  unfold coefficients start
  repeat' first | exact List.Forall₂.nil | refine List.Forall₂.cons ?_ ?_
  all_goals norm_num [abs_le]

theorem series {x : ℝ} (h : |x| ≤ 1/16) :
    |exp x - 1 - x*hornerReal coefficients x| ≤ |x| * (1/2^72) := by
  have a := plain_near (h.trans (by norm_num)) coefficients_near
  have s := exp_bound (h.trans (by norm_num)) (show 0 < 12 by norm_num)
  have e : ∑ m ∈ Finset.range 12, x^m/(m.factorial : ℝ) = 1 + x*plain start x := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, start, plain]
    push_cast
    ring
  rw [e] at s
  have t : |x|^12*((Nat.succ 12 : ℕ)/((Nat.factorial 12 : ℕ)*(12:ℕ)) : ℝ) ≤ |x| * (0.7/2^72) := by
    calc _ = |x| * (|x|^11*((Nat.succ 12 : ℕ)/((Nat.factorial 12 : ℕ)*(12:ℕ)) : ℝ)) := by ring
      _ ≤ |x| * ((1/16)^11*((Nat.succ 12 : ℕ)/((Nat.factorial 12 : ℕ)*(12:ℕ)) : ℝ)) := by gcongr
      _ ≤ _ := by gcongr; norm_num [Nat.factorial]
  have b : |x*(plain start x - hornerReal coefficients x)| ≤ |x| * (2/2^320) := by
    rw [abs_mul, abs_sub_comm]; gcongr
  calc |exp x - 1 - x*hornerReal coefficients x| =
      |(exp x - (1 + x*plain start x)) + x*(plain start x - hornerReal coefficients x)| := by
        congr 1; ring
    _ ≤ |x| * (0.7/2^72) + |x| * (2/2^320) := (abs_add_le _ _).trans (add_le_add (s.trans t) b)
    _ = |x| * (0.7/2^72 + 2/2^320) := by ring
    _ ≤ _ := by gcongr; norm_num

/-- **The ratio.** Times `x` it is `e^x - 1` up to `2^-67 + 2^-72` of `x`. -/
theorem ratio_spec {x : W64} (fx : finite x) (h : |real64 x| ≤ 1/2^4) :
    let r := asif_m64_expm1_ratio x
    finiteDD r ∧ |real64 r.lo| ≤ 1/2^15 ∧
      |real64 x * realDD r - (exp (real64 x) - 1)| ≤ |real64 x| * (1/2^67 + 1/2^72) := by
  have inputs : Inputs box [x] := by
    rw [show box = [(0, 2^(320-4))] from rfl]
    exact Inputs.none.small 4 (by norm_num) fx h
  have r0 := reg_run program (l := [x]) (i := 0) (by simp)
  obtain ⟨f, c⟩ := analyze_real accepts inputs
  rw [ratio_run]
  generalize run program [x] = R at *
  have c1 := c _ (List.mem_cons_self ..)
  have c2 := c _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  clear c
  dsimp only [exReal] at c1 c2 ⊢
  rw [r0, Int.cast_zero, zero_div, sub_zero] at c1
  rw [Int.cast_zero, zero_div, sub_zero] at c2
  refine ⟨⟨f 30, f 35⟩, c2.trans (le_of_eq (by norm_num)), ?_⟩
  have s := series (h.trans (by norm_num))
  change |_ - hornerReal coefficients (real64 x)| ≤ _ at c1
  unfold realDD
  dsimp only
  generalize hornerReal coefficients (real64 x) = P at *
  generalize real64 (reg R 30) + real64 (reg R 35) = v at *
  have c1 := c1.trans (b := _) (c := 1/2^67) (le_of_eq (by norm_num))
  calc |real64 x * v - (exp (real64 x) - 1)| =
      |real64 x * (v - P) - (exp (real64 x) - 1 - real64 x * P)| := by congr 1; ring
    _ ≤ |real64 x * (v - P)| + |exp (real64 x) - 1 - real64 x * P| := abs_sub _ _
    _ ≤ |real64 x| * (1/2^67) + |real64 x| * (1/2^72) := by rw [abs_mul]; gcongr
    _ = _ := by ring

end AsIfReal.Math64.Expm1Ratio
