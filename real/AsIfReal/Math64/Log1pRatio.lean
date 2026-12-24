import AsIfReal.Math64.Expm1Ratio
import AsIfReal.Math64.LogCore
import AsIfReal.Math64.Program
import AsIf.Math64.Source.Log1p

/-!
**`ln(1 + x)/x` next to 0.** `asif_m64_log1p_ratio` is within `2^-66` of it for `|x| ≤ 2^-7`:
`ratio_spec`. The kernel checks the rounding errors against the polynomial with the terms up to
`x^9/10`, and the rest of the series is below `2^-69`.
-/

namespace AsIfReal.Math64.Log1pRatio
open AsIf AsIf.Math64 AsIf.Float64 AsIf.Float64.Program Real

set_option exponentiation.threshold 4000
set_option maxRecDepth 10000

/-- The operations of `asif_m64_log1p_ratio`. Register 0 holds `x`. -/
def program : List Op := [
  .const 0x3fd0000000000000#64, .const 0x3fd5555555555555#64, -- 1, 2: 1/4, 1/3
  .const 0x3fc5555555555555#64, .const 0x3fc999999999999a#64, -- 3, 4: 1/6, 1/5
  .const 0x3fc0000000000000#64, .const 0x3fc2492492492492#64, -- 5, 6: 1/8, 1/7
  .const 0x3fb999999999999a#64, .const 0x3fbc71c71c71c71c#64, -- 7, 8: 1/10, 1/9
  .const 0x3ff0000000000000#64, .const 0x3fe0000000000000#64, -- 9, 10: 1, 1/2
  .neg 1, .neg 3, .neg 5, .neg 7, .mul 0 0, -- 15: s
  .fused 0 11 2, .fused 0 12 4, .fused 0 13 6, .fused 0 14 8, -- 16 to 19: a, b, c, d
  .mul 15 15, .fused 15 19 18, .fused 15 17 16, .fused 20 21 22, -- 23: the tail
  .scale 0 10, .neg 24, .fastTwoSum 9 25, .fused 15 23 27] -- 26, 27: u and 28: the low word

theorem ratio_run (x : W64) : asif_m64_log1p_ratio x =
    ⟨reg (run program [x]) 26, reg (run program [x]) 28⟩ := by
  obtain ⟨R, hR⟩ : ∃ R, run program [x] = R := ⟨_, rfl⟩
  obtain ⟨h, c, old⟩ := trace (n := 1) hR rfl (by decide)
  have h0 : x = reg R 0 := old 0 (by decide)
  rw [hR]
  clear hR old
  subst h0
  simp only [program, Consts, Nat.reduceAdd, and_true] at c
  simp only [program, Steps, Step, width, Nat.reduceAdd, and_true, true_and, c] at h
  simp only [asif_m64_log1p_ratio, asif_m64_ln_tail, h]

/-- `(-1)^n/(n+1)` in units of `2^-320`, for `n ≤ 9`. -/
def coefficients : List Int := [2^320, -(2^320/2), 2^320/3, -(2^320/4), 2^320/5, -(2^320/6),
  2^320/7, -(2^320/8), 2^320/9, -(2^320/10)]

def box : List Range := [(0, 2^313)]

/-- The error, and the size of the low word. -/
def claims : List Claim := [
  (.sub (.add (.var 26) (.var 28)) (.poly coefficients (.var 0)), 0, 2^253 + 2^252 + 2^251),
  (.var 28, 0, 2^305)]

theorem accepts : analyze (2^200) program box claims = true := by decide +kernel

/-- The start of the series of `ln(1 + x)/x`. -/
noncomputable def start : List ℝ := [1, -(1/2), 1/3, -(1/4), 1/5, -(1/6), 1/7, -(1/8), 1/9,
  -(1/10)]

theorem coefficients_near :
    List.Forall₂ (fun (c:ℤ) r => |(c:ℝ)/2^320 - r| ≤ 1/2^320) coefficients start := by
  unfold coefficients start
  repeat' first | exact List.Forall₂.nil | refine List.Forall₂.cons ?_ ?_
  all_goals norm_num [abs_le]

theorem series {x : ℝ} (h : |x| ≤ 1/2^7) :
    |log (1 + x) - x*hornerReal coefficients x| ≤ |x| * (1/2^69) := by
  have a := Expm1Ratio.plain_near (h.trans (by norm_num)) coefficients_near
  have s := LogCore.log_series h
  have e : x - x^2/2 + x^3*LogCore.tail x = x*Expm1Ratio.plain start x := by
    unfold LogCore.tail
    simp only [Expm1Ratio.plain, start]
    ring
  rw [e] at s
  have t : 128/127*|x|^11 ≤ |x| * (1.1/2^70) := by
    calc 128/127*|x|^11 = |x| * (128/127*|x|^10) := by ring
      _ ≤ |x| * (128/127*(1/2^7)^10) := by gcongr
      _ ≤ _ := by gcongr; norm_num
  have b : |x*(Expm1Ratio.plain start x - hornerReal coefficients x)| ≤ |x| * (2/2^320) := by
    rw [abs_mul, abs_sub_comm]; gcongr
  calc |log (1 + x) - x*hornerReal coefficients x| = |(log (1 + x) - x*Expm1Ratio.plain start x) +
        x*(Expm1Ratio.plain start x - hornerReal coefficients x)| := by congr 1; ring
    _ ≤ |x| * (1.1/2^70) + |x| * (2/2^320) :=
        (abs_add_le _ _).trans (add_le_add (s.trans t) b)
    _ = |x| * (1.1/2^70 + 2/2^320) := by ring
    _ ≤ _ := by gcongr; norm_num

/-- **The ratio.** Times `x` it is `ln(1 + x)` up to `2^-66` of `x`. -/
theorem ratio_spec {x : W64} (fx : finite x) (h : |real64 x| ≤ 1/2^7) :
    let r := asif_m64_log1p_ratio x
    finiteDD r ∧ |real64 r.lo| ≤ 1/2^15 ∧
      |real64 x * realDD r - log (1 + real64 x)| ≤ |real64 x| * (1.75/2^67 + 1/2^69) := by
  have inputs : Inputs box [x] := by
    rw [show box = [(0, 2^(320-7))] from rfl]
    exact Inputs.none.small 7 (by norm_num) fx h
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
  refine ⟨⟨f 26, f 28⟩, c2.trans (le_of_eq (by norm_num)), ?_⟩
  have s := series h
  change |_ - hornerReal coefficients (real64 x)| ≤ _ at c1
  unfold realDD
  dsimp only
  generalize hornerReal coefficients (real64 x) = P at *
  generalize real64 (reg R 26) + real64 (reg R 28) = v at *
  have c1 := c1.trans (b := _) (c := 1.75/2^67) (le_of_eq (by norm_num))
  calc |real64 x * v - log (1 + real64 x)| =
      |real64 x * (v - P) - (log (1 + real64 x) - real64 x * P)| := by congr 1; ring
    _ ≤ |real64 x * (v - P)| + |log (1 + real64 x) - real64 x * P| := abs_sub _ _
    _ ≤ |real64 x| * (1.75/2^67) + |real64 x| * (1/2^69) := by rw [abs_mul]; gcongr
    _ = _ := by ring

end AsIfReal.Math64.Log1pRatio
