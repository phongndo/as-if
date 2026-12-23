import AsIfReal.Pi
import AsIf.MathCore.TrigConst

/-!
`π` to 320 bits, for the reduction of binary32 arguments up to `2^128`.
-/

namespace AsIfReal.Trig
open AsIfReal Real

set_option maxRecDepth 10000
set_option exponentiation.threshold 2000

/-- `π` to 330 bits. -/
def piT : ℚ := (AsIf.Trig.pi330 : ℚ)/2^330

/-- The sine changes its sign between these numbers. -/
theorem sine_signs : (1:ℚ)/2^330 < ∑ i ∈ Finset.range 110, coeff false i*(piT - 1/2^320)^i ∧
    ∑ i ∈ Finset.range 110, coeff false i*(piT + 1/2^320)^i < -(1/2^330) := by decide +kernel

theorem sine_at {x : ℚ} (h0 : 0 ≤ x) (h4 : x ≤ 4) :
    |Real.sin (x:ℝ) - ((∑ i ∈ Finset.range 110, coeff false i*x^i : ℚ) : ℝ)| < 1/2^330 := by
  have a : |(x:ℝ)| ≤ 4 := by
    rw [abs_of_nonneg (by exact_mod_cast h0)]; exact_mod_cast h4
  have b := trig_near false (x := (x:ℝ)) (n := 110) (by
    rw [div_le_iff₀ (by norm_num)]; exact a.trans (by norm_num))
  rw [series_cast] at b
  refine lt_of_le_of_lt b ?_
  calc |(x:ℝ)|^110/((Nat.factorial 110 : ℕ) : ℝ)*2 ≤ 4^110/((Nat.factorial 110 : ℕ) : ℝ)*2 := by
        gcongr
    _ < _ := by norm_num [Nat.factorial]

/-- **`π` to 320 bits.** -/
theorem pi_near : |π - (piT : ℝ)| ≤ 1/2^320 := by
  have lo0 : (3:ℚ) ≤ piT - 1/2^320 ∧ piT + 1/2^320 ≤ 4 := by decide +kernel
  have e0 : (0:ℚ) ≤ 1/2^320 := by positivity
  have a := sine_at (x := piT - 1/2^320) (by linarith [lo0.1]) (by linarith [lo0.2])
  have b := sine_at (x := piT + 1/2^320) (by linarith [lo0.1]) lo0.2
  have s1 : (1:ℝ)/2^330 < ((∑ i ∈ Finset.range 110, coeff false i*(piT - 1/2^320)^i : ℚ) : ℝ) := by
    have := (Rat.cast_lt (K := ℝ)).mpr sine_signs.1
    push_cast at this ⊢; exact this
  have s2 : ((∑ i ∈ Finset.range 110, coeff false i*(piT + 1/2^320)^i : ℚ) : ℝ) < -(1/2^330) := by
    have := (Rat.cast_lt (K := ℝ)).mpr sine_signs.2
    push_cast at this ⊢; exact this
  generalize ((∑ i ∈ Finset.range 110, coeff false i*(piT - 1/2^320)^i : ℚ) : ℝ) = A at *
  generalize ((∑ i ∈ Finset.range 110, coeff false i*(piT + 1/2^320)^i : ℚ) : ℝ) = B at *
  have p3 : (3:ℝ) ≤ (piT - 1/2^320 : ℚ) := by exact_mod_cast lo0.1
  have p4 : ((piT + 1/2^320 : ℚ) : ℝ) ≤ 4 := by exact_mod_cast lo0.2
  have pos : 0 < Real.sin ((piT - 1/2^320 : ℚ) : ℝ) := by linarith [(abs_lt.mp a).1]
  have neg : Real.sin ((piT + 1/2^320 : ℚ) : ℝ) < 0 := by linarith [(abs_lt.mp b).2]
  have l : ((piT - 1/2^320 : ℚ) : ℝ) < π := by
    by_contra c
    have c := not_lt.mp c
    have w : ((piT - 1/2^320 : ℚ) : ℝ) ≤ 4 := by
      refine le_trans ?_ p4
      push_cast
      have : (0:ℝ) ≤ 1/2^320 := by positivity
      linarith
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := ((piT - 1/2^320 : ℚ) : ℝ) - π) (by linarith)
      (by linarith [pi_gt_three])
    rw [Real.sin_sub_pi] at this
    linarith
  have r : π < ((piT + 1/2^320 : ℚ) : ℝ) := by
    by_contra c
    have c := not_lt.mp c
    have w : (0:ℝ) ≤ ((piT + 1/2^320 : ℚ) : ℝ) := by
      push_cast at p3 ⊢
      have : (0:ℝ) ≤ 1/2^320 := by positivity
      linarith
    have := Real.sin_nonneg_of_nonneg_of_le_pi w c
    linarith
  push_cast at l r
  rw [abs_le]
  constructor <;> linarith

end AsIfReal.Trig
