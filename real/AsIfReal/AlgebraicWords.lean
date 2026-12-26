import AsIfReal.AlgebraicSide
import AsIfReal.AlgebraicCuts
import AsIfReal.HypotTie

/-!
# Exact ties on the binary32 grid

Among the regular inputs of the six algebraic tests, and at every binary32
output cut, only the two signed inputs to hypot1f reach equality.
-/

namespace AsIfReal.AlgebraicSide

set_option maxRecDepth 10000
set_option exponentiation.threshold 600

open AsIf AsIf.MathCore AsIf.EFT.Lane AsIf.Grid
open AlgebraicCuts

private theorem scale_input (x : BitVec 32) :
    (mag x : ℝ) = |real x| * 2^149 := by
  unfold real mag
  rw [abs_div, ← Int.cast_abs, Int.abs_eq_natAbs, abs_of_pos (by positivity),
    (val_code x).1, Int.cast_natCast, div_mul_cancel₀ _ (by positivity)]
  rfl

theorem tie_iff {x : BitVec 32} (fin : finite x) {op : Op}
    {v : ℝ} (eq : Equation op |real x| v) {i : ℕ} (hi : i < 0x7f800000) :
    v = cut i ↔
      op = .hypot ∧ x.toNat % 2^31 = 0x44ffffff ∧ i = 0x45000000 := by
  obtain ⟨ha, hv, h⟩ := eq
  have m := scale_input x
  have pos : 0 < mag x := by
    have : 0 < (mag x : ℝ) := by rw [m]; positivity
    exact_mod_cast this
  have b : (mid i : ℝ) = cut i * 2^150 := by
    rw [cut, div_mul_cancel₀ _ (by positivity)]
  by_cases is : op = .hypot
  · subst op
    change v^2 = 1 + |real x|^2 at h
    rw [sq_abs] at h
    have r : v = √(1+(real x)^2) := (Real.sqrt_eq_iff_eq_sq
      (by positivity) hv).mpr h.symm |>.symm
    rw [r, eq_comm, HypotTie.binary32_word fin hi, and_iff_right rfl]
  rw [iff_false_intro (show ¬ (op = .hypot ∧ x.toNat % 2^31 = 0x44ffffff ∧
      i = 0x45000000) from fun H => is H.1), iff_false]
  intro atCut
  subst v
  cases op <;> dsimp at h
  · apply softsign fin pos i
    apply Nat.cast_injective (R := ℝ)
    push_cast
    rw [m, b]
    linarith only [h]
  · apply rcbrt fin i
    apply Nat.cast_injective (R := ℝ)
    push_cast
    rw [m, b]
    linarith only [h]
  · apply rsqrt_add fin i
    apply Nat.cast_injective (R := ℝ)
    push_cast
    rw [m, b]
    linarith only [h]
  · have le : mag x ≤ 2^149 := by
      have : (mag x : ℝ) ≤ (2:ℝ)^149 := by rw [m]; nlinarith [h.1]
      exact_mod_cast this
    apply rsqrt_sub x i
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_mul, Nat.cast_sub le]
    push_cast
    rw [m, b]
    linarith only [h.2]
  · apply increment fin pos i
    apply Nat.cast_injective (R := ℝ)
    push_cast
    rw [m, b]
    linarith only [h]
  · apply decrement fin pos i
    apply Nat.cast_injective (R := ℝ)
    push_cast
    rw [m, b]
    linarith only [h.2]
  · exact is rfl
  · have le : mag x ^ 2 ≤ 2^298 := by
      have : (mag x : ℝ)^2 ≤ (2:ℝ)^298 := by rw [m]; nlinarith [h.1]
      exact_mod_cast this
    apply lorentz x i
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_mul, Nat.cast_sub le]
    push_cast
    rw [m, b]
    linarith only [h.2]

end AsIfReal.AlgebraicSide
