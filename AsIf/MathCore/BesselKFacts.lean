import AsIf.MathCore.BesselKStar
import AsIf.MathCore.BesselKWide

/-! Single checks for `K_n x` that the final theorems use. -/

namespace AsIf.BesselK
open Sweep
set_option exponentiation.threshold 20000
set_option maxRecDepth 100000
set_option Elab.async false

noncomputable def startsWellI (n : Nat) (c : Int) : Bool := Cell.moveI (-1) (star n 0) (startsWell c)

theorem star_low0 : startsWellI 0 (-1) = true := by decide +kernel
theorem star_low1 : startsWellI 1 3 = true := by decide +kernel
theorem star_low : startsWell (-1) (move (-1) (star 0 0)) = true ∧ startsWell 3 (move (-1) (star 1 0)) = true := by
  have h0 := star_low0
  have h1 := star_low1
  rw [startsWellI, Cell.moveI_eq] at h0 h1
  exact ⟨h0, h1⟩

theorem small_ok0 : smallOk 0 = true := by decide +kernel
theorem small_ok1 : smallOk 1 = true := by decide +kernel

theorem patterns_ok0 : patternsOk 0 = true := by decide +kernel
theorem patterns_ok1 : patternsOk 1 = true := by decide +kernel

end AsIf.BesselK
