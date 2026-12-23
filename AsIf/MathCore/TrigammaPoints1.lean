import AsIf.MathCore.TrigammaRuns
import AsIf.MathCore.TrigammaMain

/-!
The listed inputs from `2^-25` to `2^-22` in magnitude.
-/

namespace AsIf.Trigamma

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 4000

/-- The inputs from `2^(b-64)` on, for `b < 39`. -/
def low (neg : Bool) (b : Nat) : Binade := { p38 with neg := neg, b := b }

theorem p39_points : p39.points tinyF = true := by decide +kernel
theorem p40_points : p40.points tinyF = true := by decide +kernel
theorem p41_points : p41.points tinyF = true := by decide +kernel
theorem n39_points : n39.points tinyF = true := by decide +kernel
theorem n40_points : n40.points tinyF = true := by decide +kernel
theorem n41_points : n41.points tinyF = true := by decide +kernel

end AsIf.Trigamma
