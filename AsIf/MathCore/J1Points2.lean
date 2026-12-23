import AsIf.MathCore.J1Near

namespace AsIf.J1
open MathCore BesselJ
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem ties_ok : ∀ l ∈ tiesJ1, tieOk l = true := by decide +kernel
/-- All but the first: there the exact value lies just below the power of two that is its rounding, see `tie_power` in `real/AsIfReal/J1.lean`. -/
theorem ties_low : lowOk (jLocal 1) (tiesJ1.drop 1) := by unfold lowOk; decide +kernel

end AsIf.J1
