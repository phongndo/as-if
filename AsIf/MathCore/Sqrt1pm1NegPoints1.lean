import AsIf.MathCore.Sqrt1pm1Points

/-! Inputs `x < 0` that the sweep skips. -/

namespace AsIf.Sqrt1pm1
open Alg

set_option Elab.async false
set_option maxRecDepth 8000

theorem negPoints0 : pointsOk curveNeg fast true true ((runsNeg.drop (0*24)).take 24) = true := by
  decide +kernel
theorem negPoints1 : pointsOk curveNeg fast true true ((runsNeg.drop (1*24)).take 24) = true := by
  decide +kernel
theorem negPoints2 : pointsOk curveNeg fast true true ((runsNeg.drop (2*24)).take 24) = true := by
  decide +kernel

end AsIf.Sqrt1pm1
