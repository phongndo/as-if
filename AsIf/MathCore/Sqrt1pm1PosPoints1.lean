import AsIf.MathCore.Sqrt1pm1Points

/-! Inputs `x > 0` that the sweep skips. -/

namespace AsIf.Sqrt1pm1
open Alg

set_option Elab.async false
set_option maxRecDepth 8000

theorem posPoints0 : pointsOk curvePos fast false false ((runsPos.drop (0*10)).take 10) = true := by
  decide +kernel
theorem posPoints1 : pointsOk curvePos fast false false ((runsPos.drop (1*10)).take 10) = true := by
  decide +kernel
theorem posPoints2 : pointsOk curvePos fast false false ((runsPos.drop (2*10)).take 10) = true := by
  decide +kernel
theorem posPoints3 : pointsOk curvePos fast false false ((runsPos.drop (3*10)).take 10) = true := by
  decide +kernel
theorem posPoints4 : pointsOk curvePos fast false false ((runsPos.drop (4*10)).take 10) = true := by
  decide +kernel
theorem posPoints5 : pointsOk curvePos fast false false ((runsPos.drop (5*10)).take 10) = true := by
  decide +kernel
theorem posPoints6 : pointsOk curvePos fast false false ((runsPos.drop (6*10)).take 10) = true := by
  decide +kernel
theorem posPoints7 : pointsOk curvePos fast false false ((runsPos.drop (7*10)).take 10) = true := by
  decide +kernel
theorem posPoints8 : pointsOk curvePos fast false false ((runsPos.drop (8*10)).take 10) = true := by
  decide +kernel
theorem posPoints9 : pointsOk curvePos fast false false ((runsPos.drop (9*10)).take 10) = true := by
  decide +kernel

end AsIf.Sqrt1pm1
