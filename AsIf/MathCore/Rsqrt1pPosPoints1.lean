import AsIf.MathCore.Rsqrt1pPoints

/-! Inputs `x > 0` that the sweep skips. -/

namespace AsIf.Rsqrt1p
open Alg

set_option Elab.async false
set_option maxRecDepth 8000

theorem posPoints0 : pointsOk curvePos fast false false ((runsPos.drop (0*5)).take 5) = true := by
  decide +kernel
theorem posPoints1 : pointsOk curvePos fast false false ((runsPos.drop (1*5)).take 5) = true := by
  decide +kernel
theorem posPoints2 : pointsOk curvePos fast false false ((runsPos.drop (2*5)).take 5) = true := by
  decide +kernel
theorem posPoints3 : pointsOk curvePos fast false false ((runsPos.drop (3*5)).take 5) = true := by
  decide +kernel
theorem posPoints4 : pointsOk curvePos fast false false ((runsPos.drop (4*5)).take 5) = true := by
  decide +kernel
theorem posPoints5 : pointsOk curvePos fast false false ((runsPos.drop (5*5)).take 5) = true := by
  decide +kernel
theorem posPoints6 : pointsOk curvePos fast false false ((runsPos.drop (6*5)).take 5) = true := by
  decide +kernel
theorem posPoints7 : pointsOk curvePos fast false false ((runsPos.drop (7*5)).take 5) = true := by
  decide +kernel
theorem posPoints8 : pointsOk curvePos fast false false ((runsPos.drop (8*5)).take 5) = true := by
  decide +kernel
theorem posPoints9 : pointsOk curvePos fast false false ((runsPos.drop (9*5)).take 5) = true := by
  decide +kernel

end AsIf.Rsqrt1p
