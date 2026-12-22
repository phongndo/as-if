import AsIf.MathCore.Rsqrt1pPoints

/-! Inputs `x > 0` that the sweep skips. -/

namespace AsIf.Rsqrt1p
open Alg

set_option Elab.async false
set_option maxRecDepth 8000

theorem posPoints20 : pointsOk curvePos fast false false ((runsPos.drop (20*5)).take 5) = true := by
  decide +kernel
theorem posPoints21 : pointsOk curvePos fast false false ((runsPos.drop (21*5)).take 5) = true := by
  decide +kernel
theorem posPoints22 : pointsOk curvePos fast false false ((runsPos.drop (22*5)).take 5) = true := by
  decide +kernel
theorem posPoints23 : pointsOk curvePos fast false false ((runsPos.drop (23*5)).take 5) = true := by
  decide +kernel
theorem posPoints24 : pointsOk curvePos fast false false ((runsPos.drop (24*5)).take 5) = true := by
  decide +kernel
theorem posPoints25 : pointsOk curvePos fast false false ((runsPos.drop (25*5)).take 5) = true := by
  decide +kernel
theorem posPoints26 : pointsOk curvePos fast false false ((runsPos.drop (26*5)).take 5) = true := by
  decide +kernel
theorem posPoints27 : pointsOk curvePos fast false false ((runsPos.drop (27*5)).take 5) = true := by
  decide +kernel
theorem posPoints28 : pointsOk curvePos fast false false ((runsPos.drop (28*5)).take 5) = true := by
  decide +kernel
theorem posPoints29 : pointsOk curvePos fast false false ((runsPos.drop (29*5)).take 5) = true := by
  decide +kernel

end AsIf.Rsqrt1p
