import AsIf.MathCore.Sqrt1pm1Points

/-! Inputs `x > 0` that the sweep skips. -/

namespace AsIf.Sqrt1pm1
open Alg

set_option Elab.async false
set_option maxRecDepth 8000

theorem posPoints20 : pointsOk curvePos fast false false ((runsPos.drop (20*10)).take 10) = true := by
  decide +kernel
theorem posPoints21 : pointsOk curvePos fast false false ((runsPos.drop (21*10)).take 10) = true := by
  decide +kernel
theorem posPoints22 : pointsOk curvePos fast false false ((runsPos.drop (22*10)).take 10) = true := by
  decide +kernel
theorem posPoints23 : pointsOk curvePos fast false false ((runsPos.drop (23*10)).take 10) = true := by
  decide +kernel
theorem posPoints24 : pointsOk curvePos fast false false ((runsPos.drop (24*10)).take 10) = true := by
  decide +kernel
theorem posPoints25 : pointsOk curvePos fast false false ((runsPos.drop (25*10)).take 10) = true := by
  decide +kernel
theorem posPoints26 : pointsOk curvePos fast false false ((runsPos.drop (26*10)).take 10) = true := by
  decide +kernel
theorem posPoints27 : pointsOk curvePos fast false false ((runsPos.drop (27*10)).take 10) = true := by
  decide +kernel

end AsIf.Sqrt1pm1
