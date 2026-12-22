import AsIf.MathCore.Sqrt1pm1Points

/-! Inputs `x > 0` that the sweep skips. -/

namespace AsIf.Sqrt1pm1
open Alg

set_option Elab.async false
set_option maxRecDepth 8000

theorem posPoints10 : pointsOk curvePos fast false false ((runsPos.drop (10*10)).take 10) = true := by
  decide +kernel
theorem posPoints11 : pointsOk curvePos fast false false ((runsPos.drop (11*10)).take 10) = true := by
  decide +kernel
theorem posPoints12 : pointsOk curvePos fast false false ((runsPos.drop (12*10)).take 10) = true := by
  decide +kernel
theorem posPoints13 : pointsOk curvePos fast false false ((runsPos.drop (13*10)).take 10) = true := by
  decide +kernel
theorem posPoints14 : pointsOk curvePos fast false false ((runsPos.drop (14*10)).take 10) = true := by
  decide +kernel
theorem posPoints15 : pointsOk curvePos fast false false ((runsPos.drop (15*10)).take 10) = true := by
  decide +kernel
theorem posPoints16 : pointsOk curvePos fast false false ((runsPos.drop (16*10)).take 10) = true := by
  decide +kernel
theorem posPoints17 : pointsOk curvePos fast false false ((runsPos.drop (17*10)).take 10) = true := by
  decide +kernel
theorem posPoints18 : pointsOk curvePos fast false false ((runsPos.drop (18*10)).take 10) = true := by
  decide +kernel
theorem posPoints19 : pointsOk curvePos fast false false ((runsPos.drop (19*10)).take 10) = true := by
  decide +kernel

end AsIf.Sqrt1pm1
