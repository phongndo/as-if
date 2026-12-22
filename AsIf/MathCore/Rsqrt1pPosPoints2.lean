import AsIf.MathCore.Rsqrt1pPoints

/-! Inputs `x > 0` that the sweep skips. -/

namespace AsIf.Rsqrt1p
open Alg

set_option Elab.async false
set_option maxRecDepth 8000

theorem posPoints10 : pointsOk curvePos fast false false ((runsPos.drop (10*5)).take 5) = true := by
  decide +kernel
theorem posPoints11 : pointsOk curvePos fast false false ((runsPos.drop (11*5)).take 5) = true := by
  decide +kernel
theorem posPoints12 : pointsOk curvePos fast false false ((runsPos.drop (12*5)).take 5) = true := by
  decide +kernel
theorem posPoints13 : pointsOk curvePos fast false false ((runsPos.drop (13*5)).take 5) = true := by
  decide +kernel
theorem posPoints14 : pointsOk curvePos fast false false ((runsPos.drop (14*5)).take 5) = true := by
  decide +kernel
theorem posPoints15 : pointsOk curvePos fast false false ((runsPos.drop (15*5)).take 5) = true := by
  decide +kernel
theorem posPoints16 : pointsOk curvePos fast false false ((runsPos.drop (16*5)).take 5) = true := by
  decide +kernel
theorem posPoints17 : pointsOk curvePos fast false false ((runsPos.drop (17*5)).take 5) = true := by
  decide +kernel
theorem posPoints18 : pointsOk curvePos fast false false ((runsPos.drop (18*5)).take 5) = true := by
  decide +kernel
theorem posPoints19 : pointsOk curvePos fast false false ((runsPos.drop (19*5)).take 5) = true := by
  decide +kernel

end AsIf.Rsqrt1p
