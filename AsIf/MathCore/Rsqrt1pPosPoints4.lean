import AsIf.MathCore.Rsqrt1pPoints

/-! Inputs `x > 0` that the sweep skips. -/

namespace AsIf.Rsqrt1p
open Alg

set_option Elab.async false
set_option maxRecDepth 8000

theorem posPoints30 : pointsOk curvePos fast false false ((runsPos.drop (30*5)).take 5) = true := by
  decide +kernel
theorem posPoints31 : pointsOk curvePos fast false false ((runsPos.drop (31*5)).take 5) = true := by
  decide +kernel
theorem posPoints32 : pointsOk curvePos fast false false ((runsPos.drop (32*5)).take 5) = true := by
  decide +kernel
theorem posPoints33 : pointsOk curvePos fast false false ((runsPos.drop (33*5)).take 5) = true := by
  decide +kernel
theorem posPoints34 : pointsOk curvePos fast false false ((runsPos.drop (34*5)).take 5) = true := by
  decide +kernel

end AsIf.Rsqrt1p
