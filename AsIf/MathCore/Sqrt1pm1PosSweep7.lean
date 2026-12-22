import AsIf.MathCore.Sqrt1pm1

/-! The sweeps of `sqrt(1+x)-1` for a positive `x`. One binade in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Sqrt1pm1
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem pos193_0 : curveClear curvePos 193 0 runsPos = true := by decide +kernel
theorem pos193_13 : curveClear curvePos 193 13 runsPos = true := by decide +kernel
theorem pos194_12 : curveClear curvePos 194 12 runsPos = true := by decide +kernel
theorem pos195_0 : curveClear curvePos 195 0 runsPos = true := by decide +kernel
theorem pos195_13 : curveClear curvePos 195 13 runsPos = true := by decide +kernel
theorem pos196_12 : curveClear curvePos 196 12 runsPos = true := by decide +kernel
theorem pos197_0 : curveClear curvePos 197 0 runsPos = true := by decide +kernel
theorem pos197_13 : curveClear curvePos 197 13 runsPos = true := by decide +kernel
theorem pos198_12 : curveClear curvePos 198 12 runsPos = true := by decide +kernel
theorem pos199_0 : curveClear curvePos 199 0 runsPos = true := by decide +kernel
theorem pos199_13 : curveClear curvePos 199 13 runsPos = true := by decide +kernel
theorem pos200_12 : curveClear curvePos 200 12 runsPos = true := by decide +kernel
theorem pos201_0 : curveClear curvePos 201 0 runsPos = true := by decide +kernel
theorem pos201_13 : curveClear curvePos 201 13 runsPos = true := by decide +kernel
theorem pos202_12 : curveClear curvePos 202 12 runsPos = true := by decide +kernel
theorem pos203_0 : curveClear curvePos 203 0 runsPos = true := by decide +kernel
theorem pos203_13 : curveClear curvePos 203 13 runsPos = true := by decide +kernel
theorem pos204_12 : curveClear curvePos 204 12 runsPos = true := by decide +kernel
theorem pos205_0 : curveClear curvePos 205 0 runsPos = true := by decide +kernel
theorem pos205_13 : curveClear curvePos 205 13 runsPos = true := by decide +kernel
theorem pos206_12 : curveClear curvePos 206 12 runsPos = true := by decide +kernel
theorem pos207_0 : curveClear curvePos 207 0 runsPos = true := by decide +kernel
theorem pos207_13 : curveClear curvePos 207 13 runsPos = true := by decide +kernel
theorem pos208_12 : curveClear curvePos 208 12 runsPos = true := by decide +kernel

end AsIf.Sqrt1pm1
