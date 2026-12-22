import AsIf.MathCore.Sqrt1pm1

/-! The sweeps of `sqrt(1+x)-1` for a positive `x`. One binade in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Sqrt1pm1
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem pos209_0 : curveClear curvePos 209 0 runsPos = true := by decide +kernel
theorem pos209_13 : curveClear curvePos 209 13 runsPos = true := by decide +kernel
theorem pos210_12 : curveClear curvePos 210 12 runsPos = true := by decide +kernel
theorem pos211_0 : curveClear curvePos 211 0 runsPos = true := by decide +kernel
theorem pos211_13 : curveClear curvePos 211 13 runsPos = true := by decide +kernel
theorem pos212_12 : curveClear curvePos 212 12 runsPos = true := by decide +kernel
theorem pos213_0 : curveClear curvePos 213 0 runsPos = true := by decide +kernel
theorem pos213_13 : curveClear curvePos 213 13 runsPos = true := by decide +kernel
theorem pos214_12 : curveClear curvePos 214 12 runsPos = true := by decide +kernel
theorem pos215_0 : curveClear curvePos 215 0 runsPos = true := by decide +kernel
theorem pos215_13 : curveClear curvePos 215 13 runsPos = true := by decide +kernel
theorem pos216_12 : curveClear curvePos 216 12 runsPos = true := by decide +kernel
theorem pos217_0 : curveClear curvePos 217 0 runsPos = true := by decide +kernel
theorem pos217_13 : curveClear curvePos 217 13 runsPos = true := by decide +kernel
theorem pos218_12 : curveClear curvePos 218 12 runsPos = true := by decide +kernel
theorem pos219_0 : curveClear curvePos 219 0 runsPos = true := by decide +kernel
theorem pos219_13 : curveClear curvePos 219 13 runsPos = true := by decide +kernel
theorem pos220_12 : curveClear curvePos 220 12 runsPos = true := by decide +kernel
theorem pos221_0 : curveClear curvePos 221 0 runsPos = true := by decide +kernel
theorem pos221_13 : curveClear curvePos 221 13 runsPos = true := by decide +kernel
theorem pos222_12 : curveClear curvePos 222 12 runsPos = true := by decide +kernel
theorem pos223_0 : curveClear curvePos 223 0 runsPos = true := by decide +kernel
theorem pos223_13 : curveClear curvePos 223 13 runsPos = true := by decide +kernel
theorem pos224_12 : curveClear curvePos 224 12 runsPos = true := by decide +kernel

end AsIf.Sqrt1pm1
