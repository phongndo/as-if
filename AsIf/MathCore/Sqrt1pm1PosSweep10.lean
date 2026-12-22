import AsIf.MathCore.Sqrt1pm1

/-! The sweeps of `sqrt(1+x)-1` for a positive `x`. One binade in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Sqrt1pm1
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem pos241_2 : curveClear curvePos 241 2 runsPos = true := by decide +kernel
theorem pos241_13 : curveClear curvePos 241 13 runsPos = true := by decide +kernel
theorem pos242_12 : curveClear curvePos 242 12 runsPos = true := by decide +kernel
theorem pos243_3 : curveClear curvePos 243 3 runsPos = true := by decide +kernel
theorem pos243_13 : curveClear curvePos 243 13 runsPos = true := by decide +kernel
theorem pos244_12 : curveClear curvePos 244 12 runsPos = true := by decide +kernel
theorem pos245_3 : curveClear curvePos 245 3 runsPos = true := by decide +kernel
theorem pos245_13 : curveClear curvePos 245 13 runsPos = true := by decide +kernel
theorem pos246_12 : curveClear curvePos 246 12 runsPos = true := by decide +kernel
theorem pos247_3 : curveClear curvePos 247 3 runsPos = true := by decide +kernel
theorem pos247_13 : curveClear curvePos 247 13 runsPos = true := by decide +kernel
theorem pos248_12 : curveClear curvePos 248 12 runsPos = true := by decide +kernel
theorem pos249_4 : curveClear curvePos 249 4 runsPos = true := by decide +kernel
theorem pos249_13 : curveClear curvePos 249 13 runsPos = true := by decide +kernel
theorem pos250_12 : curveClear curvePos 250 12 runsPos = true := by decide +kernel
theorem pos251_4 : curveClear curvePos 251 4 runsPos = true := by decide +kernel
theorem pos251_13 : curveClear curvePos 251 13 runsPos = true := by decide +kernel
theorem pos252_12 : curveClear curvePos 252 12 runsPos = true := by decide +kernel
theorem pos253_4 : curveClear curvePos 253 4 runsPos = true := by decide +kernel
theorem pos253_13 : curveClear curvePos 253 13 runsPos = true := by decide +kernel
theorem pos254_12 : curveClear curvePos 254 12 runsPos = true := by decide +kernel

end AsIf.Sqrt1pm1
