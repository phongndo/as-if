import AsIf.MathCore.Sqrt1pm1

/-! The sweeps of `sqrt(1+x)-1` for a positive `x`. One binade in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Sqrt1pm1
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem pos225_0 : curveClear curvePos 225 0 runsPos = true := by decide +kernel
theorem pos225_13 : curveClear curvePos 225 13 runsPos = true := by decide +kernel
theorem pos226_12 : curveClear curvePos 226 12 runsPos = true := by decide +kernel
theorem pos227_0 : curveClear curvePos 227 0 runsPos = true := by decide +kernel
theorem pos227_13 : curveClear curvePos 227 13 runsPos = true := by decide +kernel
theorem pos228_12 : curveClear curvePos 228 12 runsPos = true := by decide +kernel
theorem pos229_0 : curveClear curvePos 229 0 runsPos = true := by decide +kernel
theorem pos229_13 : curveClear curvePos 229 13 runsPos = true := by decide +kernel
theorem pos230_12 : curveClear curvePos 230 12 runsPos = true := by decide +kernel
theorem pos231_1 : curveClear curvePos 231 1 runsPos = true := by decide +kernel
theorem pos231_13 : curveClear curvePos 231 13 runsPos = true := by decide +kernel
theorem pos232_12 : curveClear curvePos 232 12 runsPos = true := by decide +kernel
theorem pos233_1 : curveClear curvePos 233 1 runsPos = true := by decide +kernel
theorem pos233_13 : curveClear curvePos 233 13 runsPos = true := by decide +kernel
theorem pos234_12 : curveClear curvePos 234 12 runsPos = true := by decide +kernel
theorem pos235_1 : curveClear curvePos 235 1 runsPos = true := by decide +kernel
theorem pos235_13 : curveClear curvePos 235 13 runsPos = true := by decide +kernel
theorem pos236_12 : curveClear curvePos 236 12 runsPos = true := by decide +kernel
theorem pos237_2 : curveClear curvePos 237 2 runsPos = true := by decide +kernel
theorem pos237_13 : curveClear curvePos 237 13 runsPos = true := by decide +kernel
theorem pos238_12 : curveClear curvePos 238 12 runsPos = true := by decide +kernel
theorem pos239_2 : curveClear curvePos 239 2 runsPos = true := by decide +kernel
theorem pos239_13 : curveClear curvePos 239 13 runsPos = true := by decide +kernel
theorem pos240_12 : curveClear curvePos 240 12 runsPos = true := by decide +kernel

end AsIf.Sqrt1pm1
