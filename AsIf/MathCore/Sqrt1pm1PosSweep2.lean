import AsIf.MathCore.Sqrt1pm1

/-! The sweeps of `sqrt(1+x)-1` for a positive `x`. One binade in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Sqrt1pm1
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem pos114_8 : curveClear curvePos 114 8 runsPos = true := by decide +kernel
theorem pos114_15 : curveClear curvePos 114 15 runsPos = true := by decide +kernel
theorem pos115_9 : curveClear curvePos 115 9 runsPos = true := by decide +kernel
theorem pos115_15 : curveClear curvePos 115 15 runsPos = true := by decide +kernel
theorem pos116_10 : curveClear curvePos 116 10 runsPos = true := by decide +kernel
theorem pos116_15 : curveClear curvePos 116 15 runsPos = true := by decide +kernel
theorem pos117_11 : curveClear curvePos 117 11 runsPos = true := by decide +kernel
theorem pos117_15 : curveClear curvePos 117 15 runsPos = true := by decide +kernel
theorem pos118_12 : curveClear curvePos 118 12 runsPos = true := by decide +kernel
theorem pos118_15 : curveClear curvePos 118 15 runsPos = true := by decide +kernel
theorem pos119_13 : curveClear curvePos 119 13 runsPos = true := by decide +kernel
theorem pos119_15 : curveClear curvePos 119 15 runsPos = true := by decide +kernel
theorem pos120_14 : curveClear curvePos 120 14 runsPos = true := by decide +kernel
theorem pos120_15 : curveClear curvePos 120 15 runsPos = true := by decide +kernel
theorem pos121_15 : curveClear curvePos 121 15 runsPos = true := by decide +kernel
theorem pos122_15 : curveClear curvePos 122 15 runsPos = true := by decide +kernel
theorem pos123_15 : curveClear curvePos 123 15 runsPos = true := by decide +kernel
theorem pos124_14 : curveClear curvePos 124 14 runsPos = true := by decide +kernel
theorem pos124_15 : curveClear curvePos 124 15 runsPos = true := by decide +kernel
theorem pos125_14 : curveClear curvePos 125 14 runsPos = true := by decide +kernel
theorem pos126_13 : curveClear curvePos 126 13 runsPos = true := by decide +kernel
theorem pos126_14 : curveClear curvePos 126 14 runsPos = true := by decide +kernel
theorem pos127_13 : curveClear curvePos 127 13 runsPos = true := by decide +kernel
theorem pos128_13 : curveClear curvePos 128 13 runsPos = true := by decide +kernel

end AsIf.Sqrt1pm1
