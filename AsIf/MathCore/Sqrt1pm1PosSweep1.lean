import AsIf.MathCore.Sqrt1pm1

/-! The sweeps of `sqrt(1+x)-1` for a positive `x`. One binade in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Sqrt1pm1
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem pos102_0 : curveClear curvePos 102 0 runsPos = true := by decide +kernel
theorem pos102_15 : curveClear curvePos 102 15 runsPos = true := by decide +kernel
theorem pos103_0 : curveClear curvePos 103 0 runsPos = true := by decide +kernel
theorem pos103_15 : curveClear curvePos 103 15 runsPos = true := by decide +kernel
theorem pos104_0 : curveClear curvePos 104 0 runsPos = true := by decide +kernel
theorem pos104_15 : curveClear curvePos 104 15 runsPos = true := by decide +kernel
theorem pos105_0 : curveClear curvePos 105 0 runsPos = true := by decide +kernel
theorem pos105_15 : curveClear curvePos 105 15 runsPos = true := by decide +kernel
theorem pos106_1 : curveClear curvePos 106 1 runsPos = true := by decide +kernel
theorem pos106_15 : curveClear curvePos 106 15 runsPos = true := by decide +kernel
theorem pos107_1 : curveClear curvePos 107 1 runsPos = true := by decide +kernel
theorem pos107_15 : curveClear curvePos 107 15 runsPos = true := by decide +kernel
theorem pos108_2 : curveClear curvePos 108 2 runsPos = true := by decide +kernel
theorem pos108_15 : curveClear curvePos 108 15 runsPos = true := by decide +kernel
theorem pos109_3 : curveClear curvePos 109 3 runsPos = true := by decide +kernel
theorem pos109_15 : curveClear curvePos 109 15 runsPos = true := by decide +kernel
theorem pos110_4 : curveClear curvePos 110 4 runsPos = true := by decide +kernel
theorem pos110_15 : curveClear curvePos 110 15 runsPos = true := by decide +kernel
theorem pos111_5 : curveClear curvePos 111 5 runsPos = true := by decide +kernel
theorem pos111_15 : curveClear curvePos 111 15 runsPos = true := by decide +kernel
theorem pos112_6 : curveClear curvePos 112 6 runsPos = true := by decide +kernel
theorem pos112_15 : curveClear curvePos 112 15 runsPos = true := by decide +kernel
theorem pos113_7 : curveClear curvePos 113 7 runsPos = true := by decide +kernel
theorem pos113_15 : curveClear curvePos 113 15 runsPos = true := by decide +kernel

end AsIf.Sqrt1pm1
