import AsIf.MathCore.Sqrt1pm1

/-! The sweeps of `sqrt(1+x)-1` for a positive `x`. One binade in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Sqrt1pm1
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem pos129_13 : curveClear curvePos 129 13 runsPos = true := by decide +kernel
theorem pos130_13 : curveClear curvePos 130 13 runsPos = true := by decide +kernel
theorem pos131_12 : curveClear curvePos 131 12 runsPos = true := by decide +kernel
theorem pos131_13 : curveClear curvePos 131 13 runsPos = true := by decide +kernel
theorem pos132_12 : curveClear curvePos 132 12 runsPos = true := by decide +kernel
theorem pos133_12 : curveClear curvePos 133 12 runsPos = true := by decide +kernel
theorem pos133_13 : curveClear curvePos 133 13 runsPos = true := by decide +kernel
theorem pos134_12 : curveClear curvePos 134 12 runsPos = true := by decide +kernel
theorem pos135_12 : curveClear curvePos 135 12 runsPos = true := by decide +kernel
theorem pos135_13 : curveClear curvePos 135 13 runsPos = true := by decide +kernel
theorem pos136_12 : curveClear curvePos 136 12 runsPos = true := by decide +kernel
theorem pos137_12 : curveClear curvePos 137 12 runsPos = true := by decide +kernel
theorem pos137_13 : curveClear curvePos 137 13 runsPos = true := by decide +kernel
theorem pos138_12 : curveClear curvePos 138 12 runsPos = true := by decide +kernel
theorem pos139_12 : curveClear curvePos 139 12 runsPos = true := by decide +kernel
theorem pos139_13 : curveClear curvePos 139 13 runsPos = true := by decide +kernel
theorem pos140_12 : curveClear curvePos 140 12 runsPos = true := by decide +kernel
theorem pos141_12 : curveClear curvePos 141 12 runsPos = true := by decide +kernel
theorem pos141_13 : curveClear curvePos 141 13 runsPos = true := by decide +kernel
theorem pos142_12 : curveClear curvePos 142 12 runsPos = true := by decide +kernel
theorem pos143_12 : curveClear curvePos 143 12 runsPos = true := by decide +kernel
theorem pos143_13 : curveClear curvePos 143 13 runsPos = true := by decide +kernel
theorem pos144_12 : curveClear curvePos 144 12 runsPos = true := by decide +kernel
theorem pos145_12 : curveClear curvePos 145 12 runsPos = true := by decide +kernel

end AsIf.Sqrt1pm1
