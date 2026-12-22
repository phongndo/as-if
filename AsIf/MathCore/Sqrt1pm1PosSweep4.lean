import AsIf.MathCore.Sqrt1pm1

/-! The sweeps of `sqrt(1+x)-1` for a positive `x`. One binade in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Sqrt1pm1
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem pos145_13 : curveClear curvePos 145 13 runsPos = true := by decide +kernel
theorem pos146_12 : curveClear curvePos 146 12 runsPos = true := by decide +kernel
theorem pos147_12 : curveClear curvePos 147 12 runsPos = true := by decide +kernel
theorem pos147_13 : curveClear curvePos 147 13 runsPos = true := by decide +kernel
theorem pos148_12 : curveClear curvePos 148 12 runsPos = true := by decide +kernel
theorem pos149_12 : curveClear curvePos 149 12 runsPos = true := by decide +kernel
theorem pos149_13 : curveClear curvePos 149 13 runsPos = true := by decide +kernel
theorem pos150_12 : curveClear curvePos 150 12 runsPos = true := by decide +kernel
theorem pos151_12 : curveClear curvePos 151 12 runsPos = true := by decide +kernel
theorem pos151_13 : curveClear curvePos 151 13 runsPos = true := by decide +kernel
theorem pos152_12 : curveClear curvePos 152 12 runsPos = true := by decide +kernel
theorem pos153_11 : curveClear curvePos 153 11 runsPos = true := by decide +kernel
theorem pos153_13 : curveClear curvePos 153 13 runsPos = true := by decide +kernel
theorem pos154_12 : curveClear curvePos 154 12 runsPos = true := by decide +kernel
theorem pos155_10 : curveClear curvePos 155 10 runsPos = true := by decide +kernel
theorem pos155_13 : curveClear curvePos 155 13 runsPos = true := by decide +kernel
theorem pos156_12 : curveClear curvePos 156 12 runsPos = true := by decide +kernel
theorem pos157_9 : curveClear curvePos 157 9 runsPos = true := by decide +kernel
theorem pos157_13 : curveClear curvePos 157 13 runsPos = true := by decide +kernel
theorem pos158_12 : curveClear curvePos 158 12 runsPos = true := by decide +kernel
theorem pos159_8 : curveClear curvePos 159 8 runsPos = true := by decide +kernel
theorem pos159_13 : curveClear curvePos 159 13 runsPos = true := by decide +kernel
theorem pos160_12 : curveClear curvePos 160 12 runsPos = true := by decide +kernel
theorem pos161_7 : curveClear curvePos 161 7 runsPos = true := by decide +kernel

end AsIf.Sqrt1pm1
