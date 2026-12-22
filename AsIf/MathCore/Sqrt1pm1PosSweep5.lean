import AsIf.MathCore.Sqrt1pm1

/-! The sweeps of `sqrt(1+x)-1` for a positive `x`. One binade in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Sqrt1pm1
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem pos161_13 : curveClear curvePos 161 13 runsPos = true := by decide +kernel
theorem pos162_12 : curveClear curvePos 162 12 runsPos = true := by decide +kernel
theorem pos163_6 : curveClear curvePos 163 6 runsPos = true := by decide +kernel
theorem pos163_13 : curveClear curvePos 163 13 runsPos = true := by decide +kernel
theorem pos164_12 : curveClear curvePos 164 12 runsPos = true := by decide +kernel
theorem pos165_5 : curveClear curvePos 165 5 runsPos = true := by decide +kernel
theorem pos165_13 : curveClear curvePos 165 13 runsPos = true := by decide +kernel
theorem pos166_12 : curveClear curvePos 166 12 runsPos = true := by decide +kernel
theorem pos167_4 : curveClear curvePos 167 4 runsPos = true := by decide +kernel
theorem pos167_13 : curveClear curvePos 167 13 runsPos = true := by decide +kernel
theorem pos168_12 : curveClear curvePos 168 12 runsPos = true := by decide +kernel
theorem pos169_3 : curveClear curvePos 169 3 runsPos = true := by decide +kernel
theorem pos169_13 : curveClear curvePos 169 13 runsPos = true := by decide +kernel
theorem pos170_12 : curveClear curvePos 170 12 runsPos = true := by decide +kernel
theorem pos171_2 : curveClear curvePos 171 2 runsPos = true := by decide +kernel
theorem pos171_13 : curveClear curvePos 171 13 runsPos = true := by decide +kernel
theorem pos172_12 : curveClear curvePos 172 12 runsPos = true := by decide +kernel
theorem pos173_1 : curveClear curvePos 173 1 runsPos = true := by decide +kernel
theorem pos173_13 : curveClear curvePos 173 13 runsPos = true := by decide +kernel
theorem pos174_12 : curveClear curvePos 174 12 runsPos = true := by decide +kernel
theorem pos175_1 : curveClear curvePos 175 1 runsPos = true := by decide +kernel
theorem pos175_13 : curveClear curvePos 175 13 runsPos = true := by decide +kernel
theorem pos176_12 : curveClear curvePos 176 12 runsPos = true := by decide +kernel
theorem pos176_13 : curveClear curvePos 176 13 runsPos = true := by decide +kernel

end AsIf.Sqrt1pm1
