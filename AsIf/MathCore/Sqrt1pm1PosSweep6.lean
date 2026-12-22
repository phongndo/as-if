import AsIf.MathCore.Sqrt1pm1

/-! The sweeps of `sqrt(1+x)-1` for a positive `x`. One binade in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Sqrt1pm1
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem pos177_0 : curveClear curvePos 177 0 runsPos = true := by decide +kernel
theorem pos177_13 : curveClear curvePos 177 13 runsPos = true := by decide +kernel
theorem pos178_12 : curveClear curvePos 178 12 runsPos = true := by decide +kernel
theorem pos179_0 : curveClear curvePos 179 0 runsPos = true := by decide +kernel
theorem pos179_13 : curveClear curvePos 179 13 runsPos = true := by decide +kernel
theorem pos180_12 : curveClear curvePos 180 12 runsPos = true := by decide +kernel
theorem pos181_0 : curveClear curvePos 181 0 runsPos = true := by decide +kernel
theorem pos181_13 : curveClear curvePos 181 13 runsPos = true := by decide +kernel
theorem pos182_12 : curveClear curvePos 182 12 runsPos = true := by decide +kernel
theorem pos183_0 : curveClear curvePos 183 0 runsPos = true := by decide +kernel
theorem pos183_13 : curveClear curvePos 183 13 runsPos = true := by decide +kernel
theorem pos184_12 : curveClear curvePos 184 12 runsPos = true := by decide +kernel
theorem pos185_0 : curveClear curvePos 185 0 runsPos = true := by decide +kernel
theorem pos185_13 : curveClear curvePos 185 13 runsPos = true := by decide +kernel
theorem pos186_12 : curveClear curvePos 186 12 runsPos = true := by decide +kernel
theorem pos187_0 : curveClear curvePos 187 0 runsPos = true := by decide +kernel
theorem pos187_13 : curveClear curvePos 187 13 runsPos = true := by decide +kernel
theorem pos188_12 : curveClear curvePos 188 12 runsPos = true := by decide +kernel
theorem pos189_0 : curveClear curvePos 189 0 runsPos = true := by decide +kernel
theorem pos189_13 : curveClear curvePos 189 13 runsPos = true := by decide +kernel
theorem pos190_12 : curveClear curvePos 190 12 runsPos = true := by decide +kernel
theorem pos191_0 : curveClear curvePos 191 0 runsPos = true := by decide +kernel
theorem pos191_13 : curveClear curvePos 191 13 runsPos = true := by decide +kernel
theorem pos192_12 : curveClear curvePos 192 12 runsPos = true := by decide +kernel

end AsIf.Sqrt1pm1
