import AsIf.MathCore.Rsqrt1p

/-! The sweeps of `1/sqrt(1+x)` for a positive `x`. One run in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Rsqrt1p
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem pos146_3_8388593 : partClear curvePos 146 3 16777201 runsPos = true := by
  decide +kernel
theorem pos147_12_0 : partClear curvePos 147 12 8388608 runsPos = true := by
  decide +kernel
theorem pos147_12_4194304 : partClear curvePos 147 12 12582912 runsPos = true := by
  decide +kernel
theorem pos148_12_0 : partClear curvePos 148 12 8388608 runsPos = true := by
  decide +kernel
theorem pos148_12_4194304 : partClear curvePos 148 12 12582912 runsPos = true := by
  decide +kernel
theorem pos148_1_8388605 : partClear curvePos 148 1 16777213 runsPos = true := by
  decide +kernel
theorem pos149_12_0 : partClear curvePos 149 12 8388608 runsPos = true := by
  decide +kernel
theorem pos149_12_4194304 : partClear curvePos 149 12 12582912 runsPos = true := by
  decide +kernel
theorem pos150_12_0 : partClear curvePos 150 12 8388608 runsPos = true := by
  decide +kernel
theorem pos150_12_4194304 : partClear curvePos 150 12 12582912 runsPos = true := by
  decide +kernel
theorem pos151_12_0 : partClear curvePos 151 12 8388608 runsPos = true := by
  decide +kernel
theorem pos151_12_4194304 : partClear curvePos 151 12 12582912 runsPos = true := by
  decide +kernel
theorem pos152_12_0 : partClear curvePos 152 12 8388608 runsPos = true := by
  decide +kernel
theorem pos152_12_4194304 : partClear curvePos 152 12 12582912 runsPos = true := by
  decide +kernel

end AsIf.Rsqrt1p
