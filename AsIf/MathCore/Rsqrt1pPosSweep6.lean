import AsIf.MathCore.Rsqrt1p

/-! The sweeps of `1/sqrt(1+x)` for a positive `x`. One run in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Rsqrt1p
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem pos135_12_4194304 : partClear curvePos 135 12 12582912 runsPos = true := by
  decide +kernel
theorem pos136_12_0 : partClear curvePos 136 12 8388608 runsPos = true := by
  decide +kernel
theorem pos136_12_4194304 : partClear curvePos 136 12 12582912 runsPos = true := by
  decide +kernel
theorem pos136_13_8372225 : partClear curvePos 136 13 16760833 runsPos = true := by
  decide +kernel
theorem pos137_12_0 : partClear curvePos 137 12 8388608 runsPos = true := by
  decide +kernel
theorem pos137_12_4194304 : partClear curvePos 137 12 12582912 runsPos = true := by
  decide +kernel
theorem pos138_12_0 : partClear curvePos 138 12 8388608 runsPos = true := by
  decide +kernel
theorem pos138_12_4194304 : partClear curvePos 138 12 12582912 runsPos = true := by
  decide +kernel
theorem pos138_11_8384513 : partClear curvePos 138 11 16773121 runsPos = true := by
  decide +kernel
theorem pos139_12_0 : partClear curvePos 139 12 8388608 runsPos = true := by
  decide +kernel
theorem pos139_12_4194304 : partClear curvePos 139 12 12582912 runsPos = true := by
  decide +kernel
theorem pos140_12_0 : partClear curvePos 140 12 8388608 runsPos = true := by
  decide +kernel
theorem pos140_12_4194304 : partClear curvePos 140 12 12582912 runsPos = true := by
  decide +kernel
theorem pos140_9_8387585 : partClear curvePos 140 9 16776193 runsPos = true := by
  decide +kernel

end AsIf.Rsqrt1p
