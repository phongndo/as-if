import AsIf.MathCore.Rsqrt1p

/-! The sweeps of `1/sqrt(1+x)` for a positive `x`. One run in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Rsqrt1p
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem pos174_12_0 : partClear curvePos 174 12 8388608 runsPos = true := by
  decide +kernel
theorem pos174_12_4194304 : partClear curvePos 174 12 12582912 runsPos = true := by
  decide +kernel
theorem pos175_12_0 : partClear curvePos 175 12 8388608 runsPos = true := by
  decide +kernel
theorem pos175_12_4194304 : partClear curvePos 175 12 12582912 runsPos = true := by
  decide +kernel
theorem pos176_12_0 : partClear curvePos 176 12 8388608 runsPos = true := by
  decide +kernel
theorem pos176_12_4194304 : partClear curvePos 176 12 12582912 runsPos = true := by
  decide +kernel
theorem pos177_12_0 : partClear curvePos 177 12 8388608 runsPos = true := by
  decide +kernel
theorem pos177_12_4194304 : partClear curvePos 177 12 12582912 runsPos = true := by
  decide +kernel
theorem pos178_12_0 : partClear curvePos 178 12 8388608 runsPos = true := by
  decide +kernel
theorem pos178_12_4194304 : partClear curvePos 178 12 12582912 runsPos = true := by
  decide +kernel
theorem pos179_12_0 : partClear curvePos 179 12 8388608 runsPos = true := by
  decide +kernel
theorem pos179_12_4194304 : partClear curvePos 179 12 12582912 runsPos = true := by
  decide +kernel
theorem pos180_12_0 : partClear curvePos 180 12 8388608 runsPos = true := by
  decide +kernel
theorem pos180_12_4194304 : partClear curvePos 180 12 12582912 runsPos = true := by
  decide +kernel

end AsIf.Rsqrt1p
