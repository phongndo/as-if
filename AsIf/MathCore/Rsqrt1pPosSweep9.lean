import AsIf.MathCore.Rsqrt1p

/-! The sweeps of `1/sqrt(1+x)` for a positive `x`. One run in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Rsqrt1p
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem pos153_12_0 : partClear curvePos 153 12 8388608 runsPos = true := by
  decide +kernel
theorem pos153_12_4194304 : partClear curvePos 153 12 12582912 runsPos = true := by
  decide +kernel
theorem pos154_12_0 : partClear curvePos 154 12 8388608 runsPos = true := by
  decide +kernel
theorem pos154_12_4194304 : partClear curvePos 154 12 12582912 runsPos = true := by
  decide +kernel
theorem pos155_12_0 : partClear curvePos 155 12 8388608 runsPos = true := by
  decide +kernel
theorem pos155_12_4194304 : partClear curvePos 155 12 12582912 runsPos = true := by
  decide +kernel
theorem pos156_12_0 : partClear curvePos 156 12 8388608 runsPos = true := by
  decide +kernel
theorem pos156_12_4194304 : partClear curvePos 156 12 12582912 runsPos = true := by
  decide +kernel
theorem pos157_12_0 : partClear curvePos 157 12 8388608 runsPos = true := by
  decide +kernel
theorem pos157_12_4194304 : partClear curvePos 157 12 12582912 runsPos = true := by
  decide +kernel
theorem pos158_12_0 : partClear curvePos 158 12 8388608 runsPos = true := by
  decide +kernel
theorem pos158_12_4194304 : partClear curvePos 158 12 12582912 runsPos = true := by
  decide +kernel
theorem pos159_12_0 : partClear curvePos 159 12 8388608 runsPos = true := by
  decide +kernel
theorem pos159_12_4194304 : partClear curvePos 159 12 12582912 runsPos = true := by
  decide +kernel

end AsIf.Rsqrt1p
