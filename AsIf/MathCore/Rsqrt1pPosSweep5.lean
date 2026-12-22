import AsIf.MathCore.Rsqrt1p

/-! The sweeps of `1/sqrt(1+x)` for a positive `x`. One run in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Rsqrt1p
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem pos130_12_0 : partClear curvePos 130 12 8388608 runsPos = true := by
  decide +kernel
theorem pos130_12_4194304 : partClear curvePos 130 12 12582912 runsPos = true := by
  decide +kernel
theorem pos130_13_7340033 : partClear curvePos 130 13 15728641 runsPos = true := by
  decide +kernel
theorem pos131_12_0 : partClear curvePos 131 12 8388608 runsPos = true := by
  decide +kernel
theorem pos131_12_4194304 : partClear curvePos 131 12 12582912 runsPos = true := by
  decide +kernel
theorem pos132_12_0 : partClear curvePos 132 12 8388608 runsPos = true := by
  decide +kernel
theorem pos132_12_4194304 : partClear curvePos 132 12 12582912 runsPos = true := by
  decide +kernel
theorem pos132_13_8126465 : partClear curvePos 132 13 16515073 runsPos = true := by
  decide +kernel
theorem pos133_12_0 : partClear curvePos 133 12 8388608 runsPos = true := by
  decide +kernel
theorem pos133_12_4194304 : partClear curvePos 133 12 12582912 runsPos = true := by
  decide +kernel
theorem pos134_12_0 : partClear curvePos 134 12 8388608 runsPos = true := by
  decide +kernel
theorem pos134_12_4194304 : partClear curvePos 134 12 12582912 runsPos = true := by
  decide +kernel
theorem pos134_13_8323073 : partClear curvePos 134 13 16711681 runsPos = true := by
  decide +kernel
theorem pos135_12_0 : partClear curvePos 135 12 8388608 runsPos = true := by
  decide +kernel

end AsIf.Rsqrt1p
