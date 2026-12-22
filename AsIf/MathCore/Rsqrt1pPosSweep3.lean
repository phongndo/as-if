import AsIf.MathCore.Rsqrt1p

/-! The sweeps of `1/sqrt(1+x)` for a positive `x`. One run in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Rsqrt1p
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem pos116_15_0 : partClear curvePos 116 15 8388608 runsPos = true := by
  decide +kernel
theorem pos116_15_4194304 : partClear curvePos 116 15 12582912 runsPos = true := by
  decide +kernel
theorem pos117_15_0 : partClear curvePos 117 15 8388608 runsPos = true := by
  decide +kernel
theorem pos117_15_4194304 : partClear curvePos 117 15 12582912 runsPos = true := by
  decide +kernel
theorem pos118_15_0 : partClear curvePos 118 15 8388608 runsPos = true := by
  decide +kernel
theorem pos118_15_4194304 : partClear curvePos 118 15 12582912 runsPos = true := by
  decide +kernel
theorem pos119_15_0 : partClear curvePos 119 15 8388608 runsPos = true := by
  decide +kernel
theorem pos119_15_4194304 : partClear curvePos 119 15 12582912 runsPos = true := by
  decide +kernel
theorem pos120_15_0 : partClear curvePos 120 15 8388608 runsPos = true := by
  decide +kernel
theorem pos120_15_4194304 : partClear curvePos 120 15 12582912 runsPos = true := by
  decide +kernel
theorem pos121_15_0 : partClear curvePos 121 15 8388608 runsPos = true := by
  decide +kernel
theorem pos121_15_4194304 : partClear curvePos 121 15 12582912 runsPos = true := by
  decide +kernel
theorem pos122_15_0 : partClear curvePos 122 15 8388608 runsPos = true := by
  decide +kernel
theorem pos122_15_4194304 : partClear curvePos 122 15 12582912 runsPos = true := by
  decide +kernel

end AsIf.Rsqrt1p
