import AsIf.MathCore.Rsqrt1p

/-! The sweeps of `1/sqrt(1+x)` for a positive `x`. One run in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Rsqrt1p
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem pos102_15_0 : partClear curvePos 102 15 8388608 runsPos = true := by
  decide +kernel
theorem pos102_15_4194304 : partClear curvePos 102 15 12582912 runsPos = true := by
  decide +kernel
theorem pos103_15_0 : partClear curvePos 103 15 8388608 runsPos = true := by
  decide +kernel
theorem pos103_15_4194304 : partClear curvePos 103 15 12582912 runsPos = true := by
  decide +kernel
theorem pos104_15_0 : partClear curvePos 104 15 8388608 runsPos = true := by
  decide +kernel
theorem pos104_15_4194304 : partClear curvePos 104 15 12582912 runsPos = true := by
  decide +kernel
theorem pos105_15_0 : partClear curvePos 105 15 8388608 runsPos = true := by
  decide +kernel
theorem pos105_15_4194304 : partClear curvePos 105 15 12582912 runsPos = true := by
  decide +kernel
theorem pos106_15_0 : partClear curvePos 106 15 8388608 runsPos = true := by
  decide +kernel
theorem pos106_15_4194304 : partClear curvePos 106 15 12582912 runsPos = true := by
  decide +kernel
theorem pos107_15_0 : partClear curvePos 107 15 8388608 runsPos = true := by
  decide +kernel
theorem pos107_15_4194304 : partClear curvePos 107 15 12582912 runsPos = true := by
  decide +kernel
theorem pos108_15_0 : partClear curvePos 108 15 8388608 runsPos = true := by
  decide +kernel
theorem pos108_15_4194304 : partClear curvePos 108 15 12582912 runsPos = true := by
  decide +kernel

end AsIf.Rsqrt1p
