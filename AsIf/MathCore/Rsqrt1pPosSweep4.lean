import AsIf.MathCore.Rsqrt1p

/-! The sweeps of `1/sqrt(1+x)` for a positive `x`. One run in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Rsqrt1p
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem pos123_15_0 : partClear curvePos 123 15 8388608 runsPos = true := by
  decide +kernel
theorem pos123_15_4194304 : partClear curvePos 123 15 12582912 runsPos = true := by
  decide +kernel
theorem pos124_15_0 : partClear curvePos 124 15 8388608 runsPos = true := by
  decide +kernel
theorem pos124_15_4194304 : partClear curvePos 124 15 12582912 runsPos = true := by
  decide +kernel
theorem pos125_14_0 : partClear curvePos 125 14 8388608 runsPos = true := by
  decide +kernel
theorem pos125_14_4194304 : partClear curvePos 125 14 12582912 runsPos = true := by
  decide +kernel
theorem pos126_13_0 : partClear curvePos 126 13 8388608 runsPos = true := by
  decide +kernel
theorem pos126_13_4194304 : partClear curvePos 126 13 12582912 runsPos = true := by
  decide +kernel
theorem pos127_13_0 : partClear curvePos 127 13 8388608 runsPos = true := by
  decide +kernel
theorem pos127_13_4194304 : partClear curvePos 127 13 12582912 runsPos = true := by
  decide +kernel
theorem pos128_12_0 : partClear curvePos 128 12 8388608 runsPos = true := by
  decide +kernel
theorem pos128_13_4194305 : partClear curvePos 128 13 12582913 runsPos = true := by
  decide +kernel
theorem pos129_12_0 : partClear curvePos 129 12 8388608 runsPos = true := by
  decide +kernel
theorem pos129_12_4194304 : partClear curvePos 129 12 12582912 runsPos = true := by
  decide +kernel

end AsIf.Rsqrt1p
