import AsIf.MathCore.Rsqrt1p

/-! The sweeps of `1/sqrt(1+x)` for a positive `x`. One run in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Rsqrt1p
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem pos109_15_0 : partClear curvePos 109 15 8388608 runsPos = true := by
  decide +kernel
theorem pos109_15_4194304 : partClear curvePos 109 15 12582912 runsPos = true := by
  decide +kernel
theorem pos110_15_0 : partClear curvePos 110 15 8388608 runsPos = true := by
  decide +kernel
theorem pos110_15_4194304 : partClear curvePos 110 15 12582912 runsPos = true := by
  decide +kernel
theorem pos111_15_0 : partClear curvePos 111 15 8388608 runsPos = true := by
  decide +kernel
theorem pos111_15_4194304 : partClear curvePos 111 15 12582912 runsPos = true := by
  decide +kernel
theorem pos112_15_0 : partClear curvePos 112 15 8388608 runsPos = true := by
  decide +kernel
theorem pos112_15_4194304 : partClear curvePos 112 15 12582912 runsPos = true := by
  decide +kernel
theorem pos113_15_0 : partClear curvePos 113 15 8388608 runsPos = true := by
  decide +kernel
theorem pos113_15_4194304 : partClear curvePos 113 15 12582912 runsPos = true := by
  decide +kernel
theorem pos114_15_0 : partClear curvePos 114 15 8388608 runsPos = true := by
  decide +kernel
theorem pos114_15_4194304 : partClear curvePos 114 15 12582912 runsPos = true := by
  decide +kernel
theorem pos115_15_0 : partClear curvePos 115 15 8388608 runsPos = true := by
  decide +kernel
theorem pos115_15_4194304 : partClear curvePos 115 15 12582912 runsPos = true := by
  decide +kernel

end AsIf.Rsqrt1p
