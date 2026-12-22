import AsIf.MathCore.Rsqrt1p

/-! The sweeps of `1/sqrt(1+x)` for a positive `x`. One run in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Rsqrt1p
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem pos141_12_0 : partClear curvePos 141 12 8388608 runsPos = true := by
  decide +kernel
theorem pos141_12_4194304 : partClear curvePos 141 12 12582912 runsPos = true := by
  decide +kernel
theorem pos142_12_0 : partClear curvePos 142 12 8388608 runsPos = true := by
  decide +kernel
theorem pos142_12_4194304 : partClear curvePos 142 12 12582912 runsPos = true := by
  decide +kernel
theorem pos142_7_8388353 : partClear curvePos 142 7 16776961 runsPos = true := by
  decide +kernel
theorem pos143_12_0 : partClear curvePos 143 12 8388608 runsPos = true := by
  decide +kernel
theorem pos143_12_4194304 : partClear curvePos 143 12 12582912 runsPos = true := by
  decide +kernel
theorem pos144_12_0 : partClear curvePos 144 12 8388608 runsPos = true := by
  decide +kernel
theorem pos144_12_4194304 : partClear curvePos 144 12 12582912 runsPos = true := by
  decide +kernel
theorem pos144_5_8388545 : partClear curvePos 144 5 16777153 runsPos = true := by
  decide +kernel
theorem pos145_12_0 : partClear curvePos 145 12 8388608 runsPos = true := by
  decide +kernel
theorem pos145_12_4194304 : partClear curvePos 145 12 12582912 runsPos = true := by
  decide +kernel
theorem pos146_12_0 : partClear curvePos 146 12 8388608 runsPos = true := by
  decide +kernel
theorem pos146_12_4194304 : partClear curvePos 146 12 12582912 runsPos = true := by
  decide +kernel

end AsIf.Rsqrt1p
