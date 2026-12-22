import AsIf.MathCore.Rsqrt1p

/-! The sweeps of `1/sqrt(1+x)` for a positive `x`. One run in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Rsqrt1p
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem pos160_12_0 : partClear curvePos 160 12 8388608 runsPos = true := by
  decide +kernel
theorem pos160_12_4194304 : partClear curvePos 160 12 12582912 runsPos = true := by
  decide +kernel
theorem pos161_12_0 : partClear curvePos 161 12 8388608 runsPos = true := by
  decide +kernel
theorem pos161_12_4194304 : partClear curvePos 161 12 12582912 runsPos = true := by
  decide +kernel
theorem pos162_12_0 : partClear curvePos 162 12 8388608 runsPos = true := by
  decide +kernel
theorem pos162_12_4194304 : partClear curvePos 162 12 12582912 runsPos = true := by
  decide +kernel
theorem pos163_12_0 : partClear curvePos 163 12 8388608 runsPos = true := by
  decide +kernel
theorem pos163_12_4194304 : partClear curvePos 163 12 12582912 runsPos = true := by
  decide +kernel
theorem pos164_12_0 : partClear curvePos 164 12 8388608 runsPos = true := by
  decide +kernel
theorem pos164_12_4194304 : partClear curvePos 164 12 12582912 runsPos = true := by
  decide +kernel
theorem pos165_12_0 : partClear curvePos 165 12 8388608 runsPos = true := by
  decide +kernel
theorem pos165_12_4194304 : partClear curvePos 165 12 12582912 runsPos = true := by
  decide +kernel
theorem pos166_12_0 : partClear curvePos 166 12 8388608 runsPos = true := by
  decide +kernel
theorem pos166_12_4194304 : partClear curvePos 166 12 12582912 runsPos = true := by
  decide +kernel

end AsIf.Rsqrt1p
