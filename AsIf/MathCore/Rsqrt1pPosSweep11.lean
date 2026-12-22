import AsIf.MathCore.Rsqrt1p

/-! The sweeps of `1/sqrt(1+x)` for a positive `x`. One run in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Rsqrt1p
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem pos167_12_0 : partClear curvePos 167 12 8388608 runsPos = true := by
  decide +kernel
theorem pos167_12_4194304 : partClear curvePos 167 12 12582912 runsPos = true := by
  decide +kernel
theorem pos168_12_0 : partClear curvePos 168 12 8388608 runsPos = true := by
  decide +kernel
theorem pos168_12_4194304 : partClear curvePos 168 12 12582912 runsPos = true := by
  decide +kernel
theorem pos169_12_0 : partClear curvePos 169 12 8388608 runsPos = true := by
  decide +kernel
theorem pos169_12_4194304 : partClear curvePos 169 12 12582912 runsPos = true := by
  decide +kernel
theorem pos170_12_0 : partClear curvePos 170 12 8388608 runsPos = true := by
  decide +kernel
theorem pos170_12_4194304 : partClear curvePos 170 12 12582912 runsPos = true := by
  decide +kernel
theorem pos171_12_0 : partClear curvePos 171 12 8388608 runsPos = true := by
  decide +kernel
theorem pos171_12_4194304 : partClear curvePos 171 12 12582912 runsPos = true := by
  decide +kernel
theorem pos172_12_0 : partClear curvePos 172 12 8388608 runsPos = true := by
  decide +kernel
theorem pos172_12_4194304 : partClear curvePos 172 12 12582912 runsPos = true := by
  decide +kernel
theorem pos173_12_0 : partClear curvePos 173 12 8388608 runsPos = true := by
  decide +kernel
theorem pos173_12_4194304 : partClear curvePos 173 12 12582912 runsPos = true := by
  decide +kernel

end AsIf.Rsqrt1p
