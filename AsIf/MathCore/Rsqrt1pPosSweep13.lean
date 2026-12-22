import AsIf.MathCore.Rsqrt1p

/-! The sweeps of `1/sqrt(1+x)` for a positive `x`. One run in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Rsqrt1p
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem pos181_12_0 : partClear curvePos 181 12 8388608 runsPos = true := by
  decide +kernel
theorem pos181_12_4194304 : partClear curvePos 181 12 12582912 runsPos = true := by
  decide +kernel
theorem pos182_12_0 : partClear curvePos 182 12 8388608 runsPos = true := by
  decide +kernel
theorem pos182_12_4194304 : partClear curvePos 182 12 12582912 runsPos = true := by
  decide +kernel
theorem pos183_12_0 : partClear curvePos 183 12 8388608 runsPos = true := by
  decide +kernel
theorem pos183_12_4194304 : partClear curvePos 183 12 12582912 runsPos = true := by
  decide +kernel

end AsIf.Rsqrt1p
