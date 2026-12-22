import AsIf.MathCore.Rsqrt1p

/-! The sweeps of `1/sqrt(1+x)` for `2^57 ≤ x < 2^59`. One run in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Rsqrt1p
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem tail184_12_0 : partClear curvePos 184 12 8388608 runsTail = true := by
  decide +kernel
theorem tail184_12_4194304 : partClear curvePos 184 12 12582912 runsTail = true := by
  decide +kernel
theorem tail185_12_0 : partClear curvePos 185 12 8388608 runsTail = true := by
  decide +kernel
theorem tail185_12_4194304 : partClear curvePos 185 12 12582912 runsTail = true := by
  decide +kernel

end AsIf.Rsqrt1p
