import AsIf.MathCore.Rsqrt1p

/-! The sweeps of `1/sqrt(1+x)` for a negative `x`. One run in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Rsqrt1p
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem neg126_0_8388353 : partClear curveNeg 126 0 16776961 runsNeg = true := by
  decide +kernel
theorem neg126_0_8388481 : partClear curveNeg 126 0 16777089 runsNeg = true := by
  decide +kernel
theorem neg126_0_8388545 : partClear curveNeg 126 0 16777153 runsNeg = true := by
  decide +kernel
theorem neg126_0_8388577 : partClear curveNeg 126 0 16777185 runsNeg = true := by
  decide +kernel
theorem neg126_0_8388593 : partClear curveNeg 126 0 16777201 runsNeg = true := by
  decide +kernel
theorem neg126_0_8388601 : partClear curveNeg 126 0 16777209 runsNeg = true := by
  decide +kernel
theorem neg126_0_8388605 : partClear curveNeg 126 0 16777213 runsNeg = true := by
  decide +kernel
theorem neg126_0_8388607 : partClear curveNeg 126 0 16777215 runsNeg = true := by
  decide +kernel

end AsIf.Rsqrt1p
