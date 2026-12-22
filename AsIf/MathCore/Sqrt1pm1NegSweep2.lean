import AsIf.MathCore.Sqrt1pm1

/-! The sweeps of `sqrt(1+x)-1` for a negative `x`. One binade in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Sqrt1pm1
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem neg126_11 : curveClear curveNeg 126 11 runsNeg = true := by decide +kernel
theorem neg126_10 : curveClear curveNeg 126 10 runsNeg = true := by decide +kernel
theorem neg126_9 : curveClear curveNeg 126 9 runsNeg = true := by decide +kernel
theorem neg126_8 : curveClear curveNeg 126 8 runsNeg = true := by decide +kernel
theorem neg126_7 : curveClear curveNeg 126 7 runsNeg = true := by decide +kernel
theorem neg126_6 : curveClear curveNeg 126 6 runsNeg = true := by decide +kernel
theorem neg126_5 : curveClear curveNeg 126 5 runsNeg = true := by decide +kernel
theorem neg126_4 : curveClear curveNeg 126 4 runsNeg = true := by decide +kernel
theorem neg126_3 : curveClear curveNeg 126 3 runsNeg = true := by decide +kernel
theorem neg126_2 : curveClear curveNeg 126 2 runsNeg = true := by decide +kernel
theorem neg126_1 : curveClear curveNeg 126 1 runsNeg = true := by decide +kernel

end AsIf.Sqrt1pm1
