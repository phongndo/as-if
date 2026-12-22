import AsIf.MathCore.Hypot1

/-! The sweeps of `sqrt(1+x^2)`. One binade in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Hypot1
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem clear130_15 : curveClear curve 130 15 runs = true := by decide +kernel
theorem clear131_14 : curveClear curve 131 14 runs = true := by decide +kernel
theorem clear131_13 : curveClear curve 131 13 runs = true := by decide +kernel
theorem clear132_14 : curveClear curve 132 14 runs = true := by decide +kernel
theorem clear132_11 : curveClear curve 132 11 runs = true := by decide +kernel
theorem clear133_15 : curveClear curve 133 15 runs = true := by decide +kernel
theorem clear133_9 : curveClear curve 133 9 runs = true := by decide +kernel
theorem clear134_15 : curveClear curve 134 15 runs = true := by decide +kernel
theorem clear134_7 : curveClear curve 134 7 runs = true := by decide +kernel
theorem clear135_15 : curveClear curve 135 15 runs = true := by decide +kernel
theorem clear135_5 : curveClear curve 135 5 runs = true := by decide +kernel
theorem clear136_15 : curveClear curve 136 15 runs = true := by decide +kernel
theorem clear136_3 : curveClear curve 136 3 runs = true := by decide +kernel
theorem clear137_15 : curveClear curve 137 15 runs = true := by decide +kernel
theorem clear137_1 : curveClear curve 137 1 runs = true := by decide +kernel
theorem clear138_15 : curveClear curve 138 15 runs = true := by decide +kernel

end AsIf.Hypot1
