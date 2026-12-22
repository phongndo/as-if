import AsIf.MathCore.Hypot1

/-! The sweeps of `sqrt(1+x^2)`. One binade in each theorem, to bound the memory
of the kernel. -/

namespace AsIf.Hypot1
open Alg

set_option Elab.async false
set_option maxRecDepth 4000

theorem clear114_15 : curveClear curve 114 15 runs = true := by decide +kernel
theorem clear115_15 : curveClear curve 115 15 runs = true := by decide +kernel
theorem clear116_15 : curveClear curve 116 15 runs = true := by decide +kernel
theorem clear117_15 : curveClear curve 117 15 runs = true := by decide +kernel
theorem clear118_15 : curveClear curve 118 15 runs = true := by decide +kernel
theorem clear119_15 : curveClear curve 119 15 runs = true := by decide +kernel
theorem clear120_15 : curveClear curve 120 15 runs = true := by decide +kernel
theorem clear121_15 : curveClear curve 121 15 runs = true := by decide +kernel
theorem clear122_15 : curveClear curve 122 15 runs = true := by decide +kernel
theorem clear123_15 : curveClear curve 123 15 runs = true := by decide +kernel
theorem clear124_15 : curveClear curve 124 15 runs = true := by decide +kernel
theorem clear125_14 : curveClear curve 125 14 runs = true := by decide +kernel
theorem clear126_13 : curveClear curve 126 13 runs = true := by decide +kernel
theorem clear127_12 : curveClear curve 127 12 runs = true := by decide +kernel
theorem clear127_13 : curveClear curve 127 13 runs = true := by decide +kernel
theorem clear128_12 : curveClear curve 128 12 runs = true := by decide +kernel
theorem clear128_14 : curveClear curve 128 14 runs = true := by decide +kernel
theorem clear129_13 : curveClear curve 129 13 runs = true := by decide +kernel
theorem clear129_14 : curveClear curve 129 14 runs = true := by decide +kernel
theorem clear130_13 : curveClear curve 130 13 runs = true := by decide +kernel

end AsIf.Hypot1
