import AsIf.MathCore.Log2p1Pieces

/-! The listed inputs near 0. -/

namespace AsIf.Log2p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem skips4 : (skipRuns 4 false && skipRuns 4 true) = true := by decide +kernel
theorem skips5 : (skipRuns 5 false && skipRuns 5 true) = true := by decide +kernel
theorem skips6 : (skipRuns 6 false && skipRuns 6 true) = true := by decide +kernel
theorem skips7 : (skipRuns 7 false && skipRuns 7 true) = true := by decide +kernel
theorem skips8 : (skipRuns 8 false && skipRuns 8 true) = true := by decide +kernel
theorem skips9 : (skipRuns 9 false && skipRuns 9 true) = true := by decide +kernel
theorem skips10 : (skipRuns 10 false && skipRuns 10 true) = true := by decide +kernel
theorem skips11 : (skipRuns 11 false && skipRuns 11 true) = true := by decide +kernel
theorem skips12 : (skipRuns 12 false && skipRuns 12 true) = true := by decide +kernel
theorem skips13 : (skipRuns 13 false && skipRuns 13 true) = true := by decide +kernel
theorem skips14 : (skipRuns 14 false && skipRuns 14 true) = true := by decide +kernel
theorem skips15 : (skipRuns 15 false && skipRuns 15 true) = true := by decide +kernel

end AsIf.Log2p1
