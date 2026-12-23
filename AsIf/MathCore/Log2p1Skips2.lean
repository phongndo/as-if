import AsIf.MathCore.Log2p1Pieces

/-! The listed inputs near 0. -/

namespace AsIf.Log2p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem skips16 : (skipRuns 16 false && skipRuns 16 true) = true := by decide +kernel
theorem skips17 : (skipRuns 17 false && skipRuns 17 true) = true := by decide +kernel
theorem skips18 : (skipRuns 18 false && skipRuns 18 true) = true := by decide +kernel
theorem skips19 : (skipRuns 19 false && skipRuns 19 true) = true := by decide +kernel
theorem skips20 : (skipRuns 20 false && skipRuns 20 true) = true := by decide +kernel
theorem skips21 : (skipRuns 21 false && skipRuns 21 true) = true := by decide +kernel
theorem skips22 : (skipRuns 22 false && skipRuns 22 true) = true := by decide +kernel
theorem skips23 : (skipRuns 23 false && skipRuns 23 true) = true := by decide +kernel
theorem skips24 : (skipRuns 24 false && skipRuns 24 true) = true := by decide +kernel
theorem skips25 : (skipRuns 25 false && skipRuns 25 true) = true := by decide +kernel
theorem skips26 : (skipRuns 26 false && skipRuns 26 true) = true := by decide +kernel
theorem skips27 : (skipRuns 27 false && skipRuns 27 true) = true := by decide +kernel

end AsIf.Log2p1
