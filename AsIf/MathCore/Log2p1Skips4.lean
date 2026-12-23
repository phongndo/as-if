import AsIf.MathCore.Log2p1Pieces

/-! The listed inputs near 0. -/

namespace AsIf.Log2p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem skips40 : (skipRuns 40 false && skipRuns 40 true) = true := by decide +kernel
theorem skips41 : (skipRuns 41 false && skipRuns 41 true) = true := by decide +kernel
theorem skips42 : (skipRuns 42 false && skipRuns 42 true) = true := by decide +kernel
theorem skips43 : (skipRuns 43 false && skipRuns 43 true) = true := by decide +kernel
theorem skips44 : (skipRuns 44 false && skipRuns 44 true) = true := by decide +kernel
theorem skips45 : (skipRuns 45 false && skipRuns 45 true) = true := by decide +kernel
theorem skips46 : (skipRuns 46 false && skipRuns 46 true) = true := by decide +kernel
theorem skips47 : (skipRuns 47 false && skipRuns 47 true) = true := by decide +kernel
theorem skips48 : (skipRuns 48 false && skipRuns 48 true) = true := by decide +kernel
theorem skips49 : (skipRuns 49 false && skipRuns 49 true) = true := by decide +kernel
theorem skips50 : (skipRuns 50 false && skipRuns 50 true) = true := by decide +kernel
theorem skips51 : (skipRuns 51 false && skipRuns 51 true) = true := by decide +kernel

end AsIf.Log2p1
