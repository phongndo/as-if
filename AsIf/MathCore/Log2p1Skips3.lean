import AsIf.MathCore.Log2p1Pieces

/-! The listed inputs near 0. -/

namespace AsIf.Log2p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem skips28 : (skipRuns 28 false && skipRuns 28 true) = true := by decide +kernel
theorem skips29 : (skipRuns 29 false && skipRuns 29 true) = true := by decide +kernel
theorem skips30 : (skipRuns 30 false && skipRuns 30 true) = true := by decide +kernel
theorem skips31 : (skipRuns 31 false && skipRuns 31 true) = true := by decide +kernel
theorem skips32 : (skipRuns 32 false && skipRuns 32 true) = true := by decide +kernel
theorem skips33 : (skipRuns 33 false && skipRuns 33 true) = true := by decide +kernel
theorem skips34 : (skipRuns 34 false && skipRuns 34 true) = true := by decide +kernel
theorem skips35 : (skipRuns 35 false && skipRuns 35 true) = true := by decide +kernel
theorem skips36 : (skipRuns 36 false && skipRuns 36 true) = true := by decide +kernel
theorem skips37 : (skipRuns 37 false && skipRuns 37 true) = true := by decide +kernel
theorem skips38 : (skipRuns 38 false && skipRuns 38 true) = true := by decide +kernel
theorem skips39 : (skipRuns 39 false && skipRuns 39 true) = true := by decide +kernel

end AsIf.Log2p1
