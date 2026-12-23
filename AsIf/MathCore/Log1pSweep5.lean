import AsIf.MathCore.Log1pRuns

/-! The sweeps near 0, part 5. -/

namespace AsIf.Log1p

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear16P : clearWith (pieces 16 false) 16 false = true := by decide +kernel
theorem clear16N : clearWith (pieces 16 true) 16 true = true := by decide +kernel
theorem clear17P : clearWith (pieces 17 false) 17 false = true := by decide +kernel
theorem clear17N : clearWith (pieces 17 true) 17 true = true := by decide +kernel
theorem clear18P : clearWith (pieces 18 false) 18 false = true := by decide +kernel
theorem clear18N : clearWith (pieces 18 true) 18 true = true := by decide +kernel

end AsIf.Log1p
