import AsIf.MathCore.Log10p1Runs

/-! The sweeps near 0, part 6. -/

namespace AsIf.Log10p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear15P : clearWith (pieces 15 false) 15 false = true := by decide +kernel
theorem clear15N : clearWith (pieces 15 true) 15 true = true := by decide +kernel
theorem clear16P : clearWith (pieces 16 false) 16 false = true := by decide +kernel
theorem clear16N : clearWith (pieces 16 true) 16 true = true := by decide +kernel
theorem clear17P : clearWith (pieces 17 false) 17 false = true := by decide +kernel
theorem clear17N : clearWith (pieces 17 true) 17 true = true := by decide +kernel

end AsIf.Log10p1
