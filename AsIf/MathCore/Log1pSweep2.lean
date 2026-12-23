import AsIf.MathCore.Log1pRuns

/-! The sweeps near 0, part 2. -/

namespace AsIf.Log1p

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear7P : clearWith (pieces 7 false) 7 false = true := by decide +kernel
theorem clear7N : clearWith (pieces 7 true) 7 true = true := by decide +kernel
theorem clear8P : clearWith (pieces 8 false) 8 false = true := by decide +kernel
theorem clear8N : clearWith (pieces 8 true) 8 true = true := by decide +kernel
theorem clear9P : clearWith (pieces 9 false) 9 false = true := by decide +kernel
theorem clear9N : clearWith (pieces 9 true) 9 true = true := by decide +kernel

end AsIf.Log1p
