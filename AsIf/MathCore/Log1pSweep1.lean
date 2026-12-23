import AsIf.MathCore.Log1pRuns

/-! The sweeps near 0, part 1. -/

namespace AsIf.Log1p

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear4P : clearWith (pieces 4 false) 4 false = true := by decide +kernel
theorem clear4N : clearWith (pieces 4 true) 4 true = true := by decide +kernel
theorem clear5P : clearWith (pieces 5 false) 5 false = true := by decide +kernel
theorem clear5N : clearWith (pieces 5 true) 5 true = true := by decide +kernel
theorem clear6P : clearWith (pieces 6 false) 6 false = true := by decide +kernel
theorem clear6N : clearWith (pieces 6 true) 6 true = true := by decide +kernel

end AsIf.Log1p
