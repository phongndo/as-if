import AsIf.MathCore.Log10p1Runs

/-! The sweeps near 0, part 1. -/

namespace AsIf.Log10p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear4P : clearWith (pieces 4 false) 4 false = true := by decide +kernel
theorem clear4N : clearWith (pieces 4 true) 4 true = true := by decide +kernel
theorem clear5P : clearWith (pieces 5 false) 5 false = true := by decide +kernel
theorem clear5N : clearWith (pieces 5 true) 5 true = true := by decide +kernel

end AsIf.Log10p1
