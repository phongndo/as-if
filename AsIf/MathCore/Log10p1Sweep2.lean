import AsIf.MathCore.Log10p1Runs

/-! The sweeps near 0, part 2. -/

namespace AsIf.Log10p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear6P : clearWith (pieces 6 false) 6 false = true := by decide +kernel
theorem clear6N : clearWith (pieces 6 true) 6 true = true := by decide +kernel
theorem clear7P : clearWith (pieces 7 false) 7 false = true := by decide +kernel
theorem clear7N : clearWith (pieces 7 true) 7 true = true := by decide +kernel

end AsIf.Log10p1
