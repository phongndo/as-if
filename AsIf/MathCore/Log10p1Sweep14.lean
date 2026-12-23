import AsIf.MathCore.Log10p1Runs

/-! The sweeps near 0, part 14. -/

namespace AsIf.Log10p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear39P : clearWith (pieces 39 false) 39 false = true := by decide +kernel
theorem clear39N : clearWith (pieces 39 true) 39 true = true := by decide +kernel
theorem clear40P : clearWith (pieces 40 false) 40 false = true := by decide +kernel
theorem clear40N : clearWith (pieces 40 true) 40 true = true := by decide +kernel
theorem clear41P : clearWith (pieces 41 false) 41 false = true := by decide +kernel
theorem clear41N : clearWith (pieces 41 true) 41 true = true := by decide +kernel

end AsIf.Log10p1
