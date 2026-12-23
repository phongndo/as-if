import AsIf.MathCore.Log10p1Runs

/-! The sweeps near 0, part 8. -/

namespace AsIf.Log10p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear21P : clearWith (pieces 21 false) 21 false = true := by decide +kernel
theorem clear21N : clearWith (pieces 21 true) 21 true = true := by decide +kernel
theorem clear22P : clearWith (pieces 22 false) 22 false = true := by decide +kernel
theorem clear22N : clearWith (pieces 22 true) 22 true = true := by decide +kernel
theorem clear23P : clearWith (pieces 23 false) 23 false = true := by decide +kernel
theorem clear23N : clearWith (pieces 23 true) 23 true = true := by decide +kernel

end AsIf.Log10p1
