import AsIf.MathCore.Log10p1Runs

/-! The sweeps near 0, part 17. -/

namespace AsIf.Log10p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear48P : clearWith (pieces 48 false) 48 false = true := by decide +kernel
theorem clear48N : clearWith (pieces 48 true) 48 true = true := by decide +kernel
theorem clear49P : clearWith (pieces 49 false) 49 false = true := by decide +kernel
theorem clear49N : clearWith (pieces 49 true) 49 true = true := by decide +kernel
theorem clear50P : clearWith (pieces 50 false) 50 false = true := by decide +kernel
theorem clear50N : clearWith (pieces 50 true) 50 true = true := by decide +kernel

end AsIf.Log10p1
