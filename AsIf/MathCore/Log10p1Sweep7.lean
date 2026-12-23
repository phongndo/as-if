import AsIf.MathCore.Log10p1Runs

/-! The sweeps near 0, part 7. -/

namespace AsIf.Log10p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear18P : clearWith (pieces 18 false) 18 false = true := by decide +kernel
theorem clear18N : clearWith (pieces 18 true) 18 true = true := by decide +kernel
theorem clear19P : clearWith (pieces 19 false) 19 false = true := by decide +kernel
theorem clear19N : clearWith (pieces 19 true) 19 true = true := by decide +kernel
theorem clear20P : clearWith (pieces 20 false) 20 false = true := by decide +kernel
theorem clear20N : clearWith (pieces 20 true) 20 true = true := by decide +kernel

end AsIf.Log10p1
