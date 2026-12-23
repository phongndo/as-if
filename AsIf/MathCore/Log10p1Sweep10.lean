import AsIf.MathCore.Log10p1Runs

/-! The sweeps near 0, part 10. -/

namespace AsIf.Log10p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear27P : clearWith (pieces 27 false) 27 false = true := by decide +kernel
theorem clear27N : clearWith (pieces 27 true) 27 true = true := by decide +kernel
theorem clear28P : clearWith (pieces 28 false) 28 false = true := by decide +kernel
theorem clear28N : clearWith (pieces 28 true) 28 true = true := by decide +kernel
theorem clear29P : clearWith (pieces 29 false) 29 false = true := by decide +kernel
theorem clear29N : clearWith (pieces 29 true) 29 true = true := by decide +kernel

end AsIf.Log10p1
