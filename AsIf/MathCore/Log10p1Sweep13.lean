import AsIf.MathCore.Log10p1Runs

/-! The sweeps near 0, part 13. -/

namespace AsIf.Log10p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear36P : clearWith (pieces 36 false) 36 false = true := by decide +kernel
theorem clear36N : clearWith (pieces 36 true) 36 true = true := by decide +kernel
theorem clear37P : clearWith (pieces 37 false) 37 false = true := by decide +kernel
theorem clear37N : clearWith (pieces 37 true) 37 true = true := by decide +kernel
theorem clear38P : clearWith (pieces 38 false) 38 false = true := by decide +kernel
theorem clear38N : clearWith (pieces 38 true) 38 true = true := by decide +kernel

end AsIf.Log10p1
