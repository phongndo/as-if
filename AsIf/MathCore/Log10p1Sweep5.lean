import AsIf.MathCore.Log10p1Runs

/-! The sweeps near 0, part 5. -/

namespace AsIf.Log10p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear12P : clearWith (pieces 12 false) 12 false = true := by decide +kernel
theorem clear12N : clearWith (pieces 12 true) 12 true = true := by decide +kernel
theorem clear13P : clearWith (pieces 13 false) 13 false = true := by decide +kernel
theorem clear13N : clearWith (pieces 13 true) 13 true = true := by decide +kernel
theorem clear14P : clearWith (pieces 14 false) 14 false = true := by decide +kernel
theorem clear14N : clearWith (pieces 14 true) 14 true = true := by decide +kernel

end AsIf.Log10p1
