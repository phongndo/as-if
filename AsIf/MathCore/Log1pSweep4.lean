import AsIf.MathCore.Log1pRuns

/-! The sweeps near 0, part 4. -/

namespace AsIf.Log1p

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear13P : clearWith (pieces 13 false) 13 false = true := by decide +kernel
theorem clear13N : clearWith (pieces 13 true) 13 true = true := by decide +kernel
theorem clear14P : clearWith (pieces 14 false) 14 false = true := by decide +kernel
theorem clear14N : clearWith (pieces 14 true) 14 true = true := by decide +kernel
theorem clear15P : clearWith (pieces 15 false) 15 false = true := by decide +kernel
theorem clear15N : clearWith (pieces 15 true) 15 true = true := by decide +kernel

end AsIf.Log1p
