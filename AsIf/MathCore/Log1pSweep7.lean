import AsIf.MathCore.Log1pRuns

/-! The sweeps near 0, part 7. -/

namespace AsIf.Log1p

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear22P : clearWith (pieces 22 false) 22 false = true := by decide +kernel
theorem clear22N : clearWith (pieces 22 true) 22 true = true := by decide +kernel
theorem clear23P : clearWith (pieces 23 false) 23 false = true := by decide +kernel
theorem clear23N : clearWith (pieces 23 true) 23 true = true := by decide +kernel
theorem clear24P : clearWith (pieces 24 false) 24 false = true := by decide +kernel
theorem clear24N : clearWith (pieces 24 true) 24 true = true := by decide +kernel

end AsIf.Log1p
