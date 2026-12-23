import AsIf.MathCore.Log1pRuns

/-! The sweeps near 0, part 3. -/

namespace AsIf.Log1p

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear10P : clearWith (pieces 10 false) 10 false = true := by decide +kernel
theorem clear10N : clearWith (pieces 10 true) 10 true = true := by decide +kernel
theorem clear11P : clearWith (pieces 11 false) 11 false = true := by decide +kernel
theorem clear11N : clearWith (pieces 11 true) 11 true = true := by decide +kernel
theorem clear12P : clearWith (pieces 12 false) 12 false = true := by decide +kernel
theorem clear12N : clearWith (pieces 12 true) 12 true = true := by decide +kernel

end AsIf.Log1p
