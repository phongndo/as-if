import AsIf.MathCore.Log10p1Runs

/-! The sweeps near 0, part 4. -/

namespace AsIf.Log10p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear10P : clearWith (pieces 10 false) 10 false = true := by decide +kernel
theorem clear10N : clearWith (pieces 10 true) 10 true = true := by decide +kernel
theorem clear11P : clearWith (pieces 11 false) 11 false = true := by decide +kernel
theorem clear11N : clearWith (pieces 11 true) 11 true = true := by decide +kernel

end AsIf.Log10p1
