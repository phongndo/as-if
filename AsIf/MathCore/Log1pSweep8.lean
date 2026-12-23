import AsIf.MathCore.Log1pRuns

/-! The sweeps near 0, part 8. -/

namespace AsIf.Log1p

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear25P : clearWith (pieces 25 false) 25 false = true := by decide +kernel
theorem clear25N : clearWith (pieces 25 true) 25 true = true := by decide +kernel

end AsIf.Log1p
