import AsIf.MathCore.Log1pRuns

/-! The sweeps near 0, part 6. -/

namespace AsIf.Log1p

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear19P : clearWith (pieces 19 false) 19 false = true := by decide +kernel
theorem clear19N : clearWith (pieces 19 true) 19 true = true := by decide +kernel
theorem clear20P : clearWith (pieces 20 false) 20 false = true := by decide +kernel
theorem clear20N : clearWith (pieces 20 true) 20 true = true := by decide +kernel
theorem clear21P : clearWith (pieces 21 false) 21 false = true := by decide +kernel
theorem clear21N : clearWith (pieces 21 true) 21 true = true := by decide +kernel

end AsIf.Log1p
