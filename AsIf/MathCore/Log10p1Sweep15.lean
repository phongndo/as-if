import AsIf.MathCore.Log10p1Runs

/-! The sweeps near 0, part 15. -/

namespace AsIf.Log10p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear42P : clearWith (pieces 42 false) 42 false = true := by decide +kernel
theorem clear42N : clearWith (pieces 42 true) 42 true = true := by decide +kernel
theorem clear43P : clearWith (pieces 43 false) 43 false = true := by decide +kernel
theorem clear43N : clearWith (pieces 43 true) 43 true = true := by decide +kernel
theorem clear44P : clearWith (pieces 44 false) 44 false = true := by decide +kernel
theorem clear44N : clearWith (pieces 44 true) 44 true = true := by decide +kernel

end AsIf.Log10p1
