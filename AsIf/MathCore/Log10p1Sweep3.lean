import AsIf.MathCore.Log10p1Runs

/-! The sweeps near 0, part 3. -/

namespace AsIf.Log10p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear8P : clearWith (pieces 8 false) 8 false = true := by decide +kernel
theorem clear8N : clearWith (pieces 8 true) 8 true = true := by decide +kernel
theorem clear9P : clearWith (pieces 9 false) 9 false = true := by decide +kernel
theorem clear9N : clearWith (pieces 9 true) 9 true = true := by decide +kernel

end AsIf.Log10p1
