import AsIf.MathCore.Log10p1Runs

/-! The sweeps near 0, part 18. -/

namespace AsIf.Log10p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear51P : clearWith (pieces 51 false) 51 false = true := by decide +kernel
theorem clear51N : clearWith (pieces 51 true) 51 true = true := by decide +kernel

end AsIf.Log10p1
