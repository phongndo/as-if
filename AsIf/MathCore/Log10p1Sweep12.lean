import AsIf.MathCore.Log10p1Runs

/-! The sweeps near 0, part 12. -/

namespace AsIf.Log10p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear33P : clearWith (pieces 33 false) 33 false = true := by decide +kernel
theorem clear33N : clearWith (pieces 33 true) 33 true = true := by decide +kernel
theorem clear34P : clearWith (pieces 34 false) 34 false = true := by decide +kernel
theorem clear34N : clearWith (pieces 34 true) 34 true = true := by decide +kernel
theorem clear35P : clearWith (pieces 35 false) 35 false = true := by decide +kernel
theorem clear35N : clearWith (pieces 35 true) 35 true = true := by decide +kernel

end AsIf.Log10p1
