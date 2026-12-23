import AsIf.MathCore.Log10p1Runs

/-! The sweeps near 0, part 9. -/

namespace AsIf.Log10p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear24P : clearWith (pieces 24 false) 24 false = true := by decide +kernel
theorem clear24N : clearWith (pieces 24 true) 24 true = true := by decide +kernel
theorem clear25P : clearWith (pieces 25 false) 25 false = true := by decide +kernel
theorem clear25N : clearWith (pieces 25 true) 25 true = true := by decide +kernel
theorem clear26P : clearWith (pieces 26 false) 26 false = true := by decide +kernel
theorem clear26N : clearWith (pieces 26 true) 26 true = true := by decide +kernel

end AsIf.Log10p1
