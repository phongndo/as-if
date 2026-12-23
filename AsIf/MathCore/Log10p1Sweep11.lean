import AsIf.MathCore.Log10p1Runs

/-! The sweeps near 0, part 11. -/

namespace AsIf.Log10p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear30P : clearWith (pieces 30 false) 30 false = true := by decide +kernel
theorem clear30N : clearWith (pieces 30 true) 30 true = true := by decide +kernel
theorem clear31P : clearWith (pieces 31 false) 31 false = true := by decide +kernel
theorem clear31N : clearWith (pieces 31 true) 31 true = true := by decide +kernel
theorem clear32P : clearWith (pieces 32 false) 32 false = true := by decide +kernel
theorem clear32N : clearWith (pieces 32 true) 32 true = true := by decide +kernel

end AsIf.Log10p1
