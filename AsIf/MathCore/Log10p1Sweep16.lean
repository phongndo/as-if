import AsIf.MathCore.Log10p1Runs

/-! The sweeps near 0, part 16. -/

namespace AsIf.Log10p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem clear45P : clearWith (pieces 45 false) 45 false = true := by decide +kernel
theorem clear45N : clearWith (pieces 45 true) 45 true = true := by decide +kernel
theorem clear46P : clearWith (pieces 46 false) 46 false = true := by decide +kernel
theorem clear46N : clearWith (pieces 46 true) 46 true = true := by decide +kernel
theorem clear47P : clearWith (pieces 47 false) 47 false = true := by decide +kernel
theorem clear47N : clearWith (pieces 47 true) 47 true = true := by decide +kernel

end AsIf.Log10p1
