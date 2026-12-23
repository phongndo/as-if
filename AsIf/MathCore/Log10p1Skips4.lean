import AsIf.MathCore.Log10p1Runs

/-! The listed inputs of the sweeps near 0, part 4. -/

namespace AsIf.Log10p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem skips40P : skipsWith (pieces 40 false) false = true := by decide +kernel
theorem skips40N : skipsWith (pieces 40 true) true = true := by decide +kernel
theorem skips41P : skipsWith (pieces 41 false) false = true := by decide +kernel
theorem skips41N : skipsWith (pieces 41 true) true = true := by decide +kernel
theorem skips42P : skipsWith (pieces 42 false) false = true := by decide +kernel
theorem skips42N : skipsWith (pieces 42 true) true = true := by decide +kernel
theorem skips43P : skipsWith (pieces 43 false) false = true := by decide +kernel
theorem skips43N : skipsWith (pieces 43 true) true = true := by decide +kernel
theorem skips44P : skipsWith (pieces 44 false) false = true := by decide +kernel
theorem skips44N : skipsWith (pieces 44 true) true = true := by decide +kernel
theorem skips45P : skipsWith (pieces 45 false) false = true := by decide +kernel
theorem skips45N : skipsWith (pieces 45 true) true = true := by decide +kernel
theorem skips46P : skipsWith (pieces 46 false) false = true := by decide +kernel
theorem skips46N : skipsWith (pieces 46 true) true = true := by decide +kernel
theorem skips47P : skipsWith (pieces 47 false) false = true := by decide +kernel
theorem skips47N : skipsWith (pieces 47 true) true = true := by decide +kernel
theorem skips48P : skipsWith (pieces 48 false) false = true := by decide +kernel
theorem skips48N : skipsWith (pieces 48 true) true = true := by decide +kernel
theorem skips49P : skipsWith (pieces 49 false) false = true := by decide +kernel
theorem skips49N : skipsWith (pieces 49 true) true = true := by decide +kernel
theorem skips50P : skipsWith (pieces 50 false) false = true := by decide +kernel
theorem skips50N : skipsWith (pieces 50 true) true = true := by decide +kernel
theorem skips51P : skipsWith (pieces 51 false) false = true := by decide +kernel
theorem skips51N : skipsWith (pieces 51 true) true = true := by decide +kernel

end AsIf.Log10p1
