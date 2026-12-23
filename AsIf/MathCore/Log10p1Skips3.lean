import AsIf.MathCore.Log10p1Runs

/-! The listed inputs of the sweeps near 0, part 3. -/

namespace AsIf.Log10p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem skips28P : skipsWith (pieces 28 false) false = true := by decide +kernel
theorem skips28N : skipsWith (pieces 28 true) true = true := by decide +kernel
theorem skips29P : skipsWith (pieces 29 false) false = true := by decide +kernel
theorem skips29N : skipsWith (pieces 29 true) true = true := by decide +kernel
theorem skips30P : skipsWith (pieces 30 false) false = true := by decide +kernel
theorem skips30N : skipsWith (pieces 30 true) true = true := by decide +kernel
theorem skips31P : skipsWith (pieces 31 false) false = true := by decide +kernel
theorem skips31N : skipsWith (pieces 31 true) true = true := by decide +kernel
theorem skips32P : skipsWith (pieces 32 false) false = true := by decide +kernel
theorem skips32N : skipsWith (pieces 32 true) true = true := by decide +kernel
theorem skips33P : skipsWith (pieces 33 false) false = true := by decide +kernel
theorem skips33N : skipsWith (pieces 33 true) true = true := by decide +kernel
theorem skips34P : skipsWith (pieces 34 false) false = true := by decide +kernel
theorem skips34N : skipsWith (pieces 34 true) true = true := by decide +kernel
theorem skips35P : skipsWith (pieces 35 false) false = true := by decide +kernel
theorem skips35N : skipsWith (pieces 35 true) true = true := by decide +kernel
theorem skips36P : skipsWith (pieces 36 false) false = true := by decide +kernel
theorem skips36N : skipsWith (pieces 36 true) true = true := by decide +kernel
theorem skips37P : skipsWith (pieces 37 false) false = true := by decide +kernel
theorem skips37N : skipsWith (pieces 37 true) true = true := by decide +kernel
theorem skips38P : skipsWith (pieces 38 false) false = true := by decide +kernel
theorem skips38N : skipsWith (pieces 38 true) true = true := by decide +kernel
theorem skips39P : skipsWith (pieces 39 false) false = true := by decide +kernel
theorem skips39N : skipsWith (pieces 39 true) true = true := by decide +kernel

end AsIf.Log10p1
