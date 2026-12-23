import AsIf.MathCore.Log10p1Runs

/-! The listed inputs of the sweeps near 0, part 1. -/

namespace AsIf.Log10p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem skips4P : skipsWith (pieces 4 false) false = true := by decide +kernel
theorem skips4N : skipsWith (pieces 4 true) true = true := by decide +kernel
theorem skips5P : skipsWith (pieces 5 false) false = true := by decide +kernel
theorem skips5N : skipsWith (pieces 5 true) true = true := by decide +kernel
theorem skips6P : skipsWith (pieces 6 false) false = true := by decide +kernel
theorem skips6N : skipsWith (pieces 6 true) true = true := by decide +kernel
theorem skips7P : skipsWith (pieces 7 false) false = true := by decide +kernel
theorem skips7N : skipsWith (pieces 7 true) true = true := by decide +kernel
theorem skips8P : skipsWith (pieces 8 false) false = true := by decide +kernel
theorem skips8N : skipsWith (pieces 8 true) true = true := by decide +kernel
theorem skips9P : skipsWith (pieces 9 false) false = true := by decide +kernel
theorem skips9N : skipsWith (pieces 9 true) true = true := by decide +kernel
theorem skips10P : skipsWith (pieces 10 false) false = true := by decide +kernel
theorem skips10N : skipsWith (pieces 10 true) true = true := by decide +kernel
theorem skips11P : skipsWith (pieces 11 false) false = true := by decide +kernel
theorem skips11N : skipsWith (pieces 11 true) true = true := by decide +kernel
theorem skips12P : skipsWith (pieces 12 false) false = true := by decide +kernel
theorem skips12N : skipsWith (pieces 12 true) true = true := by decide +kernel
theorem skips13P : skipsWith (pieces 13 false) false = true := by decide +kernel
theorem skips13N : skipsWith (pieces 13 true) true = true := by decide +kernel
theorem skips14P : skipsWith (pieces 14 false) false = true := by decide +kernel
theorem skips14N : skipsWith (pieces 14 true) true = true := by decide +kernel
theorem skips15P : skipsWith (pieces 15 false) false = true := by decide +kernel
theorem skips15N : skipsWith (pieces 15 true) true = true := by decide +kernel

end AsIf.Log10p1
