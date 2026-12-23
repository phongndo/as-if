import AsIf.MathCore.Log10p1Runs

/-! The listed inputs of the sweeps near 0, part 2. -/

namespace AsIf.Log10p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem skips16P : skipsWith (pieces 16 false) false = true := by decide +kernel
theorem skips16N : skipsWith (pieces 16 true) true = true := by decide +kernel
theorem skips17P : skipsWith (pieces 17 false) false = true := by decide +kernel
theorem skips17N : skipsWith (pieces 17 true) true = true := by decide +kernel
theorem skips18P : skipsWith (pieces 18 false) false = true := by decide +kernel
theorem skips18N : skipsWith (pieces 18 true) true = true := by decide +kernel
theorem skips19P : skipsWith (pieces 19 false) false = true := by decide +kernel
theorem skips19N : skipsWith (pieces 19 true) true = true := by decide +kernel
theorem skips20P : skipsWith (pieces 20 false) false = true := by decide +kernel
theorem skips20N : skipsWith (pieces 20 true) true = true := by decide +kernel
theorem skips21P : skipsWith (pieces 21 false) false = true := by decide +kernel
theorem skips21N : skipsWith (pieces 21 true) true = true := by decide +kernel
theorem skips22P : skipsWith (pieces 22 false) false = true := by decide +kernel
theorem skips22N : skipsWith (pieces 22 true) true = true := by decide +kernel
theorem skips23P : skipsWith (pieces 23 false) false = true := by decide +kernel
theorem skips23N : skipsWith (pieces 23 true) true = true := by decide +kernel
theorem skips24P : skipsWith (pieces 24 false) false = true := by decide +kernel
theorem skips24N : skipsWith (pieces 24 true) true = true := by decide +kernel
theorem skips25P : skipsWith (pieces 25 false) false = true := by decide +kernel
theorem skips25N : skipsWith (pieces 25 true) true = true := by decide +kernel
theorem skips26P : skipsWith (pieces 26 false) false = true := by decide +kernel
theorem skips26N : skipsWith (pieces 26 true) true = true := by decide +kernel
theorem skips27P : skipsWith (pieces 27 false) false = true := by decide +kernel
theorem skips27N : skipsWith (pieces 27 true) true = true := by decide +kernel

end AsIf.Log10p1
