import AsIf.MathCore.ErfcfRuns

namespace AsIf.Erfc
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem tail_clear0 : tailClear 0 = true := by decide +kernel
theorem tail_clear1 : tailClear 1 = true := by decide +kernel
theorem tail_clear2 : tailClear 2 = true := by decide +kernel
theorem tail_clear3 : tailClear 3 = true := by decide +kernel
theorem tail_clear4 : tailClear 4 = true := by decide +kernel
theorem tail_clear5 : tailClear 5 = true := by decide +kernel
theorem tail_clear6 : tailClear 6 = true := by decide +kernel
theorem tail_clear7 : tailClear 7 = true := by decide +kernel
theorem tail_clear8 : tailClear 8 = true := by decide +kernel
theorem tail_clear9 : tailClear 9 = true := by decide +kernel
theorem tail_clear10 : tailClear 10 = true := by decide +kernel
theorem tail_clear11 : tailClear 11 = true := by decide +kernel

end AsIf.Erfc
