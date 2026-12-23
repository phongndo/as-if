import AsIf.MathCore.NormcdfRuns

namespace AsIf.Ncdf
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem tail_clear0 : tailClear 0 = true := by decide +kernel
theorem tail_clear1 : tailClear 1 = true := by decide +kernel
theorem tail_clear2 : tailClear 2 = true := by decide +kernel

end AsIf.Ncdf
