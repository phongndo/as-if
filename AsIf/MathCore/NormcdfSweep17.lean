import AsIf.MathCore.NormcdfRuns

namespace AsIf.Ncdf
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem tail_clear3 : tailClear 3 = true := by decide +kernel
theorem tail_clear4 : tailClear 4 = true := by decide +kernel

end AsIf.Ncdf
