import AsIf.MathCore.NormcdfRuns

namespace AsIf.Ncdf
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem side_clear95 : sideClear 95 = true := by decide +kernel
theorem side_clear96 : sideClear 96 = true := by decide +kernel
theorem side_clear97 : sideClear 97 = true := by decide +kernel

end AsIf.Ncdf
