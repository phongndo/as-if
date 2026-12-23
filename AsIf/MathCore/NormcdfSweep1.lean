import AsIf.MathCore.NormcdfRuns

namespace AsIf.Ncdf
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem side_clear0 : sideClear 0 = true := by decide +kernel
theorem side_clear1 : sideClear 1 = true := by decide +kernel
theorem side_clear2 : sideClear 2 = true := by decide +kernel
theorem side_clear3 : sideClear 3 = true := by decide +kernel
theorem side_clear4 : sideClear 4 = true := by decide +kernel
theorem side_clear5 : sideClear 5 = true := by decide +kernel
theorem side_clear6 : sideClear 6 = true := by decide +kernel

end AsIf.Ncdf
