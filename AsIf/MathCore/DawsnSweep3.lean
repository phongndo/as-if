import AsIf.MathCore.DawsnRuns

namespace AsIf.Dawsn
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem far_clear4 : farClears 4 = true := by decide +kernel
theorem far_clear5 : farClears 5 = true := by decide +kernel
theorem far_clear6 : farClears 6 = true := by decide +kernel
theorem far_clear7 : farClears 7 = true := by decide +kernel
theorem far_clear8 : farClears 8 = true := by decide +kernel

end AsIf.Dawsn
