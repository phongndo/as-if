import AsIf.MathCore.DawsnRuns

namespace AsIf.Dawsn
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem far_clear0 : farClears 0 = true := by decide +kernel
theorem far_clear1 : farClears 1 = true := by decide +kernel
theorem far_clear2 : farClears 2 = true := by decide +kernel
theorem far_clear3 : farClears 3 = true := by decide +kernel

end AsIf.Dawsn
