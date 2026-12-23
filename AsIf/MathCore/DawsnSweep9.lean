import AsIf.MathCore.DawsnRuns

namespace AsIf.Dawsn
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem far_clear113 : farClears 113 = true := by decide +kernel
theorem far_clear114 : farClears 114 = true := by decide +kernel

end AsIf.Dawsn
