import AsIf.MathCore.TanhOverRuns

/-! Sweeps of `tanhOver`, part 1. The parts keep the numbers of a theorem small. -/

namespace AsIf.TanhOver
open AsIf.Quot

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem patch0_clear : patch0.swept tanhOver = true := by decide +kernel
theorem patch1_clear : patch1.swept tanhOver = true := by decide +kernel
theorem patch2_clear : patch2.swept tanhOver = true := by decide +kernel
theorem patch3_clear : patch3.swept tanhOver = true := by decide +kernel
theorem patch4_clear : patch4.swept tanhOver = true := by decide +kernel
theorem patch5_clear : patch5.swept tanhOver = true := by decide +kernel
theorem patch6_clear : patch6.swept tanhOver = true := by decide +kernel

end AsIf.TanhOver
