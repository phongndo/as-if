import AsIf.MathCore.TanhOverRuns

/-! Sweeps of `tanhOver`, part 3. The parts keep the numbers of a theorem small. -/

namespace AsIf.TanhOver
open AsIf.Quot

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem patch7_clear : patch7.swept tanhOver = true := by decide +kernel
theorem patch8_clear : patch8.swept tanhOver = true := by decide +kernel
theorem patch9_clear : patch9.swept tanhOver = true := by decide +kernel
theorem patch10_clear : patch10.swept tanhOver = true := by decide +kernel

end AsIf.TanhOver
