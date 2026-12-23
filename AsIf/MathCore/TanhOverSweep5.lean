import AsIf.MathCore.TanhOverRuns

/-! Sweeps of `tanhOver`, part 5. The parts keep the numbers of a theorem small. -/

namespace AsIf.TanhOver
open AsIf.Quot

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem patch11_clear : patch11.swept tanhOver = true := by decide +kernel

end AsIf.TanhOver
