import AsIf.MathCore.TanhfRuns

/-! Sweeps of `tanhKind`, part 4. The parts keep the numbers of a theorem small. -/

namespace AsIf.Tanhf
open AsIf.Quot

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem patch16_clear : patch16.swept tanhKind = true := by decide +kernel
theorem patch17_clear : patch17.swept tanhKind = true := by decide +kernel
theorem patch18_clear : patch18.swept tanhKind = true := by decide +kernel
theorem patch19_clear : patch19.swept tanhKind = true := by decide +kernel

end AsIf.Tanhf
