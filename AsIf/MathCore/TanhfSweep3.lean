import AsIf.MathCore.TanhfRuns

/-! Sweeps of `tanhKind`, part 3. The parts keep the numbers of a theorem small. -/

namespace AsIf.Tanhf
open AsIf.Quot

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem patch10_clear : patch10.swept tanhKind = true := by decide +kernel
theorem patch11_clear : patch11.swept tanhKind = true := by decide +kernel
theorem patch12_clear : patch12.swept tanhKind = true := by decide +kernel
theorem patch13_clear : patch13.swept tanhKind = true := by decide +kernel
theorem patch14_clear : patch14.swept tanhKind = true := by decide +kernel
theorem patch15_clear : patch15.swept tanhKind = true := by decide +kernel

end AsIf.Tanhf
