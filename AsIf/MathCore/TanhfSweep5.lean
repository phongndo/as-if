import AsIf.MathCore.TanhfRuns

/-! Sweeps of `tanhKind`, part 5. The parts keep the numbers of a theorem small. -/

namespace AsIf.Tanhf
open AsIf.Quot

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem patch20_clear : patch20.swept tanhKind = true := by decide +kernel
theorem span0_clear : span0.part tanhKind 0 span0.count = true := by decide +kernel
theorem span1_clear : span1.part tanhKind 0 span1.count = true := by decide +kernel
theorem span2_clear : span2.part tanhKind 0 span2.count = true := by decide +kernel

end AsIf.Tanhf
