import AsIf.MathCore.TanhOverRuns

/-! Sweeps of `tanhOver`, part 2. The parts keep the numbers of a theorem small. -/

namespace AsIf.TanhOver
open AsIf.Quot

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span0_clear_0 : span0.part tanhOver 0 7 = true := by decide +kernel
theorem span0_clear_1 : span0.part tanhOver 7 6 = true := by decide +kernel
theorem span0_clear : span0.part tanhOver 0 span0.count = true :=
  Lanes.join span0_clear_0 span0_clear_1 rfl rfl
theorem span1_clear_0 : span1.part tanhOver 0 12 = true := by decide +kernel
theorem span1_clear_1 : span1.part tanhOver 12 12 = true := by decide +kernel
theorem span1_clear : span1.part tanhOver 0 span1.count = true :=
  Lanes.join span1_clear_0 span1_clear_1 rfl rfl

end AsIf.TanhOver
