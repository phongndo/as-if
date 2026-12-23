import AsIf.MathCore.SoftplusRuns
import AsIf.MathCore.SoftplusMain

/-! Sweeps of `softplusf`, part 10. -/

namespace AsIf.Softplus
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span44_clear : span44.part (softplusAt span44.n 6 8) 0 span44.count = true := by decide +kernel
theorem span45_clear_0 : span45.part (softplusAt span45.n 6 8) 0 7 = true := by decide +kernel
theorem span45_clear_1 : span45.part (softplusAt span45.n 6 8) 7 7 = true := by decide +kernel
theorem span45_clear : span45.part (softplusAt span45.n 6 8) 0 span45.count = true :=
  Span.join span45_clear_0 span45_clear_1 rfl rfl
theorem span46_clear_0 : span46.part (softplusAt span46.n 6 8) 0 9 = true := by decide +kernel
theorem span46_clear_1 : span46.part (softplusAt span46.n 6 8) 9 8 = true := by decide +kernel
theorem span46_clear : span46.part (softplusAt span46.n 6 8) 0 span46.count = true :=
  Span.join span46_clear_0 span46_clear_1 rfl rfl
theorem span47_clear_0 : span47.part (softplusAt span47.n 6 8) 0 9 = true := by decide +kernel
theorem span47_clear_1 : span47.part (softplusAt span47.n 6 8) 9 8 = true := by decide +kernel
theorem span47_clear : span47.part (softplusAt span47.n 6 8) 0 span47.count = true :=
  Span.join span47_clear_0 span47_clear_1 rfl rfl
theorem span48_clear : span48.part (softplusAt span48.n 6 8) 0 span48.count = true := by decide +kernel

end AsIf.Softplus
