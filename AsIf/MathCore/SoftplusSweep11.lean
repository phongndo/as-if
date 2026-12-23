import AsIf.MathCore.SoftplusRuns
import AsIf.MathCore.SoftplusMain

/-! Sweeps of `softplusf`, part 11. -/

namespace AsIf.Softplus
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span49_clear_0 : span49.part (softplusAt span49.n 6 8) 0 256 = true := by decide +kernel
theorem span49_clear_1 : span49.part (softplusAt span49.n 6 8) 256 256 = true := by decide +kernel
theorem span49_clear_2 : span49.part (softplusAt span49.n 6 8) 512 256 = true := by decide +kernel
theorem span49_clear_3 : span49.part (softplusAt span49.n 6 8) 768 256 = true := by decide +kernel
theorem span49_clear_01 : span49.part (softplusAt span49.n 6 8) 0 512 = true :=
  Span.join span49_clear_0 span49_clear_1 rfl rfl
theorem span49_clear_02 : span49.part (softplusAt span49.n 6 8) 0 768 = true :=
  Span.join span49_clear_01 span49_clear_2 rfl rfl
theorem span49_clear : span49.part (softplusAt span49.n 6 8) 0 span49.count = true :=
  Span.join span49_clear_02 span49_clear_3 rfl rfl

end AsIf.Softplus
