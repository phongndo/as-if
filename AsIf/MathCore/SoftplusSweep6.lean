import AsIf.MathCore.SoftplusRuns
import AsIf.MathCore.SoftplusMain

/-! Sweeps of `softplusf`, part 6. -/

namespace AsIf.Softplus
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span50_clear_0 : span50.part (softplusAt span50.n 6 8) 0 256 = true := by decide +kernel
theorem span50_clear_1 : span50.part (softplusAt span50.n 6 8) 256 256 = true := by decide +kernel
theorem span50_clear_2 : span50.part (softplusAt span50.n 6 8) 512 256 = true := by decide +kernel
theorem span50_clear_3 : span50.part (softplusAt span50.n 6 8) 768 256 = true := by decide +kernel
theorem span50_clear_01 : span50.part (softplusAt span50.n 6 8) 0 512 = true :=
  Span.join span50_clear_0 span50_clear_1 rfl rfl
theorem span50_clear_02 : span50.part (softplusAt span50.n 6 8) 0 768 = true :=
  Span.join span50_clear_01 span50_clear_2 rfl rfl
theorem span50_clear : span50.part (softplusAt span50.n 6 8) 0 span50.count = true :=
  Span.join span50_clear_02 span50_clear_3 rfl rfl

end AsIf.Softplus
