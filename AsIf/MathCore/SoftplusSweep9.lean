import AsIf.MathCore.SoftplusRuns
import AsIf.MathCore.SoftplusMain

/-! Sweeps of `softplusf`, part 9. -/

namespace AsIf.Softplus
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span76_clear : span76.part (softplusAt span76.n 6 8) 0 span76.count = true := by decide +kernel
theorem span77_clear : span77.part (softplusAt span77.n 6 8) 0 span77.count = true := by decide +kernel
theorem span78_clear : span78.part (softplusAt span78.n 6 8) 0 span78.count = true := by decide +kernel
theorem span79_clear_0 : span79.part (softplusAt span79.n 6 8) 0 7 = true := by decide +kernel
theorem span79_clear_1 : span79.part (softplusAt span79.n 6 8) 7 7 = true := by decide +kernel
theorem span79_clear : span79.part (softplusAt span79.n 6 8) 0 span79.count = true :=
  Span.join span79_clear_0 span79_clear_1 rfl rfl
theorem span80_clear_0 : span80.part (softplusAt span80.n 6 8) 0 8 = true := by decide +kernel
theorem span80_clear_1 : span80.part (softplusAt span80.n 6 8) 8 8 = true := by decide +kernel
theorem span80_clear : span80.part (softplusAt span80.n 6 8) 0 span80.count = true :=
  Span.join span80_clear_0 span80_clear_1 rfl rfl
theorem span81_clear_0 : span81.part (softplusAt span81.n 6 8) 0 8 = true := by decide +kernel
theorem span81_clear_1 : span81.part (softplusAt span81.n 6 8) 8 8 = true := by decide +kernel
theorem span81_clear : span81.part (softplusAt span81.n 6 8) 0 span81.count = true :=
  Span.join span81_clear_0 span81_clear_1 rfl rfl
theorem span82_clear_0 : span82.part (softplusAt span82.n 6 8) 0 8 = true := by decide +kernel
theorem span82_clear_1 : span82.part (softplusAt span82.n 6 8) 8 8 = true := by decide +kernel
theorem span82_clear : span82.part (softplusAt span82.n 6 8) 0 span82.count = true :=
  Span.join span82_clear_0 span82_clear_1 rfl rfl

end AsIf.Softplus
