import AsIf.MathCore.SoftplusRuns
import AsIf.MathCore.SoftplusMain

/-! Sweeps of `softplusf`, part 1. -/

namespace AsIf.Softplus
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span0_clear_0 : span0.part (softplusAt span0.n 6 8) 0 193 = true := by decide +kernel
theorem span0_clear_1 : span0.part (softplusAt span0.n 6 8) 193 192 = true := by decide +kernel
theorem span0_clear : span0.part (softplusAt span0.n 6 8) 0 span0.count = true :=
  Span.join span0_clear_0 span0_clear_1 rfl rfl
theorem span1_clear_0 : span1.part (softplusAt span1.n 6 8) 0 205 = true := by decide +kernel
theorem span1_clear_1 : span1.part (softplusAt span1.n 6 8) 205 205 = true := by decide +kernel
theorem span1_clear_2 : span1.part (softplusAt span1.n 6 8) 410 205 = true := by decide +kernel
theorem span1_clear_3 : span1.part (softplusAt span1.n 6 8) 615 205 = true := by decide +kernel
theorem span1_clear_4 : span1.part (softplusAt span1.n 6 8) 820 205 = true := by decide +kernel
theorem span1_clear_01 : span1.part (softplusAt span1.n 6 8) 0 410 = true :=
  Span.join span1_clear_0 span1_clear_1 rfl rfl
theorem span1_clear_02 : span1.part (softplusAt span1.n 6 8) 0 615 = true :=
  Span.join span1_clear_01 span1_clear_2 rfl rfl
theorem span1_clear_03 : span1.part (softplusAt span1.n 6 8) 0 820 = true :=
  Span.join span1_clear_02 span1_clear_3 rfl rfl
theorem span1_clear : span1.part (softplusAt span1.n 6 8) 0 span1.count = true :=
  Span.join span1_clear_03 span1_clear_4 rfl rfl
theorem span2_clear_0 : span2.part (softplusAt span2.n 6 8) 0 181 = true := by decide +kernel
theorem span2_clear_1 : span2.part (softplusAt span2.n 6 8) 181 181 = true := by decide +kernel
theorem span2_clear : span2.part (softplusAt span2.n 6 8) 0 span2.count = true :=
  Span.join span2_clear_0 span2_clear_1 rfl rfl
theorem span3_clear : span3.part (softplusAt span3.n 6 8) 0 span3.count = true := by decide +kernel
theorem span4_clear : span4.part (softplusAt span4.n 6 8) 0 span4.count = true := by decide +kernel
theorem span5_clear_0 : span5.part (softplusAt span5.n 6 8) 0 221 = true := by decide +kernel
theorem span5_clear_1 : span5.part (softplusAt span5.n 6 8) 221 221 = true := by decide +kernel
theorem span5_clear_2 : span5.part (softplusAt span5.n 6 8) 442 220 = true := by decide +kernel
theorem span5_clear_01 : span5.part (softplusAt span5.n 6 8) 0 442 = true :=
  Span.join span5_clear_0 span5_clear_1 rfl rfl
theorem span5_clear : span5.part (softplusAt span5.n 6 8) 0 span5.count = true :=
  Span.join span5_clear_01 span5_clear_2 rfl rfl

end AsIf.Softplus
