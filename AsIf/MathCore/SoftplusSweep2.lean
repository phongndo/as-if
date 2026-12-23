import AsIf.MathCore.SoftplusRuns
import AsIf.MathCore.SoftplusMain

/-! Sweeps of `softplusf`, part 2. -/

namespace AsIf.Softplus
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span6_clear_0 : span6.part (softplusAt span6.n 6 8) 0 205 = true := by decide +kernel
theorem span6_clear_1 : span6.part (softplusAt span6.n 6 8) 205 205 = true := by decide +kernel
theorem span6_clear_2 : span6.part (softplusAt span6.n 6 8) 410 205 = true := by decide +kernel
theorem span6_clear_3 : span6.part (softplusAt span6.n 6 8) 615 205 = true := by decide +kernel
theorem span6_clear_4 : span6.part (softplusAt span6.n 6 8) 820 205 = true := by decide +kernel
theorem span6_clear_01 : span6.part (softplusAt span6.n 6 8) 0 410 = true :=
  Span.join span6_clear_0 span6_clear_1 rfl rfl
theorem span6_clear_02 : span6.part (softplusAt span6.n 6 8) 0 615 = true :=
  Span.join span6_clear_01 span6_clear_2 rfl rfl
theorem span6_clear_03 : span6.part (softplusAt span6.n 6 8) 0 820 = true :=
  Span.join span6_clear_02 span6_clear_3 rfl rfl
theorem span6_clear : span6.part (softplusAt span6.n 6 8) 0 span6.count = true :=
  Span.join span6_clear_03 span6_clear_4 rfl rfl
theorem span7_clear_0 : span7.part (softplusAt span7.n 6 8) 0 205 = true := by decide +kernel
theorem span7_clear_1 : span7.part (softplusAt span7.n 6 8) 205 205 = true := by decide +kernel
theorem span7_clear_2 : span7.part (softplusAt span7.n 6 8) 410 205 = true := by decide +kernel
theorem span7_clear_3 : span7.part (softplusAt span7.n 6 8) 615 205 = true := by decide +kernel
theorem span7_clear_4 : span7.part (softplusAt span7.n 6 8) 820 205 = true := by decide +kernel
theorem span7_clear_01 : span7.part (softplusAt span7.n 6 8) 0 410 = true :=
  Span.join span7_clear_0 span7_clear_1 rfl rfl
theorem span7_clear_02 : span7.part (softplusAt span7.n 6 8) 0 615 = true :=
  Span.join span7_clear_01 span7_clear_2 rfl rfl
theorem span7_clear_03 : span7.part (softplusAt span7.n 6 8) 0 820 = true :=
  Span.join span7_clear_02 span7_clear_3 rfl rfl
theorem span7_clear : span7.part (softplusAt span7.n 6 8) 0 span7.count = true :=
  Span.join span7_clear_03 span7_clear_4 rfl rfl
theorem span8_clear_0 : span8.part (softplusAt span8.n 6 8) 0 16 = true := by decide +kernel
theorem span8_clear_1 : span8.part (softplusAt span8.n 6 8) 16 16 = true := by decide +kernel
theorem span8_clear_2 : span8.part (softplusAt span8.n 6 8) 32 15 = true := by decide +kernel
theorem span8_clear_01 : span8.part (softplusAt span8.n 6 8) 0 32 = true :=
  Span.join span8_clear_0 span8_clear_1 rfl rfl
theorem span8_clear : span8.part (softplusAt span8.n 6 8) 0 span8.count = true :=
  Span.join span8_clear_01 span8_clear_2 rfl rfl
theorem span9_clear : span9.part (softplusAt span9.n 6 8) 0 span9.count = true := by decide +kernel
theorem span10_clear : span10.part (softplusAt span10.n 6 8) 0 span10.count = true := by decide +kernel
theorem span11_clear_0 : span11.part (softplusAt span11.n 6 8) 0 17 = true := by decide +kernel
theorem span11_clear_1 : span11.part (softplusAt span11.n 6 8) 17 16 = true := by decide +kernel
theorem span11_clear : span11.part (softplusAt span11.n 6 8) 0 span11.count = true :=
  Span.join span11_clear_0 span11_clear_1 rfl rfl
theorem span12_clear : span12.part (softplusAt span12.n 6 8) 0 span12.count = true := by decide +kernel
theorem span13_clear : span13.part (softplusAt span13.n 6 8) 0 span13.count = true := by decide +kernel
theorem span14_clear : span14.part (softplusAt span14.n 6 8) 0 span14.count = true := by decide +kernel
theorem span15_clear : span15.part (softplusAt span15.n 6 8) 0 span15.count = true := by decide +kernel

end AsIf.Softplus
