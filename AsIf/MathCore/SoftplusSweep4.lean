import AsIf.MathCore.SoftplusRuns
import AsIf.MathCore.SoftplusMain

/-! Sweeps of `softplusf`, part 4. -/

namespace AsIf.Softplus
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span28_clear_0 : span28.part (softplusAt span28.n 6 8) 0 9 = true := by decide +kernel
theorem span28_clear_1 : span28.part (softplusAt span28.n 6 8) 9 8 = true := by decide +kernel
theorem span28_clear : span28.part (softplusAt span28.n 6 8) 0 span28.count = true :=
  Span.join span28_clear_0 span28_clear_1 rfl rfl
theorem span29_clear_0 : span29.part (softplusAt span29.n 6 8) 0 9 = true := by decide +kernel
theorem span29_clear_1 : span29.part (softplusAt span29.n 6 8) 9 8 = true := by decide +kernel
theorem span29_clear : span29.part (softplusAt span29.n 6 8) 0 span29.count = true :=
  Span.join span29_clear_0 span29_clear_1 rfl rfl
theorem span30_clear_0 : span30.part (softplusAt span30.n 6 8) 0 9 = true := by decide +kernel
theorem span30_clear_1 : span30.part (softplusAt span30.n 6 8) 9 8 = true := by decide +kernel
theorem span30_clear : span30.part (softplusAt span30.n 6 8) 0 span30.count = true :=
  Span.join span30_clear_0 span30_clear_1 rfl rfl
theorem span31_clear_0 : span31.part (softplusAt span31.n 6 8) 0 9 = true := by decide +kernel
theorem span31_clear_1 : span31.part (softplusAt span31.n 6 8) 9 8 = true := by decide +kernel
theorem span31_clear : span31.part (softplusAt span31.n 6 8) 0 span31.count = true :=
  Span.join span31_clear_0 span31_clear_1 rfl rfl
theorem span32_clear_0 : span32.part (softplusAt span32.n 6 8) 0 9 = true := by decide +kernel
theorem span32_clear_1 : span32.part (softplusAt span32.n 6 8) 9 8 = true := by decide +kernel
theorem span32_clear : span32.part (softplusAt span32.n 6 8) 0 span32.count = true :=
  Span.join span32_clear_0 span32_clear_1 rfl rfl
theorem span33_clear_0 : span33.part (softplusAt span33.n 6 8) 0 9 = true := by decide +kernel
theorem span33_clear_1 : span33.part (softplusAt span33.n 6 8) 9 8 = true := by decide +kernel
theorem span33_clear : span33.part (softplusAt span33.n 6 8) 0 span33.count = true :=
  Span.join span33_clear_0 span33_clear_1 rfl rfl
theorem span34_clear_0 : span34.part (softplusAt span34.n 6 8) 0 9 = true := by decide +kernel
theorem span34_clear_1 : span34.part (softplusAt span34.n 6 8) 9 8 = true := by decide +kernel
theorem span34_clear : span34.part (softplusAt span34.n 6 8) 0 span34.count = true :=
  Span.join span34_clear_0 span34_clear_1 rfl rfl
theorem span35_clear_0 : span35.part (softplusAt span35.n 6 8) 0 9 = true := by decide +kernel
theorem span35_clear_1 : span35.part (softplusAt span35.n 6 8) 9 8 = true := by decide +kernel
theorem span35_clear : span35.part (softplusAt span35.n 6 8) 0 span35.count = true :=
  Span.join span35_clear_0 span35_clear_1 rfl rfl
theorem span36_clear_0 : span36.part (softplusAt span36.n 6 8) 0 9 = true := by decide +kernel
theorem span36_clear_1 : span36.part (softplusAt span36.n 6 8) 9 8 = true := by decide +kernel
theorem span36_clear : span36.part (softplusAt span36.n 6 8) 0 span36.count = true :=
  Span.join span36_clear_0 span36_clear_1 rfl rfl
theorem span37_clear_0 : span37.part (softplusAt span37.n 6 8) 0 9 = true := by decide +kernel
theorem span37_clear_1 : span37.part (softplusAt span37.n 6 8) 9 8 = true := by decide +kernel
theorem span37_clear : span37.part (softplusAt span37.n 6 8) 0 span37.count = true :=
  Span.join span37_clear_0 span37_clear_1 rfl rfl

end AsIf.Softplus
