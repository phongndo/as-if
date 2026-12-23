import AsIf.MathCore.Sigmoid1Runs
import AsIf.MathCore.Sigmoid1Main

/-! Sweeps of `sigmoidf`, part 8. -/

namespace AsIf.Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span29_clear_0 : span29.part (sigmoidAt span29.n span29.n) 0 256 = true := by decide +kernel
theorem span29_clear_1 : span29.part (sigmoidAt span29.n span29.n) 256 256 = true := by decide +kernel
theorem span29_clear_2 : span29.part (sigmoidAt span29.n span29.n) 512 256 = true := by decide +kernel
theorem span29_clear_3 : span29.part (sigmoidAt span29.n span29.n) 768 256 = true := by decide +kernel
theorem span29_clear_01 : span29.part (sigmoidAt span29.n span29.n) 0 512 = true :=
  Span.join span29_clear_0 span29_clear_1 rfl rfl
theorem span29_clear_02 : span29.part (sigmoidAt span29.n span29.n) 0 768 = true :=
  Span.join span29_clear_01 span29_clear_2 rfl rfl
theorem span29_clear : span29.part (sigmoidAt span29.n span29.n) 0 span29.count = true :=
  Span.join span29_clear_02 span29_clear_3 rfl rfl
theorem span30_clear_0 : span30.part (sigmoidAt span30.n span30.n) 0 8 = true := by decide +kernel
theorem span30_clear_1 : span30.part (sigmoidAt span30.n span30.n) 8 8 = true := by decide +kernel
theorem span30_clear_2 : span30.part (sigmoidAt span30.n span30.n) 16 8 = true := by decide +kernel
theorem span30_clear_3 : span30.part (sigmoidAt span30.n span30.n) 24 8 = true := by decide +kernel
theorem span30_clear_01 : span30.part (sigmoidAt span30.n span30.n) 0 16 = true :=
  Span.join span30_clear_0 span30_clear_1 rfl rfl
theorem span30_clear_02 : span30.part (sigmoidAt span30.n span30.n) 0 24 = true :=
  Span.join span30_clear_01 span30_clear_2 rfl rfl
theorem span30_clear : span30.part (sigmoidAt span30.n span30.n) 0 span30.count = true :=
  Span.join span30_clear_02 span30_clear_3 rfl rfl
theorem span31_clear_0 : span31.part (sigmoidAt span31.n span31.n) 0 8 = true := by decide +kernel
theorem span31_clear_1 : span31.part (sigmoidAt span31.n span31.n) 8 8 = true := by decide +kernel
theorem span31_clear : span31.part (sigmoidAt span31.n span31.n) 0 span31.count = true :=
  Span.join span31_clear_0 span31_clear_1 rfl rfl
theorem span32_clear_0 : span32.part (sigmoidAt span32.n span32.n) 0 8 = true := by decide +kernel
theorem span32_clear_1 : span32.part (sigmoidAt span32.n span32.n) 8 8 = true := by decide +kernel
theorem span32_clear : span32.part (sigmoidAt span32.n span32.n) 0 span32.count = true :=
  Span.join span32_clear_0 span32_clear_1 rfl rfl
theorem span33_clear_0 : span33.part (sigmoidAt span33.n span33.n) 0 8 = true := by decide +kernel
theorem span33_clear_1 : span33.part (sigmoidAt span33.n span33.n) 8 8 = true := by decide +kernel
theorem span33_clear : span33.part (sigmoidAt span33.n span33.n) 0 span33.count = true :=
  Span.join span33_clear_0 span33_clear_1 rfl rfl
theorem span34_clear_0 : span34.part (sigmoidAt span34.n span34.n) 0 8 = true := by decide +kernel
theorem span34_clear_1 : span34.part (sigmoidAt span34.n span34.n) 8 8 = true := by decide +kernel
theorem span34_clear : span34.part (sigmoidAt span34.n span34.n) 0 span34.count = true :=
  Span.join span34_clear_0 span34_clear_1 rfl rfl
theorem span35_clear_0 : span35.part (sigmoidAt span35.n span35.n) 0 8 = true := by decide +kernel
theorem span35_clear_1 : span35.part (sigmoidAt span35.n span35.n) 8 8 = true := by decide +kernel
theorem span35_clear : span35.part (sigmoidAt span35.n span35.n) 0 span35.count = true :=
  Span.join span35_clear_0 span35_clear_1 rfl rfl

end AsIf.Sigmoid1
