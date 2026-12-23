import AsIf.MathCore.Sigmoid1Runs
import AsIf.MathCore.Sigmoid1Main

/-! Sweeps of `sigmoidf`, part 1. -/

namespace AsIf.Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span0_clear_0 : span0.part (sigmoidAt span0.n span0.n) 0 233 = true := by decide +kernel
theorem span0_clear_1 : span0.part (sigmoidAt span0.n span0.n) 233 233 = true := by decide +kernel
theorem span0_clear_2 : span0.part (sigmoidAt span0.n span0.n) 466 233 = true := by decide +kernel
theorem span0_clear_3 : span0.part (sigmoidAt span0.n span0.n) 699 233 = true := by decide +kernel
theorem span0_clear_4 : span0.part (sigmoidAt span0.n span0.n) 932 233 = true := by decide +kernel
theorem span0_clear_5 : span0.part (sigmoidAt span0.n span0.n) 1165 233 = true := by decide +kernel
theorem span0_clear_6 : span0.part (sigmoidAt span0.n span0.n) 1398 233 = true := by decide +kernel
theorem span0_clear_7 : span0.part (sigmoidAt span0.n span0.n) 1631 233 = true := by decide +kernel
theorem span0_clear_8 : span0.part (sigmoidAt span0.n span0.n) 1864 233 = true := by decide +kernel
theorem span0_clear_9 : span0.part (sigmoidAt span0.n span0.n) 2097 233 = true := by decide +kernel
theorem span0_clear_10 : span0.part (sigmoidAt span0.n span0.n) 2330 231 = true := by decide +kernel
theorem span0_clear_01 : span0.part (sigmoidAt span0.n span0.n) 0 466 = true :=
  Span.join span0_clear_0 span0_clear_1 rfl rfl
theorem span0_clear_02 : span0.part (sigmoidAt span0.n span0.n) 0 699 = true :=
  Span.join span0_clear_01 span0_clear_2 rfl rfl
theorem span0_clear_03 : span0.part (sigmoidAt span0.n span0.n) 0 932 = true :=
  Span.join span0_clear_02 span0_clear_3 rfl rfl
theorem span0_clear_04 : span0.part (sigmoidAt span0.n span0.n) 0 1165 = true :=
  Span.join span0_clear_03 span0_clear_4 rfl rfl
theorem span0_clear_05 : span0.part (sigmoidAt span0.n span0.n) 0 1398 = true :=
  Span.join span0_clear_04 span0_clear_5 rfl rfl
theorem span0_clear_06 : span0.part (sigmoidAt span0.n span0.n) 0 1631 = true :=
  Span.join span0_clear_05 span0_clear_6 rfl rfl
theorem span0_clear_07 : span0.part (sigmoidAt span0.n span0.n) 0 1864 = true :=
  Span.join span0_clear_06 span0_clear_7 rfl rfl
theorem span0_clear_08 : span0.part (sigmoidAt span0.n span0.n) 0 2097 = true :=
  Span.join span0_clear_07 span0_clear_8 rfl rfl
theorem span0_clear_09 : span0.part (sigmoidAt span0.n span0.n) 0 2330 = true :=
  Span.join span0_clear_08 span0_clear_9 rfl rfl
theorem span0_clear : span0.part (sigmoidAt span0.n span0.n) 0 span0.count = true :=
  Span.join span0_clear_09 span0_clear_10 rfl rfl
theorem span1_clear : span1.part (sigmoidAt span1.n span1.n) 0 span1.count = true := by decide +kernel
theorem span2_clear : span2.part (sigmoidAt span2.n span2.n) 0 span2.count = true := by decide +kernel
theorem span3_clear : span3.part (sigmoidAt span3.n span3.n) 0 span3.count = true := by decide +kernel

end AsIf.Sigmoid1
