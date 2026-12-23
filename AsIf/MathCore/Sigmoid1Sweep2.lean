import AsIf.MathCore.Sigmoid1Runs
import AsIf.MathCore.Sigmoid1Main

/-! Sweeps of `sigmoidf`, part 2. -/

namespace AsIf.Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span4_clear_0 : span4.part (sigmoidAt span4.n span4.n) 0 231 = true := by decide +kernel
theorem span4_clear_1 : span4.part (sigmoidAt span4.n span4.n) 231 231 = true := by decide +kernel
theorem span4_clear_2 : span4.part (sigmoidAt span4.n span4.n) 462 231 = true := by decide +kernel
theorem span4_clear_3 : span4.part (sigmoidAt span4.n span4.n) 693 231 = true := by decide +kernel
theorem span4_clear_4 : span4.part (sigmoidAt span4.n span4.n) 924 228 = true := by decide +kernel
theorem span4_clear_01 : span4.part (sigmoidAt span4.n span4.n) 0 462 = true :=
  Span.join span4_clear_0 span4_clear_1 rfl rfl
theorem span4_clear_02 : span4.part (sigmoidAt span4.n span4.n) 0 693 = true :=
  Span.join span4_clear_01 span4_clear_2 rfl rfl
theorem span4_clear_03 : span4.part (sigmoidAt span4.n span4.n) 0 924 = true :=
  Span.join span4_clear_02 span4_clear_3 rfl rfl
theorem span4_clear : span4.part (sigmoidAt span4.n span4.n) 0 span4.count = true :=
  Span.join span4_clear_03 span4_clear_4 rfl rfl
theorem span5_clear : span5.part (sigmoidAt span5.n span5.n) 0 span5.count = true := by decide +kernel
theorem span6_clear : span6.part (sigmoidAt span6.n span6.n) 0 span6.count = true := by decide +kernel
theorem span7_clear : span7.part (sigmoidAt span7.n span7.n) 0 span7.count = true := by decide +kernel
theorem span8_clear_0 : span8.part (sigmoidAt span8.n span8.n) 0 209 = true := by decide +kernel
theorem span8_clear_1 : span8.part (sigmoidAt span8.n span8.n) 209 209 = true := by decide +kernel
theorem span8_clear_2 : span8.part (sigmoidAt span8.n span8.n) 418 209 = true := by decide +kernel
theorem span8_clear_3 : span8.part (sigmoidAt span8.n span8.n) 627 209 = true := by decide +kernel
theorem span8_clear_01 : span8.part (sigmoidAt span8.n span8.n) 0 418 = true :=
  Span.join span8_clear_0 span8_clear_1 rfl rfl
theorem span8_clear_02 : span8.part (sigmoidAt span8.n span8.n) 0 627 = true :=
  Span.join span8_clear_01 span8_clear_2 rfl rfl
theorem span8_clear : span8.part (sigmoidAt span8.n span8.n) 0 span8.count = true :=
  Span.join span8_clear_02 span8_clear_3 rfl rfl

end AsIf.Sigmoid1
