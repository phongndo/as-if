import AsIf.MathCore.Sigmoid1Runs
import AsIf.MathCore.Sigmoid1Main

/-! Sweeps of `sigmoidf`, part 5. -/

namespace AsIf.Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span13_clear_0 : span13.part (sigmoidAt span13.n span13.n) 0 205 = true := by decide +kernel
theorem span13_clear_1 : span13.part (sigmoidAt span13.n span13.n) 205 205 = true := by decide +kernel
theorem span13_clear_2 : span13.part (sigmoidAt span13.n span13.n) 410 205 = true := by decide +kernel
theorem span13_clear_3 : span13.part (sigmoidAt span13.n span13.n) 615 205 = true := by decide +kernel
theorem span13_clear_4 : span13.part (sigmoidAt span13.n span13.n) 820 205 = true := by decide +kernel
theorem span13_clear_01 : span13.part (sigmoidAt span13.n span13.n) 0 410 = true :=
  Span.join span13_clear_0 span13_clear_1 rfl rfl
theorem span13_clear_02 : span13.part (sigmoidAt span13.n span13.n) 0 615 = true :=
  Span.join span13_clear_01 span13_clear_2 rfl rfl
theorem span13_clear_03 : span13.part (sigmoidAt span13.n span13.n) 0 820 = true :=
  Span.join span13_clear_02 span13_clear_3 rfl rfl
theorem span13_clear : span13.part (sigmoidAt span13.n span13.n) 0 span13.count = true :=
  Span.join span13_clear_03 span13_clear_4 rfl rfl
theorem span14_clear_0 : span14.part (sigmoidAt span14.n span14.n) 0 9 = true := by decide +kernel
theorem span14_clear_1 : span14.part (sigmoidAt span14.n span14.n) 9 9 = true := by decide +kernel
theorem span14_clear_2 : span14.part (sigmoidAt span14.n span14.n) 18 9 = true := by decide +kernel
theorem span14_clear_3 : span14.part (sigmoidAt span14.n span14.n) 27 6 = true := by decide +kernel
theorem span14_clear_01 : span14.part (sigmoidAt span14.n span14.n) 0 18 = true :=
  Span.join span14_clear_0 span14_clear_1 rfl rfl
theorem span14_clear_02 : span14.part (sigmoidAt span14.n span14.n) 0 27 = true :=
  Span.join span14_clear_01 span14_clear_2 rfl rfl
theorem span14_clear : span14.part (sigmoidAt span14.n span14.n) 0 span14.count = true :=
  Span.join span14_clear_02 span14_clear_3 rfl rfl
theorem span15_clear_0 : span15.part (sigmoidAt span15.n span15.n) 0 9 = true := by decide +kernel
theorem span15_clear_1 : span15.part (sigmoidAt span15.n span15.n) 9 8 = true := by decide +kernel
theorem span15_clear : span15.part (sigmoidAt span15.n span15.n) 0 span15.count = true :=
  Span.join span15_clear_0 span15_clear_1 rfl rfl
theorem span16_clear_0 : span16.part (sigmoidAt span16.n span16.n) 0 9 = true := by decide +kernel
theorem span16_clear_1 : span16.part (sigmoidAt span16.n span16.n) 9 8 = true := by decide +kernel
theorem span16_clear : span16.part (sigmoidAt span16.n span16.n) 0 span16.count = true :=
  Span.join span16_clear_0 span16_clear_1 rfl rfl
theorem span17_clear_0 : span17.part (sigmoidAt span17.n span17.n) 0 9 = true := by decide +kernel
theorem span17_clear_1 : span17.part (sigmoidAt span17.n span17.n) 9 8 = true := by decide +kernel
theorem span17_clear : span17.part (sigmoidAt span17.n span17.n) 0 span17.count = true :=
  Span.join span17_clear_0 span17_clear_1 rfl rfl
theorem span18_clear_0 : span18.part (sigmoidAt span18.n span18.n) 0 9 = true := by decide +kernel
theorem span18_clear_1 : span18.part (sigmoidAt span18.n span18.n) 9 8 = true := by decide +kernel
theorem span18_clear : span18.part (sigmoidAt span18.n span18.n) 0 span18.count = true :=
  Span.join span18_clear_0 span18_clear_1 rfl rfl
theorem span19_clear_0 : span19.part (sigmoidAt span19.n span19.n) 0 9 = true := by decide +kernel
theorem span19_clear_1 : span19.part (sigmoidAt span19.n span19.n) 9 8 = true := by decide +kernel
theorem span19_clear : span19.part (sigmoidAt span19.n span19.n) 0 span19.count = true :=
  Span.join span19_clear_0 span19_clear_1 rfl rfl

end AsIf.Sigmoid1
