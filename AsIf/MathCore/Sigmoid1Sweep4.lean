import AsIf.MathCore.Sigmoid1Runs
import AsIf.MathCore.Sigmoid1Main

/-! Sweeps of `sigmoidf`, part 4. -/

namespace AsIf.Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span11_clear_0 : span11.part (sigmoidAt span11.n span11.n) 0 205 = true := by decide +kernel
theorem span11_clear_1 : span11.part (sigmoidAt span11.n span11.n) 205 205 = true := by decide +kernel
theorem span11_clear_2 : span11.part (sigmoidAt span11.n span11.n) 410 205 = true := by decide +kernel
theorem span11_clear_3 : span11.part (sigmoidAt span11.n span11.n) 615 205 = true := by decide +kernel
theorem span11_clear_4 : span11.part (sigmoidAt span11.n span11.n) 820 205 = true := by decide +kernel
theorem span11_clear_01 : span11.part (sigmoidAt span11.n span11.n) 0 410 = true :=
  Span.join span11_clear_0 span11_clear_1 rfl rfl
theorem span11_clear_02 : span11.part (sigmoidAt span11.n span11.n) 0 615 = true :=
  Span.join span11_clear_01 span11_clear_2 rfl rfl
theorem span11_clear_03 : span11.part (sigmoidAt span11.n span11.n) 0 820 = true :=
  Span.join span11_clear_02 span11_clear_3 rfl rfl
theorem span11_clear : span11.part (sigmoidAt span11.n span11.n) 0 span11.count = true :=
  Span.join span11_clear_03 span11_clear_4 rfl rfl
theorem span12_clear_0 : span12.part (sigmoidAt span12.n span12.n) 0 205 = true := by decide +kernel
theorem span12_clear_1 : span12.part (sigmoidAt span12.n span12.n) 205 205 = true := by decide +kernel
theorem span12_clear_2 : span12.part (sigmoidAt span12.n span12.n) 410 205 = true := by decide +kernel
theorem span12_clear_3 : span12.part (sigmoidAt span12.n span12.n) 615 205 = true := by decide +kernel
theorem span12_clear_4 : span12.part (sigmoidAt span12.n span12.n) 820 205 = true := by decide +kernel
theorem span12_clear_01 : span12.part (sigmoidAt span12.n span12.n) 0 410 = true :=
  Span.join span12_clear_0 span12_clear_1 rfl rfl
theorem span12_clear_02 : span12.part (sigmoidAt span12.n span12.n) 0 615 = true :=
  Span.join span12_clear_01 span12_clear_2 rfl rfl
theorem span12_clear_03 : span12.part (sigmoidAt span12.n span12.n) 0 820 = true :=
  Span.join span12_clear_02 span12_clear_3 rfl rfl
theorem span12_clear : span12.part (sigmoidAt span12.n span12.n) 0 span12.count = true :=
  Span.join span12_clear_03 span12_clear_4 rfl rfl

end AsIf.Sigmoid1
