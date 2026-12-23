import AsIf.MathCore.Sigmoid1Runs
import AsIf.MathCore.Sigmoid1Main

/-! Sweeps of `sigmoidf`, part 7. -/

namespace AsIf.Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span27_clear_0 : span27.part (sigmoidAt span27.n span27.n) 0 256 = true := by decide +kernel
theorem span27_clear_1 : span27.part (sigmoidAt span27.n span27.n) 256 256 = true := by decide +kernel
theorem span27_clear_2 : span27.part (sigmoidAt span27.n span27.n) 512 256 = true := by decide +kernel
theorem span27_clear_3 : span27.part (sigmoidAt span27.n span27.n) 768 256 = true := by decide +kernel
theorem span27_clear_01 : span27.part (sigmoidAt span27.n span27.n) 0 512 = true :=
  Span.join span27_clear_0 span27_clear_1 rfl rfl
theorem span27_clear_02 : span27.part (sigmoidAt span27.n span27.n) 0 768 = true :=
  Span.join span27_clear_01 span27_clear_2 rfl rfl
theorem span27_clear : span27.part (sigmoidAt span27.n span27.n) 0 span27.count = true :=
  Span.join span27_clear_02 span27_clear_3 rfl rfl
theorem span28_clear_0 : span28.part (sigmoidAt span28.n span28.n) 0 256 = true := by decide +kernel
theorem span28_clear_1 : span28.part (sigmoidAt span28.n span28.n) 256 256 = true := by decide +kernel
theorem span28_clear_2 : span28.part (sigmoidAt span28.n span28.n) 512 256 = true := by decide +kernel
theorem span28_clear_3 : span28.part (sigmoidAt span28.n span28.n) 768 256 = true := by decide +kernel
theorem span28_clear_01 : span28.part (sigmoidAt span28.n span28.n) 0 512 = true :=
  Span.join span28_clear_0 span28_clear_1 rfl rfl
theorem span28_clear_02 : span28.part (sigmoidAt span28.n span28.n) 0 768 = true :=
  Span.join span28_clear_01 span28_clear_2 rfl rfl
theorem span28_clear : span28.part (sigmoidAt span28.n span28.n) 0 span28.count = true :=
  Span.join span28_clear_02 span28_clear_3 rfl rfl

end AsIf.Sigmoid1
