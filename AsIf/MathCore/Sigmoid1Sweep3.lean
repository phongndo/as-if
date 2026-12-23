import AsIf.MathCore.Sigmoid1Runs
import AsIf.MathCore.Sigmoid1Main

/-! Sweeps of `sigmoidf`, part 3. -/

namespace AsIf.Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span9_clear_0 : span9.part (sigmoidAt span9.n span9.n) 0 205 = true := by decide +kernel
theorem span9_clear_1 : span9.part (sigmoidAt span9.n span9.n) 205 205 = true := by decide +kernel
theorem span9_clear_2 : span9.part (sigmoidAt span9.n span9.n) 410 205 = true := by decide +kernel
theorem span9_clear_3 : span9.part (sigmoidAt span9.n span9.n) 615 205 = true := by decide +kernel
theorem span9_clear_4 : span9.part (sigmoidAt span9.n span9.n) 820 205 = true := by decide +kernel
theorem span9_clear_01 : span9.part (sigmoidAt span9.n span9.n) 0 410 = true :=
  Span.join span9_clear_0 span9_clear_1 rfl rfl
theorem span9_clear_02 : span9.part (sigmoidAt span9.n span9.n) 0 615 = true :=
  Span.join span9_clear_01 span9_clear_2 rfl rfl
theorem span9_clear_03 : span9.part (sigmoidAt span9.n span9.n) 0 820 = true :=
  Span.join span9_clear_02 span9_clear_3 rfl rfl
theorem span9_clear : span9.part (sigmoidAt span9.n span9.n) 0 span9.count = true :=
  Span.join span9_clear_03 span9_clear_4 rfl rfl
theorem span10_clear_0 : span10.part (sigmoidAt span10.n span10.n) 0 205 = true := by decide +kernel
theorem span10_clear_1 : span10.part (sigmoidAt span10.n span10.n) 205 205 = true := by decide +kernel
theorem span10_clear_2 : span10.part (sigmoidAt span10.n span10.n) 410 205 = true := by decide +kernel
theorem span10_clear_3 : span10.part (sigmoidAt span10.n span10.n) 615 205 = true := by decide +kernel
theorem span10_clear_4 : span10.part (sigmoidAt span10.n span10.n) 820 205 = true := by decide +kernel
theorem span10_clear_01 : span10.part (sigmoidAt span10.n span10.n) 0 410 = true :=
  Span.join span10_clear_0 span10_clear_1 rfl rfl
theorem span10_clear_02 : span10.part (sigmoidAt span10.n span10.n) 0 615 = true :=
  Span.join span10_clear_01 span10_clear_2 rfl rfl
theorem span10_clear_03 : span10.part (sigmoidAt span10.n span10.n) 0 820 = true :=
  Span.join span10_clear_02 span10_clear_3 rfl rfl
theorem span10_clear : span10.part (sigmoidAt span10.n span10.n) 0 span10.count = true :=
  Span.join span10_clear_03 span10_clear_4 rfl rfl

end AsIf.Sigmoid1
