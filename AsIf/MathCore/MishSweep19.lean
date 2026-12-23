import AsIf.MathCore.MishRuns
import AsIf.MathCore.MishMain

/-! Sweeps of `mishf`, part 19. -/

namespace AsIf.Mish
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span9_clear_0 : span9.part (mishAt true span9.n span9.n) 0 205 = true := by decide +kernel
theorem span9_clear_1 : span9.part (mishAt true span9.n span9.n) 205 205 = true := by decide +kernel
theorem span9_clear_2 : span9.part (mishAt true span9.n span9.n) 410 205 = true := by decide +kernel
theorem span9_clear_3 : span9.part (mishAt true span9.n span9.n) 615 205 = true := by decide +kernel
theorem span9_clear_4 : span9.part (mishAt true span9.n span9.n) 820 205 = true := by decide +kernel
theorem span9_clear_01 : span9.part (mishAt true span9.n span9.n) 0 410 = true :=
  Span.join span9_clear_0 span9_clear_1 rfl rfl
theorem span9_clear_02 : span9.part (mishAt true span9.n span9.n) 0 615 = true :=
  Span.join span9_clear_01 span9_clear_2 rfl rfl
theorem span9_clear_03 : span9.part (mishAt true span9.n span9.n) 0 820 = true :=
  Span.join span9_clear_02 span9_clear_3 rfl rfl
theorem span9_clear : span9.part (mishAt true span9.n span9.n) 0 span9.count = true :=
  Span.join span9_clear_03 span9_clear_4 rfl rfl

end AsIf.Mish
