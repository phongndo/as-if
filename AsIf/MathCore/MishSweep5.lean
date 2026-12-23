import AsIf.MathCore.MishRuns
import AsIf.MathCore.MishMain

/-! Sweeps of `mishf`, part 5. -/

namespace AsIf.Mish
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span10_clear_0 : span10.part (mishAt true span10.n span10.n) 0 205 = true := by decide +kernel
theorem span10_clear_1 : span10.part (mishAt true span10.n span10.n) 205 205 = true := by decide +kernel
theorem span10_clear_2 : span10.part (mishAt true span10.n span10.n) 410 205 = true := by decide +kernel
theorem span10_clear_3 : span10.part (mishAt true span10.n span10.n) 615 205 = true := by decide +kernel
theorem span10_clear_4 : span10.part (mishAt true span10.n span10.n) 820 205 = true := by decide +kernel
theorem span10_clear_01 : span10.part (mishAt true span10.n span10.n) 0 410 = true :=
  Span.join span10_clear_0 span10_clear_1 rfl rfl
theorem span10_clear_02 : span10.part (mishAt true span10.n span10.n) 0 615 = true :=
  Span.join span10_clear_01 span10_clear_2 rfl rfl
theorem span10_clear_03 : span10.part (mishAt true span10.n span10.n) 0 820 = true :=
  Span.join span10_clear_02 span10_clear_3 rfl rfl
theorem span10_clear : span10.part (mishAt true span10.n span10.n) 0 span10.count = true :=
  Span.join span10_clear_03 span10_clear_4 rfl rfl

end AsIf.Mish
