import AsIf.MathCore.MishRuns
import AsIf.MathCore.MishMain

/-! Sweeps of `mishf`, part 20. -/

namespace AsIf.Mish
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span11_clear_0 : span11.part (mishAt true span11.n span11.n) 0 205 = true := by decide +kernel
theorem span11_clear_1 : span11.part (mishAt true span11.n span11.n) 205 205 = true := by decide +kernel
theorem span11_clear_2 : span11.part (mishAt true span11.n span11.n) 410 205 = true := by decide +kernel
theorem span11_clear_3 : span11.part (mishAt true span11.n span11.n) 615 205 = true := by decide +kernel
theorem span11_clear_4 : span11.part (mishAt true span11.n span11.n) 820 205 = true := by decide +kernel
theorem span11_clear_01 : span11.part (mishAt true span11.n span11.n) 0 410 = true :=
  Span.join span11_clear_0 span11_clear_1 rfl rfl
theorem span11_clear_02 : span11.part (mishAt true span11.n span11.n) 0 615 = true :=
  Span.join span11_clear_01 span11_clear_2 rfl rfl
theorem span11_clear_03 : span11.part (mishAt true span11.n span11.n) 0 820 = true :=
  Span.join span11_clear_02 span11_clear_3 rfl rfl
theorem span11_clear : span11.part (mishAt true span11.n span11.n) 0 span11.count = true :=
  Span.join span11_clear_03 span11_clear_4 rfl rfl

end AsIf.Mish
