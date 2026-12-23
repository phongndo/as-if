import AsIf.MathCore.MishRuns
import AsIf.MathCore.MishMain

/-! Sweeps of `mishf`, part 10. -/

namespace AsIf.Mish
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span70_clear : span70.part (mishAt true span70.n span70.n) 0 span70.count = true := by decide +kernel
theorem span71_clear : span71.part (mishAt true span71.n span71.n) 0 span71.count = true := by decide +kernel
theorem span72_clear : span72.part (mishAt true span72.n span72.n) 0 span72.count = true := by decide +kernel
theorem span73_clear_0 : span73.part (mishAt true span73.n span73.n) 0 6 = true := by decide +kernel
theorem span73_clear_1 : span73.part (mishAt true span73.n span73.n) 6 5 = true := by decide +kernel
theorem span73_clear : span73.part (mishAt true span73.n span73.n) 0 span73.count = true :=
  Span.join span73_clear_0 span73_clear_1 rfl rfl
theorem span74_clear : span74.part (mishAt true span74.n span74.n) 0 span74.count = true := by decide +kernel
theorem span75_clear : span75.part (mishAt true span75.n span75.n) 0 span75.count = true := by decide +kernel
theorem span76_clear : span76.part (mishAt true span76.n span76.n) 0 span76.count = true := by decide +kernel
theorem span77_clear : span77.part (mishAt true span77.n span77.n) 0 span77.count = true := by decide +kernel
theorem span78_clear_0 : span78.part (mishAt true span78.n span78.n) 0 6 = true := by decide +kernel
theorem span78_clear_1 : span78.part (mishAt true span78.n span78.n) 6 5 = true := by decide +kernel
theorem span78_clear : span78.part (mishAt true span78.n span78.n) 0 span78.count = true :=
  Span.join span78_clear_0 span78_clear_1 rfl rfl
theorem span79_clear : span79.part (mishAt true span79.n span79.n) 0 span79.count = true := by decide +kernel
theorem span80_clear : span80.part (mishAt true span80.n span80.n) 0 span80.count = true := by decide +kernel
theorem span81_clear_0 : span81.part (mishAt true span81.n span81.n) 0 6 = true := by decide +kernel
theorem span81_clear_1 : span81.part (mishAt true span81.n span81.n) 6 5 = true := by decide +kernel
theorem span81_clear : span81.part (mishAt true span81.n span81.n) 0 span81.count = true :=
  Span.join span81_clear_0 span81_clear_1 rfl rfl
theorem span82_clear : span82.part (mishAt true span82.n span82.n) 0 span82.count = true := by decide +kernel
theorem span83_clear : span83.part (mishAt true span83.n span83.n) 0 span83.count = true := by decide +kernel
theorem span84_clear : span84.part (mishAt true span84.n span84.n) 0 span84.count = true := by decide +kernel
theorem span85_clear_0 : span85.part (mishAt true span85.n span85.n) 0 6 = true := by decide +kernel
theorem span85_clear_1 : span85.part (mishAt true span85.n span85.n) 6 5 = true := by decide +kernel
theorem span85_clear : span85.part (mishAt true span85.n span85.n) 0 span85.count = true :=
  Span.join span85_clear_0 span85_clear_1 rfl rfl

end AsIf.Mish
