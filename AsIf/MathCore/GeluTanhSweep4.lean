import AsIf.MathCore.GeluTanhRuns
import AsIf.MathCore.GeluTanhMain

/-! Sweeps of `gelu_tanhf`, part 4. -/

namespace AsIf.GeluTanh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span66_clear_0 : span66.part (geluAt true span66.n span66.n) 0 129 = true := by decide +kernel
theorem span66_clear_1 : span66.part (geluAt true span66.n span66.n) 129 128 = true := by decide +kernel
theorem span66_clear : span66.part (geluAt true span66.n span66.n) 0 span66.count = true :=
  Span.join span66_clear_0 span66_clear_1 rfl rfl
theorem span67_clear : span67.part (geluAt true span67.n span67.n) 0 span67.count = true := by decide +kernel
theorem span68_clear : span68.part (geluAt true span68.n span68.n) 0 span68.count = true := by decide +kernel
theorem span69_clear : span69.part (geluAt true span69.n span69.n) 0 span69.count = true := by decide +kernel
theorem span70_clear : span70.part (geluAt true span70.n span70.n) 0 span70.count = true := by decide +kernel
theorem span71_clear : span71.part (geluAt true span71.n span71.n) 0 span71.count = true := by decide +kernel
theorem span72_clear_0 : span72.part (geluAt true span72.n span72.n) 0 129 = true := by decide +kernel
theorem span72_clear_1 : span72.part (geluAt true span72.n span72.n) 129 128 = true := by decide +kernel
theorem span72_clear : span72.part (geluAt true span72.n span72.n) 0 span72.count = true :=
  Span.join span72_clear_0 span72_clear_1 rfl rfl
theorem span73_clear_0 : span73.part (geluAt true span73.n span73.n) 0 171 = true := by decide +kernel
theorem span73_clear_1 : span73.part (geluAt true span73.n span73.n) 171 171 = true := by decide +kernel
theorem span73_clear_2 : span73.part (geluAt true span73.n span73.n) 342 171 = true := by decide +kernel
theorem span73_clear_01 : span73.part (geluAt true span73.n span73.n) 0 342 = true :=
  Span.join span73_clear_0 span73_clear_1 rfl rfl
theorem span73_clear : span73.part (geluAt true span73.n span73.n) 0 span73.count = true :=
  Span.join span73_clear_01 span73_clear_2 rfl rfl
theorem span74_clear_0 : span74.part (geluAt true span74.n span74.n) 0 171 = true := by decide +kernel
theorem span74_clear_1 : span74.part (geluAt true span74.n span74.n) 171 171 = true := by decide +kernel
theorem span74_clear_2 : span74.part (geluAt true span74.n span74.n) 342 171 = true := by decide +kernel
theorem span74_clear_01 : span74.part (geluAt true span74.n span74.n) 0 342 = true :=
  Span.join span74_clear_0 span74_clear_1 rfl rfl
theorem span74_clear : span74.part (geluAt true span74.n span74.n) 0 span74.count = true :=
  Span.join span74_clear_01 span74_clear_2 rfl rfl
theorem span75_clear_0 : span75.part (geluAt true span75.n span75.n) 0 205 = true := by decide +kernel
theorem span75_clear_1 : span75.part (geluAt true span75.n span75.n) 205 205 = true := by decide +kernel
theorem span75_clear_2 : span75.part (geluAt true span75.n span75.n) 410 205 = true := by decide +kernel
theorem span75_clear_3 : span75.part (geluAt true span75.n span75.n) 615 205 = true := by decide +kernel
theorem span75_clear_4 : span75.part (geluAt true span75.n span75.n) 820 205 = true := by decide +kernel
theorem span75_clear_01 : span75.part (geluAt true span75.n span75.n) 0 410 = true :=
  Span.join span75_clear_0 span75_clear_1 rfl rfl
theorem span75_clear_02 : span75.part (geluAt true span75.n span75.n) 0 615 = true :=
  Span.join span75_clear_01 span75_clear_2 rfl rfl
theorem span75_clear_03 : span75.part (geluAt true span75.n span75.n) 0 820 = true :=
  Span.join span75_clear_02 span75_clear_3 rfl rfl
theorem span75_clear : span75.part (geluAt true span75.n span75.n) 0 span75.count = true :=
  Span.join span75_clear_03 span75_clear_4 rfl rfl

end AsIf.GeluTanh
