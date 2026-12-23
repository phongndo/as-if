import AsIf.MathCore.SiluRuns
import AsIf.MathCore.SiluMain

/-! Sweeps of `siluf`, part 5. -/

namespace AsIf.Silu
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span22_clear_0 : span22.part (siluAt true span22.n span22.n) 0 205 = true := by decide +kernel
theorem span22_clear_1 : span22.part (siluAt true span22.n span22.n) 205 205 = true := by decide +kernel
theorem span22_clear_2 : span22.part (siluAt true span22.n span22.n) 410 205 = true := by decide +kernel
theorem span22_clear_3 : span22.part (siluAt true span22.n span22.n) 615 205 = true := by decide +kernel
theorem span22_clear_4 : span22.part (siluAt true span22.n span22.n) 820 205 = true := by decide +kernel
theorem span22_clear_01 : span22.part (siluAt true span22.n span22.n) 0 410 = true :=
  Span.join span22_clear_0 span22_clear_1 rfl rfl
theorem span22_clear_02 : span22.part (siluAt true span22.n span22.n) 0 615 = true :=
  Span.join span22_clear_01 span22_clear_2 rfl rfl
theorem span22_clear_03 : span22.part (siluAt true span22.n span22.n) 0 820 = true :=
  Span.join span22_clear_02 span22_clear_3 rfl rfl
theorem span22_clear : span22.part (siluAt true span22.n span22.n) 0 span22.count = true :=
  Span.join span22_clear_03 span22_clear_4 rfl rfl
theorem span23_clear_0 : span23.part (siluAt true span23.n span23.n) 0 5 = true := by decide +kernel
theorem span23_clear_1 : span23.part (siluAt true span23.n span23.n) 5 5 = true := by decide +kernel
theorem span23_clear_2 : span23.part (siluAt true span23.n span23.n) 10 3 = true := by decide +kernel
theorem span23_clear_01 : span23.part (siluAt true span23.n span23.n) 0 10 = true :=
  Span.join span23_clear_0 span23_clear_1 rfl rfl
theorem span23_clear : span23.part (siluAt true span23.n span23.n) 0 span23.count = true :=
  Span.join span23_clear_01 span23_clear_2 rfl rfl
theorem span24_clear : span24.part (siluAt true span24.n span24.n) 0 span24.count = true := by decide +kernel
theorem span25_clear : span25.part (siluAt true span25.n span25.n) 0 span25.count = true := by decide +kernel
theorem span26_clear : span26.part (siluAt true span26.n span26.n) 0 span26.count = true := by decide +kernel
theorem span27_clear : span27.part (siluAt true span27.n span27.n) 0 span27.count = true := by decide +kernel
theorem span28_clear : span28.part (siluAt true span28.n span28.n) 0 span28.count = true := by decide +kernel
theorem span29_clear_0 : span29.part (siluAt true span29.n span29.n) 0 9 = true := by decide +kernel
theorem span29_clear_1 : span29.part (siluAt true span29.n span29.n) 9 8 = true := by decide +kernel
theorem span29_clear : span29.part (siluAt true span29.n span29.n) 0 span29.count = true :=
  Span.join span29_clear_0 span29_clear_1 rfl rfl
theorem span30_clear_0 : span30.part (siluAt true span30.n span30.n) 0 9 = true := by decide +kernel
theorem span30_clear_1 : span30.part (siluAt true span30.n span30.n) 9 8 = true := by decide +kernel
theorem span30_clear : span30.part (siluAt true span30.n span30.n) 0 span30.count = true :=
  Span.join span30_clear_0 span30_clear_1 rfl rfl
theorem span31_clear_0 : span31.part (siluAt true span31.n span31.n) 0 9 = true := by decide +kernel
theorem span31_clear_1 : span31.part (siluAt true span31.n span31.n) 9 8 = true := by decide +kernel
theorem span31_clear : span31.part (siluAt true span31.n span31.n) 0 span31.count = true :=
  Span.join span31_clear_0 span31_clear_1 rfl rfl
theorem span32_clear_0 : span32.part (siluAt true span32.n span32.n) 0 9 = true := by decide +kernel
theorem span32_clear_1 : span32.part (siluAt true span32.n span32.n) 9 8 = true := by decide +kernel
theorem span32_clear : span32.part (siluAt true span32.n span32.n) 0 span32.count = true :=
  Span.join span32_clear_0 span32_clear_1 rfl rfl
theorem span33_clear_0 : span33.part (siluAt true span33.n span33.n) 0 9 = true := by decide +kernel
theorem span33_clear_1 : span33.part (siluAt true span33.n span33.n) 9 8 = true := by decide +kernel
theorem span33_clear : span33.part (siluAt true span33.n span33.n) 0 span33.count = true :=
  Span.join span33_clear_0 span33_clear_1 rfl rfl

end AsIf.Silu
