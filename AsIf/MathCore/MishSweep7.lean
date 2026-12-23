import AsIf.MathCore.MishRuns
import AsIf.MathCore.MishMain

/-! Sweeps of `mishf`, part 7. -/

namespace AsIf.Mish
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span22_clear_0 : span22.part (mishAt true span22.n span22.n) 0 7 = true := by decide +kernel
theorem span22_clear_1 : span22.part (mishAt true span22.n span22.n) 7 6 = true := by decide +kernel
theorem span22_clear : span22.part (mishAt true span22.n span22.n) 0 span22.count = true :=
  Span.join span22_clear_0 span22_clear_1 rfl rfl
theorem span23_clear : span23.part (mishAt true span23.n span23.n) 0 span23.count = true := by decide +kernel
theorem span24_clear : span24.part (mishAt true span24.n span24.n) 0 span24.count = true := by decide +kernel
theorem span25_clear : span25.part (mishAt true span25.n span25.n) 0 span25.count = true := by decide +kernel
theorem span26_clear : span26.part (mishAt true span26.n span26.n) 0 span26.count = true := by decide +kernel
theorem span27_clear : span27.part (mishAt true span27.n span27.n) 0 span27.count = true := by decide +kernel
theorem span28_clear_0 : span28.part (mishAt true span28.n span28.n) 0 6 = true := by decide +kernel
theorem span28_clear_1 : span28.part (mishAt true span28.n span28.n) 6 6 = true := by decide +kernel
theorem span28_clear : span28.part (mishAt true span28.n span28.n) 0 span28.count = true :=
  Span.join span28_clear_0 span28_clear_1 rfl rfl
theorem span29_clear : span29.part (mishAt true span29.n span29.n) 0 span29.count = true := by decide +kernel
theorem span30_clear : span30.part (mishAt true span30.n span30.n) 0 span30.count = true := by decide +kernel
theorem span31_clear_0 : span31.part (mishAt true span31.n span31.n) 0 6 = true := by decide +kernel
theorem span31_clear_1 : span31.part (mishAt true span31.n span31.n) 6 6 = true := by decide +kernel
theorem span31_clear : span31.part (mishAt true span31.n span31.n) 0 span31.count = true :=
  Span.join span31_clear_0 span31_clear_1 rfl rfl
theorem span32_clear : span32.part (mishAt true span32.n span32.n) 0 span32.count = true := by decide +kernel
theorem span33_clear : span33.part (mishAt true span33.n span33.n) 0 span33.count = true := by decide +kernel
theorem span34_clear : span34.part (mishAt true span34.n span34.n) 0 span34.count = true := by decide +kernel
theorem span35_clear_0 : span35.part (mishAt true span35.n span35.n) 0 6 = true := by decide +kernel
theorem span35_clear_1 : span35.part (mishAt true span35.n span35.n) 6 5 = true := by decide +kernel
theorem span35_clear : span35.part (mishAt true span35.n span35.n) 0 span35.count = true :=
  Span.join span35_clear_0 span35_clear_1 rfl rfl
theorem span36_clear_0 : span36.part (mishAt true span36.n span36.n) 0 9 = true := by decide +kernel
theorem span36_clear_1 : span36.part (mishAt true span36.n span36.n) 9 8 = true := by decide +kernel
theorem span36_clear : span36.part (mishAt true span36.n span36.n) 0 span36.count = true :=
  Span.join span36_clear_0 span36_clear_1 rfl rfl
theorem span37_clear : span37.part (mishAt true span37.n span37.n) 0 span37.count = true := by decide +kernel

end AsIf.Mish
