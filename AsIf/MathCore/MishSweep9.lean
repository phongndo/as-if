import AsIf.MathCore.MishRuns
import AsIf.MathCore.MishMain

/-! Sweeps of `mishf`, part 9. -/

namespace AsIf.Mish
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span54_clear_0 : span54.part (mishAt true span54.n span54.n) 0 6 = true := by decide +kernel
theorem span54_clear_1 : span54.part (mishAt true span54.n span54.n) 6 5 = true := by decide +kernel
theorem span54_clear : span54.part (mishAt true span54.n span54.n) 0 span54.count = true :=
  Span.join span54_clear_0 span54_clear_1 rfl rfl
theorem span55_clear : span55.part (mishAt true span55.n span55.n) 0 span55.count = true := by decide +kernel
theorem span56_clear : span56.part (mishAt true span56.n span56.n) 0 span56.count = true := by decide +kernel
theorem span57_clear : span57.part (mishAt true span57.n span57.n) 0 span57.count = true := by decide +kernel
theorem span58_clear : span58.part (mishAt true span58.n span58.n) 0 span58.count = true := by decide +kernel
theorem span59_clear_0 : span59.part (mishAt true span59.n span59.n) 0 6 = true := by decide +kernel
theorem span59_clear_1 : span59.part (mishAt true span59.n span59.n) 6 5 = true := by decide +kernel
theorem span59_clear : span59.part (mishAt true span59.n span59.n) 0 span59.count = true :=
  Span.join span59_clear_0 span59_clear_1 rfl rfl
theorem span60_clear_0 : span60.part (mishAt true span60.n span60.n) 0 9 = true := by decide +kernel
theorem span60_clear_1 : span60.part (mishAt true span60.n span60.n) 9 8 = true := by decide +kernel
theorem span60_clear : span60.part (mishAt true span60.n span60.n) 0 span60.count = true :=
  Span.join span60_clear_0 span60_clear_1 rfl rfl
theorem span61_clear : span61.part (mishAt true span61.n span61.n) 0 span61.count = true := by decide +kernel
theorem span62_clear : span62.part (mishAt true span62.n span62.n) 0 span62.count = true := by decide +kernel
theorem span63_clear : span63.part (mishAt true span63.n span63.n) 0 span63.count = true := by decide +kernel
theorem span64_clear_0 : span64.part (mishAt true span64.n span64.n) 0 6 = true := by decide +kernel
theorem span64_clear_1 : span64.part (mishAt true span64.n span64.n) 6 5 = true := by decide +kernel
theorem span64_clear : span64.part (mishAt true span64.n span64.n) 0 span64.count = true :=
  Span.join span64_clear_0 span64_clear_1 rfl rfl
theorem span65_clear : span65.part (mishAt true span65.n span65.n) 0 span65.count = true := by decide +kernel
theorem span66_clear : span66.part (mishAt true span66.n span66.n) 0 span66.count = true := by decide +kernel
theorem span67_clear_0 : span67.part (mishAt true span67.n span67.n) 0 6 = true := by decide +kernel
theorem span67_clear_1 : span67.part (mishAt true span67.n span67.n) 6 5 = true := by decide +kernel
theorem span67_clear : span67.part (mishAt true span67.n span67.n) 0 span67.count = true :=
  Span.join span67_clear_0 span67_clear_1 rfl rfl
theorem span68_clear : span68.part (mishAt true span68.n span68.n) 0 span68.count = true := by decide +kernel
theorem span69_clear : span69.part (mishAt true span69.n span69.n) 0 span69.count = true := by decide +kernel

end AsIf.Mish
