import AsIf.MathCore.SoftplusRuns
import AsIf.MathCore.SoftplusMain

/-! Sweeps of `softplusf`, part 7. -/

namespace AsIf.Softplus
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span54_clear_0 : span54.part (softplusAt span54.n 6 8) 0 8 = true := by decide +kernel
theorem span54_clear_1 : span54.part (softplusAt span54.n 6 8) 8 8 = true := by decide +kernel
theorem span54_clear : span54.part (softplusAt span54.n 6 8) 0 span54.count = true :=
  Span.join span54_clear_0 span54_clear_1 rfl rfl
theorem span55_clear_0 : span55.part (softplusAt span55.n 6 8) 0 8 = true := by decide +kernel
theorem span55_clear_1 : span55.part (softplusAt span55.n 6 8) 8 8 = true := by decide +kernel
theorem span55_clear : span55.part (softplusAt span55.n 6 8) 0 span55.count = true :=
  Span.join span55_clear_0 span55_clear_1 rfl rfl
theorem span56_clear_0 : span56.part (softplusAt span56.n 6 8) 0 8 = true := by decide +kernel
theorem span56_clear_1 : span56.part (softplusAt span56.n 6 8) 8 8 = true := by decide +kernel
theorem span56_clear : span56.part (softplusAt span56.n 6 8) 0 span56.count = true :=
  Span.join span56_clear_0 span56_clear_1 rfl rfl
theorem span57_clear_0 : span57.part (softplusAt span57.n 6 8) 0 8 = true := by decide +kernel
theorem span57_clear_1 : span57.part (softplusAt span57.n 6 8) 8 8 = true := by decide +kernel
theorem span57_clear : span57.part (softplusAt span57.n 6 8) 0 span57.count = true :=
  Span.join span57_clear_0 span57_clear_1 rfl rfl
theorem span58_clear_0 : span58.part (softplusAt span58.n 6 8) 0 8 = true := by decide +kernel
theorem span58_clear_1 : span58.part (softplusAt span58.n 6 8) 8 8 = true := by decide +kernel
theorem span58_clear : span58.part (softplusAt span58.n 6 8) 0 span58.count = true :=
  Span.join span58_clear_0 span58_clear_1 rfl rfl
theorem span59_clear_0 : span59.part (softplusAt span59.n 6 8) 0 8 = true := by decide +kernel
theorem span59_clear_1 : span59.part (softplusAt span59.n 6 8) 8 8 = true := by decide +kernel
theorem span59_clear : span59.part (softplusAt span59.n 6 8) 0 span59.count = true :=
  Span.join span59_clear_0 span59_clear_1 rfl rfl
theorem span60_clear_0 : span60.part (softplusAt span60.n 6 8) 0 8 = true := by decide +kernel
theorem span60_clear_1 : span60.part (softplusAt span60.n 6 8) 8 8 = true := by decide +kernel
theorem span60_clear : span60.part (softplusAt span60.n 6 8) 0 span60.count = true :=
  Span.join span60_clear_0 span60_clear_1 rfl rfl
theorem span61_clear_0 : span61.part (softplusAt span61.n 6 8) 0 8 = true := by decide +kernel
theorem span61_clear_1 : span61.part (softplusAt span61.n 6 8) 8 8 = true := by decide +kernel
theorem span61_clear : span61.part (softplusAt span61.n 6 8) 0 span61.count = true :=
  Span.join span61_clear_0 span61_clear_1 rfl rfl
theorem span62_clear_0 : span62.part (softplusAt span62.n 6 8) 0 8 = true := by decide +kernel
theorem span62_clear_1 : span62.part (softplusAt span62.n 6 8) 8 8 = true := by decide +kernel
theorem span62_clear : span62.part (softplusAt span62.n 6 8) 0 span62.count = true :=
  Span.join span62_clear_0 span62_clear_1 rfl rfl
theorem span63_clear_0 : span63.part (softplusAt span63.n 6 8) 0 8 = true := by decide +kernel
theorem span63_clear_1 : span63.part (softplusAt span63.n 6 8) 8 8 = true := by decide +kernel
theorem span63_clear : span63.part (softplusAt span63.n 6 8) 0 span63.count = true :=
  Span.join span63_clear_0 span63_clear_1 rfl rfl
theorem span64_clear_0 : span64.part (softplusAt span64.n 6 8) 0 8 = true := by decide +kernel
theorem span64_clear_1 : span64.part (softplusAt span64.n 6 8) 8 8 = true := by decide +kernel
theorem span64_clear : span64.part (softplusAt span64.n 6 8) 0 span64.count = true :=
  Span.join span64_clear_0 span64_clear_1 rfl rfl

end AsIf.Softplus
