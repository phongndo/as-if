import AsIf.MathCore.ExprelRuns
import AsIf.MathCore.ExprelMain

/-! Sweeps of `exprelf`, part 6. -/

namespace AsIf.Exprel
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span53_clear_0 : span53.part (exprelAt span53.n span53.n) 0 9 = true := by decide +kernel
theorem span53_clear_1 : span53.part (exprelAt span53.n span53.n) 9 8 = true := by decide +kernel
theorem span53_clear : span53.part (exprelAt span53.n span53.n) 0 span53.count = true :=
  Span.join span53_clear_0 span53_clear_1 rfl rfl
theorem span54_clear_0 : span54.part (exprelAt span54.n span54.n) 0 9 = true := by decide +kernel
theorem span54_clear_1 : span54.part (exprelAt span54.n span54.n) 9 8 = true := by decide +kernel
theorem span54_clear : span54.part (exprelAt span54.n span54.n) 0 span54.count = true :=
  Span.join span54_clear_0 span54_clear_1 rfl rfl
theorem span55_clear_0 : span55.part (exprelAt span55.n span55.n) 0 9 = true := by decide +kernel
theorem span55_clear_1 : span55.part (exprelAt span55.n span55.n) 9 8 = true := by decide +kernel
theorem span55_clear : span55.part (exprelAt span55.n span55.n) 0 span55.count = true :=
  Span.join span55_clear_0 span55_clear_1 rfl rfl
theorem span56_clear_0 : span56.part (exprelAt span56.n span56.n) 0 9 = true := by decide +kernel
theorem span56_clear_1 : span56.part (exprelAt span56.n span56.n) 9 8 = true := by decide +kernel
theorem span56_clear : span56.part (exprelAt span56.n span56.n) 0 span56.count = true :=
  Span.join span56_clear_0 span56_clear_1 rfl rfl
theorem span57_clear_0 : span57.part (exprelAt span57.n span57.n) 0 9 = true := by decide +kernel
theorem span57_clear_1 : span57.part (exprelAt span57.n span57.n) 9 8 = true := by decide +kernel
theorem span57_clear : span57.part (exprelAt span57.n span57.n) 0 span57.count = true :=
  Span.join span57_clear_0 span57_clear_1 rfl rfl
theorem span58_clear_0 : span58.part (exprelAt span58.n span58.n) 0 9 = true := by decide +kernel
theorem span58_clear_1 : span58.part (exprelAt span58.n span58.n) 9 8 = true := by decide +kernel
theorem span58_clear : span58.part (exprelAt span58.n span58.n) 0 span58.count = true :=
  Span.join span58_clear_0 span58_clear_1 rfl rfl
theorem span59_clear_0 : span59.part (exprelAt span59.n span59.n) 0 9 = true := by decide +kernel
theorem span59_clear_1 : span59.part (exprelAt span59.n span59.n) 9 8 = true := by decide +kernel
theorem span59_clear : span59.part (exprelAt span59.n span59.n) 0 span59.count = true :=
  Span.join span59_clear_0 span59_clear_1 rfl rfl
theorem span60_clear_0 : span60.part (exprelAt span60.n span60.n) 0 9 = true := by decide +kernel
theorem span60_clear_1 : span60.part (exprelAt span60.n span60.n) 9 8 = true := by decide +kernel
theorem span60_clear : span60.part (exprelAt span60.n span60.n) 0 span60.count = true :=
  Span.join span60_clear_0 span60_clear_1 rfl rfl

end AsIf.Exprel
