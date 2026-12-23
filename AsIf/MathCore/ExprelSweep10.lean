import AsIf.MathCore.ExprelRuns
import AsIf.MathCore.ExprelMain

/-! Sweeps of `exprelf`, part 10. -/

namespace AsIf.Exprel
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span65_clear_0 : span65.part (exprelAt span65.n span65.n) 0 256 = true := by decide +kernel
theorem span65_clear_1 : span65.part (exprelAt span65.n span65.n) 256 256 = true := by decide +kernel
theorem span65_clear_2 : span65.part (exprelAt span65.n span65.n) 512 256 = true := by decide +kernel
theorem span65_clear_3 : span65.part (exprelAt span65.n span65.n) 768 256 = true := by decide +kernel
theorem span65_clear_01 : span65.part (exprelAt span65.n span65.n) 0 512 = true :=
  Span.join span65_clear_0 span65_clear_1 rfl rfl
theorem span65_clear_02 : span65.part (exprelAt span65.n span65.n) 0 768 = true :=
  Span.join span65_clear_01 span65_clear_2 rfl rfl
theorem span65_clear : span65.part (exprelAt span65.n span65.n) 0 span65.count = true :=
  Span.join span65_clear_02 span65_clear_3 rfl rfl
theorem span66_clear_0 : span66.part (exprelAt span66.n span66.n) 0 229 = true := by decide +kernel
theorem span66_clear_1 : span66.part (exprelAt span66.n span66.n) 229 229 = true := by decide +kernel
theorem span66_clear_2 : span66.part (exprelAt span66.n span66.n) 458 229 = true := by decide +kernel
theorem span66_clear_3 : span66.part (exprelAt span66.n span66.n) 687 226 = true := by decide +kernel
theorem span66_clear_01 : span66.part (exprelAt span66.n span66.n) 0 458 = true :=
  Span.join span66_clear_0 span66_clear_1 rfl rfl
theorem span66_clear_02 : span66.part (exprelAt span66.n span66.n) 0 687 = true :=
  Span.join span66_clear_01 span66_clear_2 rfl rfl
theorem span66_clear : span66.part (exprelAt span66.n span66.n) 0 span66.count = true :=
  Span.join span66_clear_02 span66_clear_3 rfl rfl
theorem span67_clear : span67.part (exprelAt span67.n span67.n) 0 span67.count = true := by decide +kernel
theorem span68_clear : span68.part (exprelAt span68.n span68.n) 0 span68.count = true := by decide +kernel
theorem span69_clear : span69.part (exprelAt span69.n span69.n) 0 span69.count = true := by decide +kernel

end AsIf.Exprel
