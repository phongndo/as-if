import AsIf.MathCore.ExprelRuns
import AsIf.MathCore.ExprelMain

/-! Sweeps of `exprelf`, part 11. -/

namespace AsIf.Exprel
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span70_clear_0 : span70.part (exprelAt span70.n span70.n) 0 256 = true := by decide +kernel
theorem span70_clear_1 : span70.part (exprelAt span70.n span70.n) 256 256 = true := by decide +kernel
theorem span70_clear_2 : span70.part (exprelAt span70.n span70.n) 512 256 = true := by decide +kernel
theorem span70_clear_3 : span70.part (exprelAt span70.n span70.n) 768 256 = true := by decide +kernel
theorem span70_clear_01 : span70.part (exprelAt span70.n span70.n) 0 512 = true :=
  Span.join span70_clear_0 span70_clear_1 rfl rfl
theorem span70_clear_02 : span70.part (exprelAt span70.n span70.n) 0 768 = true :=
  Span.join span70_clear_01 span70_clear_2 rfl rfl
theorem span70_clear : span70.part (exprelAt span70.n span70.n) 0 span70.count = true :=
  Span.join span70_clear_02 span70_clear_3 rfl rfl
theorem span71_clear_0 : span71.part (exprelAt span71.n span71.n) 0 256 = true := by decide +kernel
theorem span71_clear_1 : span71.part (exprelAt span71.n span71.n) 256 256 = true := by decide +kernel
theorem span71_clear : span71.part (exprelAt span71.n span71.n) 0 span71.count = true :=
  Span.join span71_clear_0 span71_clear_1 rfl rfl
theorem span72_clear_0 : span72.part (exprelAt span72.n span72.n) 0 256 = true := by decide +kernel
theorem span72_clear_1 : span72.part (exprelAt span72.n span72.n) 256 256 = true := by decide +kernel
theorem span72_clear : span72.part (exprelAt span72.n span72.n) 0 span72.count = true :=
  Span.join span72_clear_0 span72_clear_1 rfl rfl
theorem span73_clear : span73.part (exprelAt span73.n span73.n) 0 span73.count = true := by decide +kernel
theorem span74_clear : span74.part (exprelAt span74.n span74.n) 0 span74.count = true := by decide +kernel
theorem span75_clear : span75.part (exprelAt span75.n span75.n) 0 span75.count = true := by decide +kernel
theorem span76_clear : span76.part (exprelAt span76.n span76.n) 0 span76.count = true := by decide +kernel
theorem span77_clear : span77.part (exprelAt span77.n span77.n) 0 span77.count = true := by decide +kernel
theorem span78_clear : span78.part (exprelAt span78.n span78.n) 0 span78.count = true := by decide +kernel
theorem span79_clear : span79.part (exprelAt span79.n span79.n) 0 span79.count = true := by decide +kernel
theorem span80_clear : span80.part (exprelAt span80.n span80.n) 0 span80.count = true := by decide +kernel
theorem span81_clear : span81.part (exprelAt span81.n span81.n) 0 span81.count = true := by decide +kernel
theorem span82_clear : span82.part (exprelAt span82.n span82.n) 0 span82.count = true := by decide +kernel

end AsIf.Exprel
