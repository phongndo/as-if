import AsIf.MathCore.ExprelRuns
import AsIf.MathCore.ExprelMain

/-! Sweeps of `exprelf`, part 1. -/

namespace AsIf.Exprel
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span0_clear_0 : span0.part (exprelAt span0.n span0.n) 0 129 = true := by decide +kernel
theorem span0_clear_1 : span0.part (exprelAt span0.n span0.n) 129 128 = true := by decide +kernel
theorem span0_clear : span0.part (exprelAt span0.n span0.n) 0 span0.count = true :=
  Span.join span0_clear_0 span0_clear_1 rfl rfl
theorem span1_clear : span1.part (exprelAt span1.n span1.n) 0 span1.count = true := by decide +kernel
theorem span2_clear : span2.part (exprelAt span2.n span2.n) 0 span2.count = true := by decide +kernel
theorem span3_clear_0 : span3.part (exprelAt span3.n span3.n) 0 225 = true := by decide +kernel
theorem span3_clear_1 : span3.part (exprelAt span3.n span3.n) 225 225 = true := by decide +kernel
theorem span3_clear_2 : span3.part (exprelAt span3.n span3.n) 450 225 = true := by decide +kernel
theorem span3_clear_3 : span3.part (exprelAt span3.n span3.n) 675 225 = true := by decide +kernel
theorem span3_clear_4 : span3.part (exprelAt span3.n span3.n) 900 225 = true := by decide +kernel
theorem span3_clear_5 : span3.part (exprelAt span3.n span3.n) 1125 225 = true := by decide +kernel
theorem span3_clear_6 : span3.part (exprelAt span3.n span3.n) 1350 225 = true := by decide +kernel
theorem span3_clear_7 : span3.part (exprelAt span3.n span3.n) 1575 218 = true := by decide +kernel
theorem span3_clear_01 : span3.part (exprelAt span3.n span3.n) 0 450 = true :=
  Span.join span3_clear_0 span3_clear_1 rfl rfl
theorem span3_clear_02 : span3.part (exprelAt span3.n span3.n) 0 675 = true :=
  Span.join span3_clear_01 span3_clear_2 rfl rfl
theorem span3_clear_03 : span3.part (exprelAt span3.n span3.n) 0 900 = true :=
  Span.join span3_clear_02 span3_clear_3 rfl rfl
theorem span3_clear_04 : span3.part (exprelAt span3.n span3.n) 0 1125 = true :=
  Span.join span3_clear_03 span3_clear_4 rfl rfl
theorem span3_clear_05 : span3.part (exprelAt span3.n span3.n) 0 1350 = true :=
  Span.join span3_clear_04 span3_clear_5 rfl rfl
theorem span3_clear_06 : span3.part (exprelAt span3.n span3.n) 0 1575 = true :=
  Span.join span3_clear_05 span3_clear_6 rfl rfl
theorem span3_clear : span3.part (exprelAt span3.n span3.n) 0 span3.count = true :=
  Span.join span3_clear_06 span3_clear_7 rfl rfl

end AsIf.Exprel
