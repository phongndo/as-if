import AsIf.MathCore.ExprelRuns
import AsIf.MathCore.ExprelMain

/-! Sweeps of `exprelf`, part 2. -/

namespace AsIf.Exprel
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span4_clear_0 : span4.part (exprelAt span4.n span4.n) 0 205 = true := by decide +kernel
theorem span4_clear_1 : span4.part (exprelAt span4.n span4.n) 205 205 = true := by decide +kernel
theorem span4_clear_2 : span4.part (exprelAt span4.n span4.n) 410 205 = true := by decide +kernel
theorem span4_clear_3 : span4.part (exprelAt span4.n span4.n) 615 205 = true := by decide +kernel
theorem span4_clear_4 : span4.part (exprelAt span4.n span4.n) 820 205 = true := by decide +kernel
theorem span4_clear_01 : span4.part (exprelAt span4.n span4.n) 0 410 = true :=
  Span.join span4_clear_0 span4_clear_1 rfl rfl
theorem span4_clear_02 : span4.part (exprelAt span4.n span4.n) 0 615 = true :=
  Span.join span4_clear_01 span4_clear_2 rfl rfl
theorem span4_clear_03 : span4.part (exprelAt span4.n span4.n) 0 820 = true :=
  Span.join span4_clear_02 span4_clear_3 rfl rfl
theorem span4_clear : span4.part (exprelAt span4.n span4.n) 0 span4.count = true :=
  Span.join span4_clear_03 span4_clear_4 rfl rfl
theorem span5_clear_0 : span5.part (exprelAt span5.n span5.n) 0 205 = true := by decide +kernel
theorem span5_clear_1 : span5.part (exprelAt span5.n span5.n) 205 205 = true := by decide +kernel
theorem span5_clear_2 : span5.part (exprelAt span5.n span5.n) 410 205 = true := by decide +kernel
theorem span5_clear_3 : span5.part (exprelAt span5.n span5.n) 615 205 = true := by decide +kernel
theorem span5_clear_4 : span5.part (exprelAt span5.n span5.n) 820 205 = true := by decide +kernel
theorem span5_clear_01 : span5.part (exprelAt span5.n span5.n) 0 410 = true :=
  Span.join span5_clear_0 span5_clear_1 rfl rfl
theorem span5_clear_02 : span5.part (exprelAt span5.n span5.n) 0 615 = true :=
  Span.join span5_clear_01 span5_clear_2 rfl rfl
theorem span5_clear_03 : span5.part (exprelAt span5.n span5.n) 0 820 = true :=
  Span.join span5_clear_02 span5_clear_3 rfl rfl
theorem span5_clear : span5.part (exprelAt span5.n span5.n) 0 span5.count = true :=
  Span.join span5_clear_03 span5_clear_4 rfl rfl

end AsIf.Exprel
