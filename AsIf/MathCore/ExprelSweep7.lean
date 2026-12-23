import AsIf.MathCore.ExprelRuns
import AsIf.MathCore.ExprelMain

/-! Sweeps of `exprelf`, part 7. -/

namespace AsIf.Exprel
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span61_clear_0 : span61.part (exprelAt span61.n span61.n) 0 251 = true := by decide +kernel
theorem span61_clear_1 : span61.part (exprelAt span61.n span61.n) 251 251 = true := by decide +kernel
theorem span61_clear_2 : span61.part (exprelAt span61.n span61.n) 502 251 = true := by decide +kernel
theorem span61_clear_3 : span61.part (exprelAt span61.n span61.n) 753 251 = true := by decide +kernel
theorem span61_clear_4 : span61.part (exprelAt span61.n span61.n) 1004 251 = true := by decide +kernel
theorem span61_clear_5 : span61.part (exprelAt span61.n span61.n) 1255 251 = true := by decide +kernel
theorem span61_clear_6 : span61.part (exprelAt span61.n span61.n) 1506 251 = true := by decide +kernel
theorem span61_clear_7 : span61.part (exprelAt span61.n span61.n) 1757 251 = true := by decide +kernel
theorem span61_clear_8 : span61.part (exprelAt span61.n span61.n) 2008 251 = true := by decide +kernel
theorem span61_clear_9 : span61.part (exprelAt span61.n span61.n) 2259 251 = true := by decide +kernel
theorem span61_clear_10 : span61.part (exprelAt span61.n span61.n) 2510 251 = true := by decide +kernel
theorem span61_clear_11 : span61.part (exprelAt span61.n span61.n) 2761 251 = true := by decide +kernel
theorem span61_clear_12 : span61.part (exprelAt span61.n span61.n) 3012 251 = true := by decide +kernel
theorem span61_clear_13 : span61.part (exprelAt span61.n span61.n) 3263 251 = true := by decide +kernel
theorem span61_clear_14 : span61.part (exprelAt span61.n span61.n) 3514 237 = true := by decide +kernel
theorem span61_clear_01 : span61.part (exprelAt span61.n span61.n) 0 502 = true :=
  Span.join span61_clear_0 span61_clear_1 rfl rfl
theorem span61_clear_02 : span61.part (exprelAt span61.n span61.n) 0 753 = true :=
  Span.join span61_clear_01 span61_clear_2 rfl rfl
theorem span61_clear_03 : span61.part (exprelAt span61.n span61.n) 0 1004 = true :=
  Span.join span61_clear_02 span61_clear_3 rfl rfl
theorem span61_clear_04 : span61.part (exprelAt span61.n span61.n) 0 1255 = true :=
  Span.join span61_clear_03 span61_clear_4 rfl rfl
theorem span61_clear_05 : span61.part (exprelAt span61.n span61.n) 0 1506 = true :=
  Span.join span61_clear_04 span61_clear_5 rfl rfl
theorem span61_clear_06 : span61.part (exprelAt span61.n span61.n) 0 1757 = true :=
  Span.join span61_clear_05 span61_clear_6 rfl rfl
theorem span61_clear_07 : span61.part (exprelAt span61.n span61.n) 0 2008 = true :=
  Span.join span61_clear_06 span61_clear_7 rfl rfl
theorem span61_clear_08 : span61.part (exprelAt span61.n span61.n) 0 2259 = true :=
  Span.join span61_clear_07 span61_clear_8 rfl rfl
theorem span61_clear_09 : span61.part (exprelAt span61.n span61.n) 0 2510 = true :=
  Span.join span61_clear_08 span61_clear_9 rfl rfl
theorem span61_clear_010 : span61.part (exprelAt span61.n span61.n) 0 2761 = true :=
  Span.join span61_clear_09 span61_clear_10 rfl rfl
theorem span61_clear_011 : span61.part (exprelAt span61.n span61.n) 0 3012 = true :=
  Span.join span61_clear_010 span61_clear_11 rfl rfl
theorem span61_clear_012 : span61.part (exprelAt span61.n span61.n) 0 3263 = true :=
  Span.join span61_clear_011 span61_clear_12 rfl rfl
theorem span61_clear_013 : span61.part (exprelAt span61.n span61.n) 0 3514 = true :=
  Span.join span61_clear_012 span61_clear_13 rfl rfl
theorem span61_clear : span61.part (exprelAt span61.n span61.n) 0 span61.count = true :=
  Span.join span61_clear_013 span61_clear_14 rfl rfl

end AsIf.Exprel
