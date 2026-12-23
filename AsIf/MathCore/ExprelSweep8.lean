import AsIf.MathCore.ExprelRuns
import AsIf.MathCore.ExprelMain

/-! Sweeps of `exprelf`, part 8. -/

namespace AsIf.Exprel
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span62_clear_0 : span62.part (exprelAt span62.n span62.n) 0 256 = true := by decide +kernel
theorem span62_clear_1 : span62.part (exprelAt span62.n span62.n) 256 256 = true := by decide +kernel
theorem span62_clear_2 : span62.part (exprelAt span62.n span62.n) 512 256 = true := by decide +kernel
theorem span62_clear_3 : span62.part (exprelAt span62.n span62.n) 768 256 = true := by decide +kernel
theorem span62_clear_4 : span62.part (exprelAt span62.n span62.n) 1024 256 = true := by decide +kernel
theorem span62_clear_5 : span62.part (exprelAt span62.n span62.n) 1280 256 = true := by decide +kernel
theorem span62_clear_6 : span62.part (exprelAt span62.n span62.n) 1536 256 = true := by decide +kernel
theorem span62_clear_7 : span62.part (exprelAt span62.n span62.n) 1792 256 = true := by decide +kernel
theorem span62_clear_8 : span62.part (exprelAt span62.n span62.n) 2048 256 = true := by decide +kernel
theorem span62_clear_9 : span62.part (exprelAt span62.n span62.n) 2304 256 = true := by decide +kernel
theorem span62_clear_10 : span62.part (exprelAt span62.n span62.n) 2560 256 = true := by decide +kernel
theorem span62_clear_11 : span62.part (exprelAt span62.n span62.n) 2816 256 = true := by decide +kernel
theorem span62_clear_12 : span62.part (exprelAt span62.n span62.n) 3072 256 = true := by decide +kernel
theorem span62_clear_13 : span62.part (exprelAt span62.n span62.n) 3328 256 = true := by decide +kernel
theorem span62_clear_14 : span62.part (exprelAt span62.n span62.n) 3584 256 = true := by decide +kernel
theorem span62_clear_15 : span62.part (exprelAt span62.n span62.n) 3840 256 = true := by decide +kernel
theorem span62_clear_01 : span62.part (exprelAt span62.n span62.n) 0 512 = true :=
  Span.join span62_clear_0 span62_clear_1 rfl rfl
theorem span62_clear_02 : span62.part (exprelAt span62.n span62.n) 0 768 = true :=
  Span.join span62_clear_01 span62_clear_2 rfl rfl
theorem span62_clear_03 : span62.part (exprelAt span62.n span62.n) 0 1024 = true :=
  Span.join span62_clear_02 span62_clear_3 rfl rfl
theorem span62_clear_04 : span62.part (exprelAt span62.n span62.n) 0 1280 = true :=
  Span.join span62_clear_03 span62_clear_4 rfl rfl
theorem span62_clear_05 : span62.part (exprelAt span62.n span62.n) 0 1536 = true :=
  Span.join span62_clear_04 span62_clear_5 rfl rfl
theorem span62_clear_06 : span62.part (exprelAt span62.n span62.n) 0 1792 = true :=
  Span.join span62_clear_05 span62_clear_6 rfl rfl
theorem span62_clear_07 : span62.part (exprelAt span62.n span62.n) 0 2048 = true :=
  Span.join span62_clear_06 span62_clear_7 rfl rfl
theorem span62_clear_08 : span62.part (exprelAt span62.n span62.n) 0 2304 = true :=
  Span.join span62_clear_07 span62_clear_8 rfl rfl
theorem span62_clear_09 : span62.part (exprelAt span62.n span62.n) 0 2560 = true :=
  Span.join span62_clear_08 span62_clear_9 rfl rfl
theorem span62_clear_010 : span62.part (exprelAt span62.n span62.n) 0 2816 = true :=
  Span.join span62_clear_09 span62_clear_10 rfl rfl
theorem span62_clear_011 : span62.part (exprelAt span62.n span62.n) 0 3072 = true :=
  Span.join span62_clear_010 span62_clear_11 rfl rfl
theorem span62_clear_012 : span62.part (exprelAt span62.n span62.n) 0 3328 = true :=
  Span.join span62_clear_011 span62_clear_12 rfl rfl
theorem span62_clear_013 : span62.part (exprelAt span62.n span62.n) 0 3584 = true :=
  Span.join span62_clear_012 span62_clear_13 rfl rfl
theorem span62_clear_014 : span62.part (exprelAt span62.n span62.n) 0 3840 = true :=
  Span.join span62_clear_013 span62_clear_14 rfl rfl
theorem span62_clear : span62.part (exprelAt span62.n span62.n) 0 span62.count = true :=
  Span.join span62_clear_014 span62_clear_15 rfl rfl

end AsIf.Exprel
