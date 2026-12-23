import AsIf.MathCore.ExprelRuns
import AsIf.MathCore.ExprelMain

/-! Sweeps of `exprelf`, part 9. -/

namespace AsIf.Exprel
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span63_clear_0 : span63.part (exprelAt span63.n span63.n) 0 256 = true := by decide +kernel
theorem span63_clear_1 : span63.part (exprelAt span63.n span63.n) 256 256 = true := by decide +kernel
theorem span63_clear_2 : span63.part (exprelAt span63.n span63.n) 512 256 = true := by decide +kernel
theorem span63_clear_3 : span63.part (exprelAt span63.n span63.n) 768 256 = true := by decide +kernel
theorem span63_clear_4 : span63.part (exprelAt span63.n span63.n) 1024 256 = true := by decide +kernel
theorem span63_clear_5 : span63.part (exprelAt span63.n span63.n) 1280 256 = true := by decide +kernel
theorem span63_clear_6 : span63.part (exprelAt span63.n span63.n) 1536 256 = true := by decide +kernel
theorem span63_clear_01 : span63.part (exprelAt span63.n span63.n) 0 512 = true :=
  Span.join span63_clear_0 span63_clear_1 rfl rfl
theorem span63_clear_02 : span63.part (exprelAt span63.n span63.n) 0 768 = true :=
  Span.join span63_clear_01 span63_clear_2 rfl rfl
theorem span63_clear_03 : span63.part (exprelAt span63.n span63.n) 0 1024 = true :=
  Span.join span63_clear_02 span63_clear_3 rfl rfl
theorem span63_clear_04 : span63.part (exprelAt span63.n span63.n) 0 1280 = true :=
  Span.join span63_clear_03 span63_clear_4 rfl rfl
theorem span63_clear_05 : span63.part (exprelAt span63.n span63.n) 0 1536 = true :=
  Span.join span63_clear_04 span63_clear_5 rfl rfl
theorem span63_clear : span63.part (exprelAt span63.n span63.n) 0 span63.count = true :=
  Span.join span63_clear_05 span63_clear_6 rfl rfl
theorem span64_clear : span64.part (exprelAt span64.n span64.n) 0 span64.count = true := by decide +kernel

end AsIf.Exprel
