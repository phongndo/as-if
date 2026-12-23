import AsIf.MathCore.MishRuns
import AsIf.MathCore.MishMain

/-! Sweeps of `mishf`, part 13. -/

namespace AsIf.Mish
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span112_clear_0 : span112.part (mishAt false span112.n span112.n) 0 256 = true := by decide +kernel
theorem span112_clear_1 : span112.part (mishAt false span112.n span112.n) 256 256 = true := by decide +kernel
theorem span112_clear_2 : span112.part (mishAt false span112.n span112.n) 512 256 = true := by decide +kernel
theorem span112_clear_3 : span112.part (mishAt false span112.n span112.n) 768 256 = true := by decide +kernel
theorem span112_clear_01 : span112.part (mishAt false span112.n span112.n) 0 512 = true :=
  Span.join span112_clear_0 span112_clear_1 rfl rfl
theorem span112_clear_02 : span112.part (mishAt false span112.n span112.n) 0 768 = true :=
  Span.join span112_clear_01 span112_clear_2 rfl rfl
theorem span112_clear : span112.part (mishAt false span112.n span112.n) 0 span112.count = true :=
  Span.join span112_clear_02 span112_clear_3 rfl rfl
theorem span113_clear_0 : span113.part (mishAt false span113.n span113.n) 0 256 = true := by decide +kernel
theorem span113_clear_1 : span113.part (mishAt false span113.n span113.n) 256 256 = true := by decide +kernel
theorem span113_clear_2 : span113.part (mishAt false span113.n span113.n) 512 256 = true := by decide +kernel
theorem span113_clear_3 : span113.part (mishAt false span113.n span113.n) 768 256 = true := by decide +kernel
theorem span113_clear_01 : span113.part (mishAt false span113.n span113.n) 0 512 = true :=
  Span.join span113_clear_0 span113_clear_1 rfl rfl
theorem span113_clear_02 : span113.part (mishAt false span113.n span113.n) 0 768 = true :=
  Span.join span113_clear_01 span113_clear_2 rfl rfl
theorem span113_clear : span113.part (mishAt false span113.n span113.n) 0 span113.count = true :=
  Span.join span113_clear_02 span113_clear_3 rfl rfl

end AsIf.Mish
