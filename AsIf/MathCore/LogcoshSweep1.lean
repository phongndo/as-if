import AsIf.MathCore.LogcoshRuns
import AsIf.MathCore.LogcoshMain

/-! Sweeps of `logcoshf`, part 1. -/

namespace AsIf.Logcosh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span0_clear_0 : span0.part (makeAt span0.g span0.n 6 8) 0 22 = true := by decide +kernel
theorem span0_clear_1 : span0.part (makeAt span0.g span0.n 6 8) 22 22 = true := by decide +kernel
theorem span0_clear_2 : span0.part (makeAt span0.g span0.n 6 8) 44 20 = true := by decide +kernel
theorem span0_clear_01 : span0.part (makeAt span0.g span0.n 6 8) 0 44 = true :=
  Span.join span0_clear_0 span0_clear_1 rfl rfl
theorem span0_clear : span0.part (makeAt span0.g span0.n 6 8) 0 span0.count = true :=
  Span.join span0_clear_01 span0_clear_2 rfl rfl
theorem span1_clear_0 : span1.part (makeAt span1.g span1.n 6 8) 0 22 = true := by decide +kernel
theorem span1_clear_1 : span1.part (makeAt span1.g span1.n 6 8) 22 22 = true := by decide +kernel
theorem span1_clear_2 : span1.part (makeAt span1.g span1.n 6 8) 44 20 = true := by decide +kernel
theorem span1_clear_01 : span1.part (makeAt span1.g span1.n 6 8) 0 44 = true :=
  Span.join span1_clear_0 span1_clear_1 rfl rfl
theorem span1_clear : span1.part (makeAt span1.g span1.n 6 8) 0 span1.count = true :=
  Span.join span1_clear_01 span1_clear_2 rfl rfl
theorem span2_clear_0 : span2.part (makeAt span2.g span2.n 6 8) 0 22 = true := by decide +kernel
theorem span2_clear_1 : span2.part (makeAt span2.g span2.n 6 8) 22 22 = true := by decide +kernel
theorem span2_clear_2 : span2.part (makeAt span2.g span2.n 6 8) 44 20 = true := by decide +kernel
theorem span2_clear_01 : span2.part (makeAt span2.g span2.n 6 8) 0 44 = true :=
  Span.join span2_clear_0 span2_clear_1 rfl rfl
theorem span2_clear : span2.part (makeAt span2.g span2.n 6 8) 0 span2.count = true :=
  Span.join span2_clear_01 span2_clear_2 rfl rfl

end AsIf.Logcosh
