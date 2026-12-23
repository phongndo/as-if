import AsIf.MathCore.LogcoshRuns
import AsIf.MathCore.LogcoshMain

/-! Sweeps of `logcoshf`, part 2. -/

namespace AsIf.Logcosh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span3_clear_0 : span3.part (makeAt span3.g span3.n 6 8) 0 22 = true := by decide +kernel
theorem span3_clear_1 : span3.part (makeAt span3.g span3.n 6 8) 22 22 = true := by decide +kernel
theorem span3_clear_2 : span3.part (makeAt span3.g span3.n 6 8) 44 20 = true := by decide +kernel
theorem span3_clear_01 : span3.part (makeAt span3.g span3.n 6 8) 0 44 = true :=
  Span.join span3_clear_0 span3_clear_1 rfl rfl
theorem span3_clear : span3.part (makeAt span3.g span3.n 6 8) 0 span3.count = true :=
  Span.join span3_clear_01 span3_clear_2 rfl rfl
theorem span4_clear_0 : span4.part (makeAt span4.g span4.n 6 8) 0 22 = true := by decide +kernel
theorem span4_clear_1 : span4.part (makeAt span4.g span4.n 6 8) 22 22 = true := by decide +kernel
theorem span4_clear_2 : span4.part (makeAt span4.g span4.n 6 8) 44 20 = true := by decide +kernel
theorem span4_clear_01 : span4.part (makeAt span4.g span4.n 6 8) 0 44 = true :=
  Span.join span4_clear_0 span4_clear_1 rfl rfl
theorem span4_clear : span4.part (makeAt span4.g span4.n 6 8) 0 span4.count = true :=
  Span.join span4_clear_01 span4_clear_2 rfl rfl
theorem span5_clear_0 : span5.part (makeAt span5.g span5.n 6 8) 0 22 = true := by decide +kernel
theorem span5_clear_1 : span5.part (makeAt span5.g span5.n 6 8) 22 22 = true := by decide +kernel
theorem span5_clear_2 : span5.part (makeAt span5.g span5.n 6 8) 44 20 = true := by decide +kernel
theorem span5_clear_01 : span5.part (makeAt span5.g span5.n 6 8) 0 44 = true :=
  Span.join span5_clear_0 span5_clear_1 rfl rfl
theorem span5_clear : span5.part (makeAt span5.g span5.n 6 8) 0 span5.count = true :=
  Span.join span5_clear_01 span5_clear_2 rfl rfl

end AsIf.Logcosh
