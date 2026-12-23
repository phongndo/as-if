import AsIf.MathCore.LogcoshRuns
import AsIf.MathCore.LogcoshMain

/-! Sweeps of `logcoshf`, part 3. -/

namespace AsIf.Logcosh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span6_clear_0 : span6.part (makeAt span6.g span6.n 6 8) 0 22 = true := by decide +kernel
theorem span6_clear_1 : span6.part (makeAt span6.g span6.n 6 8) 22 22 = true := by decide +kernel
theorem span6_clear_2 : span6.part (makeAt span6.g span6.n 6 8) 44 20 = true := by decide +kernel
theorem span6_clear_01 : span6.part (makeAt span6.g span6.n 6 8) 0 44 = true :=
  Span.join span6_clear_0 span6_clear_1 rfl rfl
theorem span6_clear : span6.part (makeAt span6.g span6.n 6 8) 0 span6.count = true :=
  Span.join span6_clear_01 span6_clear_2 rfl rfl
theorem span7_clear_0 : span7.part (makeAt span7.g span7.n 6 8) 0 22 = true := by decide +kernel
theorem span7_clear_1 : span7.part (makeAt span7.g span7.n 6 8) 22 22 = true := by decide +kernel
theorem span7_clear_2 : span7.part (makeAt span7.g span7.n 6 8) 44 20 = true := by decide +kernel
theorem span7_clear_01 : span7.part (makeAt span7.g span7.n 6 8) 0 44 = true :=
  Span.join span7_clear_0 span7_clear_1 rfl rfl
theorem span7_clear : span7.part (makeAt span7.g span7.n 6 8) 0 span7.count = true :=
  Span.join span7_clear_01 span7_clear_2 rfl rfl
theorem span8_clear_0 : span8.part (makeAt span8.g span8.n 6 8) 0 22 = true := by decide +kernel
theorem span8_clear_1 : span8.part (makeAt span8.g span8.n 6 8) 22 22 = true := by decide +kernel
theorem span8_clear_2 : span8.part (makeAt span8.g span8.n 6 8) 44 20 = true := by decide +kernel
theorem span8_clear_01 : span8.part (makeAt span8.g span8.n 6 8) 0 44 = true :=
  Span.join span8_clear_0 span8_clear_1 rfl rfl
theorem span8_clear : span8.part (makeAt span8.g span8.n 6 8) 0 span8.count = true :=
  Span.join span8_clear_01 span8_clear_2 rfl rfl

end AsIf.Logcosh
