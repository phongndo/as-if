import AsIf.MathCore.LogcoshRuns
import AsIf.MathCore.LogcoshMain

/-! Sweeps of `logcoshf`, part 15. -/

namespace AsIf.Logcosh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span110_clear_0 : span110.part (makeAt span110.g span110.n 6 8) 0 128 = true := by decide +kernel
theorem span110_clear_1 : span110.part (makeAt span110.g span110.n 6 8) 128 128 = true := by decide +kernel
theorem span110_clear_2 : span110.part (makeAt span110.g span110.n 6 8) 256 128 = true := by decide +kernel
theorem span110_clear_3 : span110.part (makeAt span110.g span110.n 6 8) 384 128 = true := by decide +kernel
theorem span110_clear_4 : span110.part (makeAt span110.g span110.n 6 8) 512 128 = true := by decide +kernel
theorem span110_clear_5 : span110.part (makeAt span110.g span110.n 6 8) 640 128 = true := by decide +kernel
theorem span110_clear_6 : span110.part (makeAt span110.g span110.n 6 8) 768 128 = true := by decide +kernel
theorem span110_clear_7 : span110.part (makeAt span110.g span110.n 6 8) 896 128 = true := by decide +kernel
theorem span110_clear_01 : span110.part (makeAt span110.g span110.n 6 8) 0 256 = true :=
  Span.join span110_clear_0 span110_clear_1 rfl rfl
theorem span110_clear_02 : span110.part (makeAt span110.g span110.n 6 8) 0 384 = true :=
  Span.join span110_clear_01 span110_clear_2 rfl rfl
theorem span110_clear_03 : span110.part (makeAt span110.g span110.n 6 8) 0 512 = true :=
  Span.join span110_clear_02 span110_clear_3 rfl rfl
theorem span110_clear_04 : span110.part (makeAt span110.g span110.n 6 8) 0 640 = true :=
  Span.join span110_clear_03 span110_clear_4 rfl rfl
theorem span110_clear_05 : span110.part (makeAt span110.g span110.n 6 8) 0 768 = true :=
  Span.join span110_clear_04 span110_clear_5 rfl rfl
theorem span110_clear_06 : span110.part (makeAt span110.g span110.n 6 8) 0 896 = true :=
  Span.join span110_clear_05 span110_clear_6 rfl rfl
theorem span110_clear : span110.part (makeAt span110.g span110.n 6 8) 0 span110.count = true :=
  Span.join span110_clear_06 span110_clear_7 rfl rfl

end AsIf.Logcosh
