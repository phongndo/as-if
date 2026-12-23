import AsIf.MathCore.LogcoshRuns
import AsIf.MathCore.LogcoshMain

/-! Sweeps of `logcoshf`, part 12. -/

namespace AsIf.Logcosh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span107_clear_0 : span107.part (makeAt span107.g span107.n 6 8) 0 128 = true := by decide +kernel
theorem span107_clear_1 : span107.part (makeAt span107.g span107.n 6 8) 128 128 = true := by decide +kernel
theorem span107_clear_2 : span107.part (makeAt span107.g span107.n 6 8) 256 128 = true := by decide +kernel
theorem span107_clear_3 : span107.part (makeAt span107.g span107.n 6 8) 384 128 = true := by decide +kernel
theorem span107_clear_4 : span107.part (makeAt span107.g span107.n 6 8) 512 128 = true := by decide +kernel
theorem span107_clear_5 : span107.part (makeAt span107.g span107.n 6 8) 640 128 = true := by decide +kernel
theorem span107_clear_6 : span107.part (makeAt span107.g span107.n 6 8) 768 128 = true := by decide +kernel
theorem span107_clear_7 : span107.part (makeAt span107.g span107.n 6 8) 896 128 = true := by decide +kernel
theorem span107_clear_01 : span107.part (makeAt span107.g span107.n 6 8) 0 256 = true :=
  Span.join span107_clear_0 span107_clear_1 rfl rfl
theorem span107_clear_02 : span107.part (makeAt span107.g span107.n 6 8) 0 384 = true :=
  Span.join span107_clear_01 span107_clear_2 rfl rfl
theorem span107_clear_03 : span107.part (makeAt span107.g span107.n 6 8) 0 512 = true :=
  Span.join span107_clear_02 span107_clear_3 rfl rfl
theorem span107_clear_04 : span107.part (makeAt span107.g span107.n 6 8) 0 640 = true :=
  Span.join span107_clear_03 span107_clear_4 rfl rfl
theorem span107_clear_05 : span107.part (makeAt span107.g span107.n 6 8) 0 768 = true :=
  Span.join span107_clear_04 span107_clear_5 rfl rfl
theorem span107_clear_06 : span107.part (makeAt span107.g span107.n 6 8) 0 896 = true :=
  Span.join span107_clear_05 span107_clear_6 rfl rfl
theorem span107_clear : span107.part (makeAt span107.g span107.n 6 8) 0 span107.count = true :=
  Span.join span107_clear_06 span107_clear_7 rfl rfl

end AsIf.Logcosh
