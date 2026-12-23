import AsIf.MathCore.LogcoshRuns
import AsIf.MathCore.LogcoshMain

/-! Sweeps of `logcoshf`, part 14. -/

namespace AsIf.Logcosh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span109_clear_0 : span109.part (makeAt span109.g span109.n 6 8) 0 128 = true := by decide +kernel
theorem span109_clear_1 : span109.part (makeAt span109.g span109.n 6 8) 128 128 = true := by decide +kernel
theorem span109_clear_2 : span109.part (makeAt span109.g span109.n 6 8) 256 128 = true := by decide +kernel
theorem span109_clear_3 : span109.part (makeAt span109.g span109.n 6 8) 384 128 = true := by decide +kernel
theorem span109_clear_4 : span109.part (makeAt span109.g span109.n 6 8) 512 128 = true := by decide +kernel
theorem span109_clear_5 : span109.part (makeAt span109.g span109.n 6 8) 640 128 = true := by decide +kernel
theorem span109_clear_6 : span109.part (makeAt span109.g span109.n 6 8) 768 128 = true := by decide +kernel
theorem span109_clear_7 : span109.part (makeAt span109.g span109.n 6 8) 896 128 = true := by decide +kernel
theorem span109_clear_01 : span109.part (makeAt span109.g span109.n 6 8) 0 256 = true :=
  Span.join span109_clear_0 span109_clear_1 rfl rfl
theorem span109_clear_02 : span109.part (makeAt span109.g span109.n 6 8) 0 384 = true :=
  Span.join span109_clear_01 span109_clear_2 rfl rfl
theorem span109_clear_03 : span109.part (makeAt span109.g span109.n 6 8) 0 512 = true :=
  Span.join span109_clear_02 span109_clear_3 rfl rfl
theorem span109_clear_04 : span109.part (makeAt span109.g span109.n 6 8) 0 640 = true :=
  Span.join span109_clear_03 span109_clear_4 rfl rfl
theorem span109_clear_05 : span109.part (makeAt span109.g span109.n 6 8) 0 768 = true :=
  Span.join span109_clear_04 span109_clear_5 rfl rfl
theorem span109_clear_06 : span109.part (makeAt span109.g span109.n 6 8) 0 896 = true :=
  Span.join span109_clear_05 span109_clear_6 rfl rfl
theorem span109_clear : span109.part (makeAt span109.g span109.n 6 8) 0 span109.count = true :=
  Span.join span109_clear_06 span109_clear_7 rfl rfl

end AsIf.Logcosh
