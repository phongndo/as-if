import AsIf.MathCore.LogcoshRuns
import AsIf.MathCore.LogcoshMain

/-! Sweeps of `logcoshf`, part 13. -/

namespace AsIf.Logcosh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span108_clear_0 : span108.part (makeAt span108.g span108.n 6 8) 0 128 = true := by decide +kernel
theorem span108_clear_1 : span108.part (makeAt span108.g span108.n 6 8) 128 128 = true := by decide +kernel
theorem span108_clear_2 : span108.part (makeAt span108.g span108.n 6 8) 256 128 = true := by decide +kernel
theorem span108_clear_3 : span108.part (makeAt span108.g span108.n 6 8) 384 128 = true := by decide +kernel
theorem span108_clear_4 : span108.part (makeAt span108.g span108.n 6 8) 512 128 = true := by decide +kernel
theorem span108_clear_5 : span108.part (makeAt span108.g span108.n 6 8) 640 128 = true := by decide +kernel
theorem span108_clear_6 : span108.part (makeAt span108.g span108.n 6 8) 768 128 = true := by decide +kernel
theorem span108_clear_7 : span108.part (makeAt span108.g span108.n 6 8) 896 128 = true := by decide +kernel
theorem span108_clear_01 : span108.part (makeAt span108.g span108.n 6 8) 0 256 = true :=
  Span.join span108_clear_0 span108_clear_1 rfl rfl
theorem span108_clear_02 : span108.part (makeAt span108.g span108.n 6 8) 0 384 = true :=
  Span.join span108_clear_01 span108_clear_2 rfl rfl
theorem span108_clear_03 : span108.part (makeAt span108.g span108.n 6 8) 0 512 = true :=
  Span.join span108_clear_02 span108_clear_3 rfl rfl
theorem span108_clear_04 : span108.part (makeAt span108.g span108.n 6 8) 0 640 = true :=
  Span.join span108_clear_03 span108_clear_4 rfl rfl
theorem span108_clear_05 : span108.part (makeAt span108.g span108.n 6 8) 0 768 = true :=
  Span.join span108_clear_04 span108_clear_5 rfl rfl
theorem span108_clear_06 : span108.part (makeAt span108.g span108.n 6 8) 0 896 = true :=
  Span.join span108_clear_05 span108_clear_6 rfl rfl
theorem span108_clear : span108.part (makeAt span108.g span108.n 6 8) 0 span108.count = true :=
  Span.join span108_clear_06 span108_clear_7 rfl rfl

end AsIf.Logcosh
