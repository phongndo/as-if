import AsIf.MathCore.LogcoshRuns
import AsIf.MathCore.LogcoshMain

/-! Sweeps of `logcoshf`, part 7. -/

namespace AsIf.Logcosh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span45_clear_0 : span45.part (makeAt span45.g span45.n 6 8) 0 6 = true := by decide +kernel
theorem span45_clear_1 : span45.part (makeAt span45.g span45.n 6 8) 6 6 = true := by decide +kernel
theorem span45_clear_2 : span45.part (makeAt span45.g span45.n 6 8) 12 6 = true := by decide +kernel
theorem span45_clear_01 : span45.part (makeAt span45.g span45.n 6 8) 0 12 = true :=
  Span.join span45_clear_0 span45_clear_1 rfl rfl
theorem span45_clear : span45.part (makeAt span45.g span45.n 6 8) 0 span45.count = true :=
  Span.join span45_clear_01 span45_clear_2 rfl rfl
theorem span46_clear : span46.part (makeAt span46.g span46.n 6 8) 0 span46.count = true := by decide +kernel
theorem span47_clear : span47.part (makeAt span47.g span47.n 6 8) 0 span47.count = true := by decide +kernel
theorem span48_clear : span48.part (makeAt span48.g span48.n 6 8) 0 span48.count = true := by decide +kernel
theorem span49_clear : span49.part (makeAt span49.g span49.n 6 8) 0 span49.count = true := by decide +kernel
theorem span50_clear : span50.part (makeAt span50.g span50.n 6 8) 0 span50.count = true := by decide +kernel
theorem span51_clear : span51.part (makeAt span51.g span51.n 6 8) 0 span51.count = true := by decide +kernel
theorem span52_clear : span52.part (makeAt span52.g span52.n 6 8) 0 span52.count = true := by decide +kernel
theorem span53_clear : span53.part (makeAt span53.g span53.n 6 8) 0 span53.count = true := by decide +kernel
theorem span54_clear : span54.part (makeAt span54.g span54.n 6 8) 0 span54.count = true := by decide +kernel
theorem span55_clear : span55.part (makeAt span55.g span55.n 6 8) 0 span55.count = true := by decide +kernel
theorem span56_clear : span56.part (makeAt span56.g span56.n 6 8) 0 span56.count = true := by decide +kernel
theorem span57_clear : span57.part (makeAt span57.g span57.n 6 8) 0 span57.count = true := by decide +kernel
theorem span58_clear : span58.part (makeAt span58.g span58.n 6 8) 0 span58.count = true := by decide +kernel

end AsIf.Logcosh
