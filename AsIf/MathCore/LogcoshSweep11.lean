import AsIf.MathCore.LogcoshRuns
import AsIf.MathCore.LogcoshMain

/-! Sweeps of `logcoshf`, part 11. -/

namespace AsIf.Logcosh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span101_clear : span101.part (makeAt span101.g span101.n 6 8) 0 span101.count = true := by decide +kernel
theorem span102_clear : span102.part (makeAt span102.g span102.n 6 8) 0 span102.count = true := by decide +kernel
theorem span103_clear : span103.part (makeAt span103.g span103.n 6 8) 0 span103.count = true := by decide +kernel
theorem span104_clear_0 : span104.part (makeAt span104.g span104.n 6 8) 0 14 = true := by decide +kernel
theorem span104_clear_1 : span104.part (makeAt span104.g span104.n 6 8) 14 14 = true := by decide +kernel
theorem span104_clear : span104.part (makeAt span104.g span104.n 6 8) 0 span104.count = true :=
  Span.join span104_clear_0 span104_clear_1 rfl rfl
theorem span105_clear : span105.part (makeAt span105.g span105.n 6 8) 0 span105.count = true := by decide +kernel
theorem span106_clear_0 : span106.part (makeAt span106.g span106.n 6 8) 0 17 = true := by decide +kernel
theorem span106_clear_1 : span106.part (makeAt span106.g span106.n 6 8) 17 16 = true := by decide +kernel
theorem span106_clear : span106.part (makeAt span106.g span106.n 6 8) 0 span106.count = true :=
  Span.join span106_clear_0 span106_clear_1 rfl rfl

end AsIf.Logcosh
