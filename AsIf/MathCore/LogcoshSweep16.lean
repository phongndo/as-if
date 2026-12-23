import AsIf.MathCore.LogcoshRuns
import AsIf.MathCore.LogcoshMain

/-! Sweeps of `logcoshf`, part 16. -/

namespace AsIf.Logcosh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span111_clear_0 : span111.part (makeAt span111.g span111.n 6 8) 0 128 = true := by decide +kernel
theorem span111_clear_1 : span111.part (makeAt span111.g span111.n 6 8) 128 128 = true := by decide +kernel
theorem span111_clear : span111.part (makeAt span111.g span111.n 6 8) 0 span111.count = true :=
  Span.join span111_clear_0 span111_clear_1 rfl rfl

end AsIf.Logcosh
