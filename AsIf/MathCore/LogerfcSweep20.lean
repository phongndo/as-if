import AsIf.MathCore.LogerfcRuns
import AsIf.MathCore.LogerfcJob

/-! Sweeps of `logerfcf`, part 20. -/

namespace AsIf.Logerfc
open Sigmoid1 MathCore
open AsIf.Erf (kappa)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span478_clear_0 : span478.part (riseAt kappa span478.n 13) 0 32 = true := by decide +kernel
theorem span478_clear_1 : span478.part (riseAt kappa span478.n 13) 32 32 = true := by decide +kernel
theorem span478_clear : span478.part (riseAt kappa span478.n 13) 0 span478.count = true :=
  Span.join span478_clear_0 span478_clear_1 rfl rfl

end AsIf.Logerfc
