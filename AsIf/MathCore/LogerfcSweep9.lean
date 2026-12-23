import AsIf.MathCore.LogerfcRuns
import AsIf.MathCore.LogerfcJob

/-! Sweeps of `logerfcf`, part 9. -/

namespace AsIf.Logerfc
open Sigmoid1 MathCore
open AsIf.Erf (kappa)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span226_clear_0 : span226.part (farAt 2 invKappa (2^48) 3 span226.n 8) 0 16 = true := by decide +kernel
theorem span226_clear_1 : span226.part (farAt 2 invKappa (2^48) 3 span226.n 8) 16 16 = true := by decide +kernel
theorem span226_clear_2 : span226.part (farAt 2 invKappa (2^48) 3 span226.n 8) 32 16 = true := by decide +kernel
theorem span226_clear_01 : span226.part (farAt 2 invKappa (2^48) 3 span226.n 8) 0 32 = true :=
  Span.join span226_clear_0 span226_clear_1 rfl rfl
theorem span226_clear : span226.part (farAt 2 invKappa (2^48) 3 span226.n 8) 0 span226.count = true :=
  Span.join span226_clear_01 span226_clear_2 rfl rfl

end AsIf.Logerfc
