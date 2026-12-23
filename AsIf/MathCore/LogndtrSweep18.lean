import AsIf.MathCore.LogndtrRuns
import AsIf.MathCore.LogndtrJob

/-! Sweeps of `logndtrf`, part 18. -/

namespace AsIf.Logndtr
open Sigmoid1 MathCore
open AsIf.Logerfc (Job fallAt lossAt farAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span97_clear_0 : span97.part (lossAt rootInv span97.n 12) 0 32 = true := by decide +kernel
theorem span97_clear_1 : span97.part (lossAt rootInv span97.n 12) 32 32 = true := by decide +kernel
theorem span97_clear_2 : span97.part (lossAt rootInv span97.n 12) 64 32 = true := by decide +kernel
theorem span97_clear_3 : span97.part (lossAt rootInv span97.n 12) 96 32 = true := by decide +kernel
theorem span97_clear_4 : span97.part (lossAt rootInv span97.n 12) 128 32 = true := by decide +kernel
theorem span97_clear_5 : span97.part (lossAt rootInv span97.n 12) 160 28 = true := by decide +kernel
theorem span97_upto_1 : span97.part (lossAt rootInv span97.n 12) 0 64 = true :=
  Span.join span97_clear_0 span97_clear_1 rfl rfl
theorem span97_upto_2 : span97.part (lossAt rootInv span97.n 12) 0 96 = true :=
  Span.join span97_upto_1 span97_clear_2 rfl rfl
theorem span97_upto_3 : span97.part (lossAt rootInv span97.n 12) 0 128 = true :=
  Span.join span97_upto_2 span97_clear_3 rfl rfl
theorem span97_upto_4 : span97.part (lossAt rootInv span97.n 12) 0 160 = true :=
  Span.join span97_upto_3 span97_clear_4 rfl rfl
theorem span97_clear : span97.part (lossAt rootInv span97.n 12) 0 span97.count = true :=
  Span.join span97_upto_4 span97_clear_5 rfl rfl

end AsIf.Logndtr
