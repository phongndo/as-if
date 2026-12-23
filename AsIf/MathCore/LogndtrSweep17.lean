import AsIf.MathCore.LogndtrRuns
import AsIf.MathCore.LogndtrJob

/-! Sweeps of `logndtrf`, part 17. -/

namespace AsIf.Logndtr
open Sigmoid1 MathCore
open AsIf.Logerfc (Job fallAt lossAt farAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span130_clear_0 : span130.part (lossAt rootInv span130.n 12) 0 32 = true := by decide +kernel
theorem span130_clear_1 : span130.part (lossAt rootInv span130.n 12) 32 19 = true := by decide +kernel
theorem span130_clear : span130.part (lossAt rootInv span130.n 12) 0 span130.count = true :=
  Span.join span130_clear_0 span130_clear_1 rfl rfl
theorem span141_clear_0 : span141.part (lossAt rootInv span141.n 12) 0 32 = true := by decide +kernel
theorem span141_clear_1 : span141.part (lossAt rootInv span141.n 12) 32 16 = true := by decide +kernel
theorem span141_clear : span141.part (lossAt rootInv span141.n 12) 0 span141.count = true :=
  Span.join span141_clear_0 span141_clear_1 rfl rfl
theorem span177_clear_0 : span177.part (lossAt rootInv span177.n 12) 0 32 = true := by decide +kernel
theorem span177_clear_1 : span177.part (lossAt rootInv span177.n 12) 32 32 = true := by decide +kernel
theorem span177_clear_2 : span177.part (lossAt rootInv span177.n 12) 64 32 = true := by decide +kernel
theorem span177_clear_3 : span177.part (lossAt rootInv span177.n 12) 96 32 = true := by decide +kernel
theorem span177_clear_4 : span177.part (lossAt rootInv span177.n 12) 128 32 = true := by decide +kernel
theorem span177_clear_5 : span177.part (lossAt rootInv span177.n 12) 160 7 = true := by decide +kernel
theorem span177_upto_1 : span177.part (lossAt rootInv span177.n 12) 0 64 = true :=
  Span.join span177_clear_0 span177_clear_1 rfl rfl
theorem span177_upto_2 : span177.part (lossAt rootInv span177.n 12) 0 96 = true :=
  Span.join span177_upto_1 span177_clear_2 rfl rfl
theorem span177_upto_3 : span177.part (lossAt rootInv span177.n 12) 0 128 = true :=
  Span.join span177_upto_2 span177_clear_3 rfl rfl
theorem span177_upto_4 : span177.part (lossAt rootInv span177.n 12) 0 160 = true :=
  Span.join span177_upto_3 span177_clear_4 rfl rfl
theorem span177_clear : span177.part (lossAt rootInv span177.n 12) 0 span177.count = true :=
  Span.join span177_upto_4 span177_clear_5 rfl rfl
theorem span174_clear_0 : span174.part (lossAt rootInv span174.n 12) 0 32 = true := by decide +kernel
theorem span174_clear_1 : span174.part (lossAt rootInv span174.n 12) 32 1 = true := by decide +kernel
theorem span174_clear : span174.part (lossAt rootInv span174.n 12) 0 span174.count = true :=
  Span.join span174_clear_0 span174_clear_1 rfl rfl

end AsIf.Logndtr
