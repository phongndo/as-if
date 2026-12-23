import AsIf.MathCore.LogndtrRuns
import AsIf.MathCore.LogndtrJob

/-! Sweeps of `logndtrf`, part 14. -/

namespace AsIf.Logndtr
open Sigmoid1 MathCore
open AsIf.Logerfc (Job fallAt lossAt farAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span87_clear_0 : span87.part (lossAt rootInv span87.n 12) 0 64 = true := by decide +kernel
theorem span87_clear_1 : span87.part (lossAt rootInv span87.n 12) 64 64 = true := by decide +kernel
theorem span87_clear_2 : span87.part (lossAt rootInv span87.n 12) 128 64 = true := by decide +kernel
theorem span87_clear_3 : span87.part (lossAt rootInv span87.n 12) 192 64 = true := by decide +kernel
theorem span87_upto_1 : span87.part (lossAt rootInv span87.n 12) 0 128 = true :=
  Span.join span87_clear_0 span87_clear_1 rfl rfl
theorem span87_upto_2 : span87.part (lossAt rootInv span87.n 12) 0 192 = true :=
  Span.join span87_upto_1 span87_clear_2 rfl rfl
theorem span87_clear : span87.part (lossAt rootInv span87.n 12) 0 span87.count = true :=
  Span.join span87_upto_2 span87_clear_3 rfl rfl
theorem span88_clear_0 : span88.part (lossAt rootInv span88.n 12) 0 64 = true := by decide +kernel
theorem span88_clear_1 : span88.part (lossAt rootInv span88.n 12) 64 43 = true := by decide +kernel
theorem span88_clear : span88.part (lossAt rootInv span88.n 12) 0 span88.count = true :=
  Span.join span88_clear_0 span88_clear_1 rfl rfl
theorem span89_clear : span89.part (lossAt rootInv span89.n 12) 0 span89.count = true := by decide +kernel
theorem span90_clear : span90.part (lossAt rootInv span90.n 12) 0 span90.count = true := by decide +kernel
theorem span91_clear : span91.part (lossAt rootInv span91.n 12) 0 span91.count = true := by decide +kernel
theorem span92_clear : span92.part (lossAt rootInv span92.n 12) 0 span92.count = true := by decide +kernel
theorem span93_clear : span93.part (lossAt rootInv span93.n 12) 0 span93.count = true := by decide +kernel
theorem span94_clear_0 : span94.part (lossAt rootInv span94.n 12) 0 64 = true := by decide +kernel
theorem span94_clear_1 : span94.part (lossAt rootInv span94.n 12) 64 64 = true := by decide +kernel
theorem span94_clear_2 : span94.part (lossAt rootInv span94.n 12) 128 54 = true := by decide +kernel
theorem span94_upto_1 : span94.part (lossAt rootInv span94.n 12) 0 128 = true :=
  Span.join span94_clear_0 span94_clear_1 rfl rfl
theorem span94_clear : span94.part (lossAt rootInv span94.n 12) 0 span94.count = true :=
  Span.join span94_upto_1 span94_clear_2 rfl rfl
theorem span95_clear : span95.part (lossAt rootInv span95.n 12) 0 span95.count = true := by decide +kernel
theorem span96_clear : span96.part (lossAt rootInv span96.n 12) 0 span96.count = true := by decide +kernel
theorem span98_clear : span98.part (lossAt rootInv span98.n 12) 0 span98.count = true := by decide +kernel

end AsIf.Logndtr
