import AsIf.MathCore.LogndtrRuns
import AsIf.MathCore.LogndtrJob

/-! Sweeps of `logndtrf`, part 2. -/

namespace AsIf.Logndtr
open Sigmoid1 MathCore
open AsIf.Logerfc (Job fallAt lossAt farAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span14_clear : span14.part (lossAt rootInv span14.n 12) 0 span14.count = true := by decide +kernel
theorem span15_clear : span15.part (lossAt rootInv span15.n 12) 0 span15.count = true := by decide +kernel
theorem span16_clear : span16.part (lossAt rootInv span16.n 12) 0 span16.count = true := by decide +kernel
theorem span17_clear : span17.part (lossAt rootInv span17.n 12) 0 span17.count = true := by decide +kernel
theorem span18_clear : span18.part (lossAt rootInv span18.n 12) 0 span18.count = true := by decide +kernel
theorem span19_clear : span19.part (lossAt rootInv span19.n 12) 0 span19.count = true := by decide +kernel
theorem span20_clear : span20.part (lossAt rootInv span20.n 12) 0 span20.count = true := by decide +kernel
theorem span21_clear : span21.part (lossAt rootInv span21.n 12) 0 span21.count = true := by decide +kernel
theorem span22_clear : span22.part (lossAt rootInv span22.n 12) 0 span22.count = true := by decide +kernel
theorem span23_clear : span23.part (lossAt rootInv span23.n 12) 0 span23.count = true := by decide +kernel
theorem span24_clear : span24.part (lossAt rootInv span24.n 12) 0 span24.count = true := by decide +kernel
theorem span25_clear : span25.part (lossAt rootInv span25.n 12) 0 span25.count = true := by decide +kernel
theorem span26_clear : span26.part (lossAt rootInv span26.n 12) 0 span26.count = true := by decide +kernel
theorem span27_clear : span27.part (lossAt rootInv span27.n 12) 0 span27.count = true := by decide +kernel
theorem span28_clear : span28.part (lossAt rootInv span28.n 12) 0 span28.count = true := by decide +kernel

end AsIf.Logndtr
