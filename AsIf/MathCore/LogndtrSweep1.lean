import AsIf.MathCore.LogndtrRuns
import AsIf.MathCore.LogndtrJob

/-! Sweeps of `logndtrf`, part 1. -/

namespace AsIf.Logndtr
open Sigmoid1 MathCore
open AsIf.Logerfc (Job fallAt lossAt farAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span0_clear : span0.part (lossAt rootInv span0.n 12) 0 span0.count = true := by decide +kernel
theorem span1_clear : span1.part (lossAt rootInv span1.n 12) 0 span1.count = true := by decide +kernel
theorem span2_clear : span2.part (lossAt rootInv span2.n 12) 0 span2.count = true := by decide +kernel
theorem span3_clear : span3.part (lossAt rootInv span3.n 12) 0 span3.count = true := by decide +kernel
theorem span4_clear : span4.part (lossAt rootInv span4.n 12) 0 span4.count = true := by decide +kernel
theorem span5_clear : span5.part (lossAt rootInv span5.n 12) 0 span5.count = true := by decide +kernel
theorem span6_clear : span6.part (lossAt rootInv span6.n 12) 0 span6.count = true := by decide +kernel
theorem span7_clear : span7.part (lossAt rootInv span7.n 12) 0 span7.count = true := by decide +kernel
theorem span8_clear : span8.part (lossAt rootInv span8.n 12) 0 span8.count = true := by decide +kernel
theorem span9_clear : span9.part (lossAt rootInv span9.n 12) 0 span9.count = true := by decide +kernel
theorem span10_clear : span10.part (lossAt rootInv span10.n 12) 0 span10.count = true := by decide +kernel
theorem span11_clear : span11.part (lossAt rootInv span11.n 12) 0 span11.count = true := by decide +kernel
theorem span12_clear : span12.part (lossAt rootInv span12.n 12) 0 span12.count = true := by decide +kernel
theorem span13_clear : span13.part (lossAt rootInv span13.n 12) 0 span13.count = true := by decide +kernel

end AsIf.Logndtr
