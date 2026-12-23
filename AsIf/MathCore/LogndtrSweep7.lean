import AsIf.MathCore.LogndtrRuns
import AsIf.MathCore.LogndtrJob

/-! Sweeps of `logndtrf`, part 7. -/

namespace AsIf.Logndtr
open Sigmoid1 MathCore
open AsIf.Logerfc (Job fallAt lossAt farAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span189_clear : span189.part (fallAt 1 rootInv span189.n 8) 0 span189.count = true := by decide +kernel
theorem span190_clear : span190.part (fallAt 1 rootInv span190.n 8) 0 span190.count = true := by decide +kernel
theorem span191_clear : span191.part (fallAt 1 rootInv span191.n 8) 0 span191.count = true := by decide +kernel
theorem span192_clear : span192.part (fallAt 1 rootInv span192.n 8) 0 span192.count = true := by decide +kernel
theorem span193_clear : span193.part (fallAt 1 rootInv span193.n 8) 0 span193.count = true := by decide +kernel
theorem span194_clear : span194.part (fallAt 1 rootInv span194.n 8) 0 span194.count = true := by decide +kernel
theorem span195_clear : span195.part (fallAt 1 rootInv span195.n 8) 0 span195.count = true := by decide +kernel
theorem span196_clear : span196.part (fallAt 1 rootInv span196.n 8) 0 span196.count = true := by decide +kernel
theorem span197_clear : span197.part (fallAt 1 rootInv span197.n 8) 0 span197.count = true := by decide +kernel
theorem span198_clear : span198.part (fallAt 1 rootInv span198.n 8) 0 span198.count = true := by decide +kernel
theorem span199_clear : span199.part (fallAt 1 rootInv span199.n 8) 0 span199.count = true := by decide +kernel
theorem span200_clear : span200.part (fallAt 1 rootInv span200.n 8) 0 span200.count = true := by decide +kernel

end AsIf.Logndtr
