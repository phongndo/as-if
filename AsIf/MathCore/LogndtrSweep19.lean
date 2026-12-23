import AsIf.MathCore.LogndtrRuns
import AsIf.MathCore.LogndtrJob

/-! Sweeps of `logndtrf`, part 19. -/

namespace AsIf.Logndtr
open Sigmoid1 MathCore
open AsIf.Logerfc (Job fallAt lossAt farAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span165_clear : span165.part (lossAt rootInv span165.n 12) 0 span165.count = true := by decide +kernel
theorem span166_clear : span166.part (lossAt rootInv span166.n 12) 0 span166.count = true := by decide +kernel
theorem span167_clear : span167.part (lossAt rootInv span167.n 12) 0 span167.count = true := by decide +kernel
theorem span168_clear : span168.part (lossAt rootInv span168.n 12) 0 span168.count = true := by decide +kernel
theorem span169_clear : span169.part (lossAt rootInv span169.n 12) 0 span169.count = true := by decide +kernel
theorem span170_clear : span170.part (lossAt rootInv span170.n 12) 0 span170.count = true := by decide +kernel
theorem span171_clear : span171.part (lossAt rootInv span171.n 12) 0 span171.count = true := by decide +kernel
theorem span172_clear : span172.part (lossAt rootInv span172.n 12) 0 span172.count = true := by decide +kernel
theorem span173_clear : span173.part (lossAt rootInv span173.n 12) 0 span173.count = true := by decide +kernel
theorem span175_clear : span175.part (lossAt rootInv span175.n 12) 0 span175.count = true := by decide +kernel
theorem span176_clear : span176.part (lossAt rootInv span176.n 12) 0 span176.count = true := by decide +kernel
theorem span178_clear : span178.part (fallAt 1 rootInv span178.n 8) 0 span178.count = true := by decide +kernel
theorem span179_clear : span179.part (fallAt 1 rootInv span179.n 8) 0 span179.count = true := by decide +kernel
theorem span180_clear : span180.part (fallAt 1 rootInv span180.n 8) 0 span180.count = true := by decide +kernel
theorem span181_clear : span181.part (fallAt 1 rootInv span181.n 8) 0 span181.count = true := by decide +kernel
theorem span182_clear : span182.part (fallAt 1 rootInv span182.n 8) 0 span182.count = true := by decide +kernel
theorem span183_clear : span183.part (fallAt 1 rootInv span183.n 8) 0 span183.count = true := by decide +kernel
theorem span184_clear : span184.part (fallAt 1 rootInv span184.n 8) 0 span184.count = true := by decide +kernel
theorem span185_clear : span185.part (fallAt 1 rootInv span185.n 8) 0 span185.count = true := by decide +kernel
theorem span186_clear : span186.part (fallAt 1 rootInv span186.n 8) 0 span186.count = true := by decide +kernel
theorem span187_clear : span187.part (fallAt 1 rootInv span187.n 8) 0 span187.count = true := by decide +kernel
theorem span188_clear : span188.part (fallAt 1 rootInv span188.n 8) 0 span188.count = true := by decide +kernel

end AsIf.Logndtr
