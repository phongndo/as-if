import AsIf.MathCore.LogndtrRuns
import AsIf.MathCore.LogndtrJob

/-! Sweeps of `logndtrf`, part 6. -/

namespace AsIf.Logndtr
open Sigmoid1 MathCore
open AsIf.Logerfc (Job fallAt lossAt farAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span149_clear : span149.part (lossAt rootInv span149.n 12) 0 span149.count = true := by decide +kernel
theorem span150_clear : span150.part (lossAt rootInv span150.n 12) 0 span150.count = true := by decide +kernel
theorem span151_clear : span151.part (lossAt rootInv span151.n 12) 0 span151.count = true := by decide +kernel
theorem span152_clear : span152.part (lossAt rootInv span152.n 12) 0 span152.count = true := by decide +kernel
theorem span153_clear : span153.part (lossAt rootInv span153.n 12) 0 span153.count = true := by decide +kernel
theorem span154_clear : span154.part (lossAt rootInv span154.n 12) 0 span154.count = true := by decide +kernel
theorem span155_clear : span155.part (lossAt rootInv span155.n 12) 0 span155.count = true := by decide +kernel
theorem span156_clear : span156.part (lossAt rootInv span156.n 12) 0 span156.count = true := by decide +kernel
theorem span157_clear : span157.part (lossAt rootInv span157.n 12) 0 span157.count = true := by decide +kernel
theorem span158_clear : span158.part (lossAt rootInv span158.n 12) 0 span158.count = true := by decide +kernel
theorem span159_clear : span159.part (lossAt rootInv span159.n 12) 0 span159.count = true := by decide +kernel
theorem span160_clear : span160.part (lossAt rootInv span160.n 12) 0 span160.count = true := by decide +kernel
theorem span161_clear : span161.part (lossAt rootInv span161.n 12) 0 span161.count = true := by decide +kernel
theorem span162_clear : span162.part (lossAt rootInv span162.n 12) 0 span162.count = true := by decide +kernel
theorem span163_clear : span163.part (lossAt rootInv span163.n 12) 0 span163.count = true := by decide +kernel
theorem span164_clear : span164.part (lossAt rootInv span164.n 12) 0 span164.count = true := by decide +kernel

end AsIf.Logndtr
