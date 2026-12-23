import AsIf.MathCore.LaplaceRuns

/-! Sweeps of `laplace_cdff`, part 4. -/

namespace AsIf.Laplace
open Hyp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span5_clear : span5.part 0 span5.count = true := by decide +kernel
theorem span6_clear : span6.part 0 span6.count = true := by decide +kernel
theorem tail_0 : tailPart tail 0 447 = true := by decide +kernel
theorem tail_1 : tailPart tail 447 448 = true := by decide +kernel
theorem tail_clears : tailPart tail 0 tail.count = true := tail_join tail_0 tail_1 rfl rfl

end AsIf.Laplace
