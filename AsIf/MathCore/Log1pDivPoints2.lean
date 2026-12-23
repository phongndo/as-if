import AsIf.MathCore.Log1pDivRuns

/-! The inputs that the sweeps skip, part 2: each is computed on its own. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run36_points : run36.points 0 run36.r.skip.length = true := by decide +kernel
theorem run37_points : run37.points 0 run37.r.skip.length = true := by decide +kernel
theorem run38_points : run38.points 0 run38.r.skip.length = true := by decide +kernel
theorem run39_points : run39.points 0 run39.r.skip.length = true := by decide +kernel
theorem run40_points : run40.points 0 run40.r.skip.length = true := by decide +kernel
theorem run41_points : run41.points 0 run41.r.skip.length = true := by decide +kernel
theorem run42_points : run42.points 0 run42.r.skip.length = true := by decide +kernel
theorem run43_points : run43.points 0 run43.r.skip.length = true := by decide +kernel
theorem run44_points : run44.points 0 run44.r.skip.length = true := by decide +kernel
theorem run45_points : run45.points 0 run45.r.skip.length = true := by decide +kernel
theorem run46_points : run46.points 0 run46.r.skip.length = true := by decide +kernel
theorem run47_points : run47.points 0 run47.r.skip.length = true := by decide +kernel

end AsIf.Log1pDiv
