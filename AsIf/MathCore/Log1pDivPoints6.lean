import AsIf.MathCore.Log1pDivRuns

/-! The inputs that the sweeps skip, part 6: each is computed on its own. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run125_points : run125.points 0 run125.r.skip.length = true := by decide +kernel
theorem run126_points : run126.points 0 run126.r.skip.length = true := by decide +kernel
theorem run127_points : run127.points 0 run127.r.skip.length = true := by decide +kernel
theorem run128_points : run128.points 0 run128.r.skip.length = true := by decide +kernel
theorem run129_points : run129.points 0 run129.r.skip.length = true := by decide +kernel
theorem run130_points : run130.points 0 run130.r.skip.length = true := by decide +kernel
theorem run131_points : run131.points 0 run131.r.skip.length = true := by decide +kernel
theorem run132_points : run132.points 0 run132.r.skip.length = true := by decide +kernel
theorem run133_points : run133.points 0 run133.r.skip.length = true := by decide +kernel
theorem run134_points : run134.points 0 run134.r.skip.length = true := by decide +kernel
theorem run135_points : run135.points 0 run135.r.skip.length = true := by decide +kernel
theorem run136_points : run136.points 0 run136.r.skip.length = true := by decide +kernel
theorem run137_points : run137.points 0 run137.r.skip.length = true := by decide +kernel
theorem run138_points : run138.points 0 run138.r.skip.length = true := by decide +kernel
theorem run139_points : run139.points 0 run139.r.skip.length = true := by decide +kernel
theorem run140_points : run140.points 0 run140.r.skip.length = true := by decide +kernel
theorem run141_points : run141.points 0 run141.r.skip.length = true := by decide +kernel
theorem run142_points : run142.points 0 run142.r.skip.length = true := by decide +kernel
theorem run143_points : run143.points 0 run143.r.skip.length = true := by decide +kernel
theorem run144_points : run144.points 0 run144.r.skip.length = true := by decide +kernel
theorem run145_points : run145.points 0 run145.r.skip.length = true := by decide +kernel
theorem run146_points : run146.points 0 run146.r.skip.length = true := by decide +kernel

end AsIf.Log1pDiv
