import AsIf.MathCore.Log1pDivRuns

/-! The inputs that the sweeps skip, part 4: each is computed on its own. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run82_points : run82.points 0 run82.r.skip.length = true := by decide +kernel
theorem run83_points : run83.points 0 run83.r.skip.length = true := by decide +kernel
theorem run84_points : run84.points 0 run84.r.skip.length = true := by decide +kernel
theorem run85_points : run85.points 0 run85.r.skip.length = true := by decide +kernel
theorem run86_points : run86.points 0 run86.r.skip.length = true := by decide +kernel
theorem run87_points : run87.points 0 run87.r.skip.length = true := by decide +kernel
theorem run88_points : run88.points 0 run88.r.skip.length = true := by decide +kernel
theorem run89_points : run89.points 0 run89.r.skip.length = true := by decide +kernel
theorem run90_points : run90.points 0 run90.r.skip.length = true := by decide +kernel
theorem run91_points : run91.points 0 run91.r.skip.length = true := by decide +kernel
theorem run92_points : run92.points 0 run92.r.skip.length = true := by decide +kernel
theorem run93_points : run93.points 0 run93.r.skip.length = true := by decide +kernel
theorem run94_points : run94.points 0 run94.r.skip.length = true := by decide +kernel
theorem run95_points : run95.points 0 run95.r.skip.length = true := by decide +kernel
theorem run96_points : run96.points 0 run96.r.skip.length = true := by decide +kernel
theorem run97_points : run97.points 0 run97.r.skip.length = true := by decide +kernel
theorem run98_points : run98.points 0 run98.r.skip.length = true := by decide +kernel
theorem run99_points : run99.points 0 run99.r.skip.length = true := by decide +kernel
theorem run100_points : run100.points 0 run100.r.skip.length = true := by decide +kernel
theorem run101_points : run101.points 0 run101.r.skip.length = true := by decide +kernel
theorem run102_points : run102.points 0 run102.r.skip.length = true := by decide +kernel
theorem run103_points : run103.points 0 run103.r.skip.length = true := by decide +kernel
theorem run104_points : run104.points 0 run104.r.skip.length = true := by decide +kernel
theorem run105_points : run105.points 0 run105.r.skip.length = true := by decide +kernel
theorem run106_points : run106.points 0 run106.r.skip.length = true := by decide +kernel
theorem run107_points : run107.points 0 run107.r.skip.length = true := by decide +kernel

end AsIf.Log1pDiv
