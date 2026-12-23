import AsIf.MathCore.Log1pDivRuns

/-! The inputs that the sweeps skip, part 5: each is computed on its own. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run108_points : run108.points 0 run108.r.skip.length = true := by decide +kernel
theorem run109_points : run109.points 0 run109.r.skip.length = true := by decide +kernel
theorem run110_points : run110.points 0 run110.r.skip.length = true := by decide +kernel
theorem run111_points : run111.points 0 run111.r.skip.length = true := by decide +kernel
theorem run112_points : run112.points 0 run112.r.skip.length = true := by decide +kernel
theorem run113_points : run113.points 0 run113.r.skip.length = true := by decide +kernel
theorem run114_points : run114.points 0 run114.r.skip.length = true := by decide +kernel
theorem run115_points : run115.points 0 run115.r.skip.length = true := by decide +kernel
theorem run116_points : run116.points 0 run116.r.skip.length = true := by decide +kernel
theorem run117_points : run117.points 0 run117.r.skip.length = true := by decide +kernel
theorem run118_points : run118.points 0 run118.r.skip.length = true := by decide +kernel
theorem run119_points : run119.points 0 run119.r.skip.length = true := by decide +kernel
theorem run120_points : run120.points 0 run120.r.skip.length = true := by decide +kernel
theorem run121_points : run121.points 0 run121.r.skip.length = true := by decide +kernel
theorem run122_points : run122.points 0 run122.r.skip.length = true := by decide +kernel
theorem run123_points : run123.points 0 run123.r.skip.length = true := by decide +kernel
theorem run124_points : run124.points 0 run124.r.skip.length = true := by decide +kernel

end AsIf.Log1pDiv
