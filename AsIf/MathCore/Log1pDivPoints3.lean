import AsIf.MathCore.Log1pDivRuns

/-! The inputs that the sweeps skip, part 3: each is computed on its own. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run48_points_0 : run48.points 0 39 = true := by decide +kernel
theorem run48_points_1 : run48.points 39 39 = true := by decide +kernel
theorem run48_points : run48.points 0 run48.r.skip.length = true :=
  Run.points_join run48_points_0 run48_points_1 rfl rfl
theorem run49_points : run49.points 0 run49.r.skip.length = true := by decide +kernel
theorem run50_points_0 : run50.points 0 28 = true := by decide +kernel
theorem run50_points_1 : run50.points 28 28 = true := by decide +kernel
theorem run50_points_2 : run50.points 56 28 = true := by decide +kernel
theorem run50_points_01 : run50.points 0 56 = true :=
  Run.points_join run50_points_0 run50_points_1 rfl rfl
theorem run50_points : run50.points 0 run50.r.skip.length = true :=
  Run.points_join run50_points_01 run50_points_2 rfl rfl
theorem run51_points_0 : run51.points 0 29 = true := by decide +kernel
theorem run51_points_1 : run51.points 29 29 = true := by decide +kernel
theorem run51_points : run51.points 0 run51.r.skip.length = true :=
  Run.points_join run51_points_0 run51_points_1 rfl rfl
theorem run52_points : run52.points 0 run52.r.skip.length = true := by decide +kernel
theorem run53_points : run53.points 0 run53.r.skip.length = true := by decide +kernel
theorem run54_points : run54.points 0 run54.r.skip.length = true := by decide +kernel
theorem run55_points : run55.points 0 run55.r.skip.length = true := by decide +kernel
theorem run56_points : run56.points 0 run56.r.skip.length = true := by decide +kernel
theorem run57_points : run57.points 0 run57.r.skip.length = true := by decide +kernel
theorem run58_points : run58.points 0 run58.r.skip.length = true := by decide +kernel
theorem run59_points : run59.points 0 run59.r.skip.length = true := by decide +kernel
theorem run60_points : run60.points 0 run60.r.skip.length = true := by decide +kernel
theorem run61_points : run61.points 0 run61.r.skip.length = true := by decide +kernel
theorem run62_points : run62.points 0 run62.r.skip.length = true := by decide +kernel
theorem run63_points : run63.points 0 run63.r.skip.length = true := by decide +kernel
theorem run64_points : run64.points 0 run64.r.skip.length = true := by decide +kernel
theorem run65_points : run65.points 0 run65.r.skip.length = true := by decide +kernel
theorem run66_points : run66.points 0 run66.r.skip.length = true := by decide +kernel
theorem run67_points : run67.points 0 run67.r.skip.length = true := by decide +kernel
theorem run68_points : run68.points 0 run68.r.skip.length = true := by decide +kernel
theorem run69_points : run69.points 0 run69.r.skip.length = true := by decide +kernel
theorem run70_points : run70.points 0 run70.r.skip.length = true := by decide +kernel
theorem run71_points : run71.points 0 run71.r.skip.length = true := by decide +kernel
theorem run72_points : run72.points 0 run72.r.skip.length = true := by decide +kernel
theorem run73_points : run73.points 0 run73.r.skip.length = true := by decide +kernel
theorem run74_points : run74.points 0 run74.r.skip.length = true := by decide +kernel
theorem run75_points : run75.points 0 run75.r.skip.length = true := by decide +kernel
theorem run76_points : run76.points 0 run76.r.skip.length = true := by decide +kernel
theorem run77_points : run77.points 0 run77.r.skip.length = true := by decide +kernel
theorem run78_points : run78.points 0 run78.r.skip.length = true := by decide +kernel
theorem run79_points : run79.points 0 run79.r.skip.length = true := by decide +kernel
theorem run80_points : run80.points 0 run80.r.skip.length = true := by decide +kernel
theorem run81_points : run81.points 0 run81.r.skip.length = true := by decide +kernel

end AsIf.Log1pDiv
