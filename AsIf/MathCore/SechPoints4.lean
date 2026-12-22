import AsIf.MathCore.SechRuns
import AsIf.MathCore.SechMain

/-! The inputs that the sweeps of `sechf` skip, part 4: each is computed on its own. -/

namespace AsIf.Sech

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span41_points_0 : span41.points hardWords outcomeF 0 38 = true := by decide +kernel
theorem span41_points_1 : span41.points hardWords outcomeF 38 39 = true := by decide +kernel
theorem span41_points_2 : span41.points hardWords outcomeF 77 38 = true := by decide +kernel
theorem span41_points_3 : span41.points hardWords outcomeF 115 39 = true := by decide +kernel
theorem span41_points_4 : span41.points hardWords outcomeF 154 38 = true := by decide +kernel
theorem span41_points_5 : span41.points hardWords outcomeF 192 39 = true := by decide +kernel
theorem span41_points_01 : span41.points hardWords outcomeF 0 77 = true :=
  pointRange_join span41_points_0 span41_points_1 rfl rfl
theorem span41_points_02 : span41.points hardWords outcomeF 0 115 = true :=
  pointRange_join span41_points_01 span41_points_2 rfl rfl
theorem span41_points_03 : span41.points hardWords outcomeF 0 154 = true :=
  pointRange_join span41_points_02 span41_points_3 rfl rfl
theorem span41_points_04 : span41.points hardWords outcomeF 0 192 = true :=
  pointRange_join span41_points_03 span41_points_4 rfl rfl
theorem span41_points : span41.points hardWords outcomeF 0 span41.skip.length = true :=
  pointRange_join span41_points_04 span41_points_5 rfl rfl

end AsIf.Sech
