import AsIf.MathCore.Coshm1Runs
import AsIf.MathCore.Coshm1Main

/-! The inputs that the sweeps of `coshm1f` skip, part 2: each is computed on its own. -/

namespace AsIf.Coshm1
open Hyp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span0_points_0 : span0.points 2 hardWords fast 0 39 = true := by decide +kernel
theorem span0_points_1 : span0.points 2 hardWords fast 39 40 = true := by decide +kernel
theorem span0_points_2 : span0.points 2 hardWords fast 79 40 = true := by decide +kernel
theorem span0_points_3 : span0.points 2 hardWords fast 119 39 = true := by decide +kernel
theorem span0_points_4 : span0.points 2 hardWords fast 158 40 = true := by decide +kernel
theorem span0_points_5 : span0.points 2 hardWords fast 198 40 = true := by decide +kernel
theorem span0_points_01 : span0.points 2 hardWords fast 0 79 = true :=
  pointRange_join span0_points_0 span0_points_1 rfl rfl
theorem span0_points_02 : span0.points 2 hardWords fast 0 119 = true :=
  pointRange_join span0_points_01 span0_points_2 rfl rfl
theorem span0_points_03 : span0.points 2 hardWords fast 0 158 = true :=
  pointRange_join span0_points_02 span0_points_3 rfl rfl
theorem span0_points_04 : span0.points 2 hardWords fast 0 198 = true :=
  pointRange_join span0_points_03 span0_points_4 rfl rfl
theorem span0_points : span0.points 2 hardWords fast 0 span0.skip.length = true :=
  pointRange_join span0_points_04 span0_points_5 rfl rfl
theorem span1_points_0 : span1.points 2 hardWords fast 0 40 = true := by decide +kernel
theorem span1_points_1 : span1.points 2 hardWords fast 40 41 = true := by decide +kernel
theorem span1_points_2 : span1.points 2 hardWords fast 81 40 = true := by decide +kernel
theorem span1_points_3 : span1.points 2 hardWords fast 121 41 = true := by decide +kernel
theorem span1_points_01 : span1.points 2 hardWords fast 0 81 = true :=
  pointRange_join span1_points_0 span1_points_1 rfl rfl
theorem span1_points_02 : span1.points 2 hardWords fast 0 121 = true :=
  pointRange_join span1_points_01 span1_points_2 rfl rfl
theorem span1_points : span1.points 2 hardWords fast 0 span1.skip.length = true :=
  pointRange_join span1_points_02 span1_points_3 rfl rfl
theorem span2_points : span2.points 2 hardWords fast 0 span2.skip.length = true := by decide +kernel

end AsIf.Coshm1
