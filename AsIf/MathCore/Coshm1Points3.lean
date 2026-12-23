import AsIf.MathCore.Coshm1Runs
import AsIf.MathCore.Coshm1Main

/-! The inputs that the sweeps of `coshm1f` skip, part 3: each is computed on its own. -/

namespace AsIf.Coshm1
open Hyp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span3_points_0 : span3.points 2 hardWords fast 0 35 = true := by decide +kernel
theorem span3_points_1 : span3.points 2 hardWords fast 35 35 = true := by decide +kernel
theorem span3_points_2 : span3.points 2 hardWords fast 70 35 = true := by decide +kernel
theorem span3_points_01 : span3.points 2 hardWords fast 0 70 = true :=
  pointRange_join span3_points_0 span3_points_1 rfl rfl
theorem span3_points : span3.points 2 hardWords fast 0 span3.skip.length = true :=
  pointRange_join span3_points_01 span3_points_2 rfl rfl
theorem span4_points_0 : span4.points 2 hardWords fast 0 31 = true := by decide +kernel
theorem span4_points_1 : span4.points 2 hardWords fast 31 32 = true := by decide +kernel
theorem span4_points_2 : span4.points 2 hardWords fast 63 32 = true := by decide +kernel
theorem span4_points_01 : span4.points 2 hardWords fast 0 63 = true :=
  pointRange_join span4_points_0 span4_points_1 rfl rfl
theorem span4_points : span4.points 2 hardWords fast 0 span4.skip.length = true :=
  pointRange_join span4_points_01 span4_points_2 rfl rfl
theorem span5_points : span5.points 2 hardWords fast 0 span5.skip.length = true := by decide +kernel
theorem span6_points_0 : span6.points 2 hardWords fast 0 26 = true := by decide +kernel
theorem span6_points_1 : span6.points 2 hardWords fast 26 27 = true := by decide +kernel
theorem span6_points : span6.points 2 hardWords fast 0 span6.skip.length = true :=
  pointRange_join span6_points_0 span6_points_1 rfl rfl
theorem span7_points : span7.points 2 hardWords fast 0 span7.skip.length = true := by decide +kernel
theorem span8_points : span8.points 2 hardWords fast 0 span8.skip.length = true := by decide +kernel
theorem span9_points : span9.points 2 hardWords fast 0 span9.skip.length = true := by decide +kernel
theorem span10_points : span10.points 2 hardWords fast 0 span10.skip.length = true := by decide +kernel
theorem span11_points : span11.points 2 hardWords fast 0 span11.skip.length = true := by decide +kernel
theorem span12_points : span12.points 2 hardWords fast 0 span12.skip.length = true := by decide +kernel
theorem span13_points : span13.points 2 hardWords fast 0 span13.skip.length = true := by decide +kernel
theorem span14_points : span14.points 2 hardWords fast 0 span14.skip.length = true := by decide +kernel
theorem span15_points : span15.points 2 hardWords fast 0 span15.skip.length = true := by decide +kernel
theorem span16_points : span16.points 2 hardWords fast 0 span16.skip.length = true := by decide +kernel
theorem span17_points : span17.points 2 hardWords fast 0 span17.skip.length = true := by decide +kernel

end AsIf.Coshm1
