import AsIf.MathCore.MishRuns
import AsIf.MathCore.MishMain

/-! The inputs that the sweeps of `mishf` skip, part 1: each is computed on its own. -/

namespace AsIf.Mish
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span0_points_0 : span0.points (mishAt true 1 12) hardWords (ordinaryF true) 0 30 = true := by decide +kernel
theorem span0_points_1 : span0.points (mishAt true 1 12) hardWords (ordinaryF true) 30 30 = true := by decide +kernel
theorem span0_points_2 : span0.points (mishAt true 1 12) hardWords (ordinaryF true) 60 30 = true := by decide +kernel
theorem span0_points_01 : span0.points (mishAt true 1 12) hardWords (ordinaryF true) 0 60 = true :=
  pointRange_join span0_points_0 span0_points_1 rfl rfl
theorem span0_points : span0.points (mishAt true 1 12) hardWords (ordinaryF true) 0 span0.skip.length = true :=
  pointRange_join span0_points_01 span0_points_2 rfl rfl
theorem span1_points_0 : span1.points (mishAt true 1 12) hardWords (ordinaryF true) 0 35 = true := by decide +kernel
theorem span1_points_1 : span1.points (mishAt true 1 12) hardWords (ordinaryF true) 35 35 = true := by decide +kernel
theorem span1_points_2 : span1.points (mishAt true 1 12) hardWords (ordinaryF true) 70 34 = true := by decide +kernel
theorem span1_points_01 : span1.points (mishAt true 1 12) hardWords (ordinaryF true) 0 70 = true :=
  pointRange_join span1_points_0 span1_points_1 rfl rfl
theorem span1_points : span1.points (mishAt true 1 12) hardWords (ordinaryF true) 0 span1.skip.length = true :=
  pointRange_join span1_points_01 span1_points_2 rfl rfl
theorem span2_points : span2.points (mishAt true 1 12) hardWords (ordinaryF true) 0 span2.skip.length = true := by decide +kernel
theorem span3_points : span3.points (mishAt true 1 12) hardWords (ordinaryF true) 0 span3.skip.length = true := by decide +kernel
theorem span4_points : span4.points (mishAt true 1 12) hardWords (ordinaryF true) 0 span4.skip.length = true := by decide +kernel
theorem span5_points : span5.points (mishAt true 1 12) hardWords (ordinaryF true) 0 span5.skip.length = true := by decide +kernel
theorem span6_points : span6.points (mishAt true 1 12) hardWords (ordinaryF true) 0 span6.skip.length = true := by decide +kernel
theorem span7_points : span7.points (mishAt true 1 12) hardWords (ordinaryF true) 0 span7.skip.length = true := by decide +kernel
theorem span8_points_0 : span8.points (mishAt true 1 12) hardWords (ordinaryF true) 0 23 = true := by decide +kernel
theorem span8_points_1 : span8.points (mishAt true 1 12) hardWords (ordinaryF true) 23 23 = true := by decide +kernel
theorem span8_points : span8.points (mishAt true 1 12) hardWords (ordinaryF true) 0 span8.skip.length = true :=
  pointRange_join span8_points_0 span8_points_1 rfl rfl
theorem span9_points_0 : span9.points (mishAt true 1 12) hardWords (ordinaryF true) 0 25 = true := by decide +kernel
theorem span9_points_1 : span9.points (mishAt true 1 12) hardWords (ordinaryF true) 25 25 = true := by decide +kernel
theorem span9_points : span9.points (mishAt true 1 12) hardWords (ordinaryF true) 0 span9.skip.length = true :=
  pointRange_join span9_points_0 span9_points_1 rfl rfl
theorem span10_points : span10.points (mishAt true 1 12) hardWords (ordinaryF true) 0 span10.skip.length = true := by decide +kernel
theorem span11_points : span11.points (mishAt true 1 12) hardWords (ordinaryF true) 0 span11.skip.length = true := by decide +kernel
theorem span12_points : span12.points (mishAt true 1 12) hardWords (ordinaryF true) 0 span12.skip.length = true := by decide +kernel
theorem span13_points : span13.points (mishAt true 1 12) hardWords (ordinaryF true) 0 span13.skip.length = true := by decide +kernel
theorem span14_points : span14.points (mishAt true 1 12) hardWords (ordinaryF true) 0 span14.skip.length = true := by decide +kernel
theorem span15_points : span15.points (mishAt true 1 12) hardWords (ordinaryF true) 0 span15.skip.length = true := by decide +kernel
theorem span16_points : span16.points (mishAt true 1 12) hardWords (ordinaryF true) 0 span16.skip.length = true := by decide +kernel
theorem span17_points : span17.points (mishAt true 1 12) hardWords (ordinaryF true) 0 span17.skip.length = true := by decide +kernel
theorem span18_points : span18.points (mishAt true 1 12) hardWords (ordinaryF true) 0 span18.skip.length = true := by decide +kernel
theorem span19_points : span19.points (mishAt true 1 12) hardWords (ordinaryF true) 0 span19.skip.length = true := by decide +kernel
theorem span20_points : span20.points (mishAt true 1 12) hardWords (ordinaryF true) 0 span20.skip.length = true := by decide +kernel
theorem span21_points : span21.points (mishAt true 1 12) hardWords (ordinaryF true) 0 span21.skip.length = true := by decide +kernel
theorem span22_points : span22.points (mishAt true 1 12) hardWords (ordinaryF true) 0 span22.skip.length = true := by decide +kernel

end AsIf.Mish
