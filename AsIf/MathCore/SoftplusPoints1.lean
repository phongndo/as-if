import AsIf.MathCore.SoftplusPoint
import AsIf.MathCore.SoftplusRuns
import AsIf.MathCore.SoftplusMain

/-! The inputs that the sweeps of `softplusf` skip, part 1: each is computed on its own. -/

namespace AsIf.Softplus
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span0_points : span0.points softplusOne hardWords ordinaryF 0 span0.skip.length = true := by decide +kernel
theorem span1_points_0 : span1.points softplusOne hardWords ordinaryF 0 35 = true := by decide +kernel
theorem span1_points_1 : span1.points softplusOne hardWords ordinaryF 35 34 = true := by decide +kernel
theorem span1_points : span1.points softplusOne hardWords ordinaryF 0 span1.skip.length = true :=
  pointRange_join span1_points_0 span1_points_1 rfl rfl
theorem span2_points : span2.points softplusOne hardWords ordinaryF 0 span2.skip.length = true := by decide +kernel
theorem span3_points : span3.points softplusOne hardWords ordinaryF 0 span3.skip.length = true := by decide +kernel
theorem span4_points : span4.points softplusOne hardWords ordinaryF 0 span4.skip.length = true := by decide +kernel
theorem span5_points : span5.points softplusOne hardWords ordinaryF 0 span5.skip.length = true := by decide +kernel
theorem span6_points : span6.points softplusOne hardWords ordinaryF 0 span6.skip.length = true := by decide +kernel
theorem span7_points : span7.points softplusOne hardWords ordinaryF 0 span7.skip.length = true := by decide +kernel
theorem span8_points_0 : span8.points softplusOne hardWords ordinaryF 0 31 = true := by decide +kernel
theorem span8_points_1 : span8.points softplusOne hardWords ordinaryF 31 31 = true := by decide +kernel
theorem span8_points_2 : span8.points softplusOne hardWords ordinaryF 62 31 = true := by decide +kernel
theorem span8_points_3 : span8.points softplusOne hardWords ordinaryF 93 31 = true := by decide +kernel
theorem span8_points_01 : span8.points softplusOne hardWords ordinaryF 0 62 = true :=
  pointRange_join span8_points_0 span8_points_1 rfl rfl
theorem span8_points_02 : span8.points softplusOne hardWords ordinaryF 0 93 = true :=
  pointRange_join span8_points_01 span8_points_2 rfl rfl
theorem span8_points : span8.points softplusOne hardWords ordinaryF 0 span8.skip.length = true :=
  pointRange_join span8_points_02 span8_points_3 rfl rfl
theorem span9_points : span9.points softplusOne hardWords ordinaryF 0 span9.skip.length = true := by decide +kernel
theorem span10_points : span10.points softplusOne hardWords ordinaryF 0 span10.skip.length = true := by decide +kernel
theorem span11_points_0 : span11.points softplusOne hardWords ordinaryF 0 34 = true := by decide +kernel
theorem span11_points_1 : span11.points softplusOne hardWords ordinaryF 34 34 = true := by decide +kernel
theorem span11_points_2 : span11.points softplusOne hardWords ordinaryF 68 34 = true := by decide +kernel
theorem span11_points_01 : span11.points softplusOne hardWords ordinaryF 0 68 = true :=
  pointRange_join span11_points_0 span11_points_1 rfl rfl
theorem span11_points : span11.points softplusOne hardWords ordinaryF 0 span11.skip.length = true :=
  pointRange_join span11_points_01 span11_points_2 rfl rfl
theorem span12_points : span12.points softplusOne hardWords ordinaryF 0 span12.skip.length = true := by decide +kernel
theorem span13_points : span13.points softplusOne hardWords ordinaryF 0 span13.skip.length = true := by decide +kernel
theorem span14_points : span14.points softplusOne hardWords ordinaryF 0 span14.skip.length = true := by decide +kernel
theorem span15_points : span15.points softplusOne hardWords ordinaryF 0 span15.skip.length = true := by decide +kernel
theorem span16_points : span16.points softplusOne hardWords ordinaryF 0 span16.skip.length = true := by decide +kernel
theorem span17_points : span17.points softplusOne hardWords ordinaryF 0 span17.skip.length = true := by decide +kernel
theorem span18_points : span18.points softplusOne hardWords ordinaryF 0 span18.skip.length = true := by decide +kernel
theorem span19_points : span19.points softplusOne hardWords ordinaryF 0 span19.skip.length = true := by decide +kernel
theorem span20_points : span20.points softplusOne hardWords ordinaryF 0 span20.skip.length = true := by decide +kernel
theorem span21_points_0 : span21.points softplusOne hardWords ordinaryF 0 24 = true := by decide +kernel
theorem span21_points_1 : span21.points softplusOne hardWords ordinaryF 24 23 = true := by decide +kernel
theorem span21_points : span21.points softplusOne hardWords ordinaryF 0 span21.skip.length = true :=
  pointRange_join span21_points_0 span21_points_1 rfl rfl
theorem span22_points_0 : span22.points softplusOne hardWords ordinaryF 0 23 = true := by decide +kernel
theorem span22_points_1 : span22.points softplusOne hardWords ordinaryF 23 23 = true := by decide +kernel
theorem span22_points : span22.points softplusOne hardWords ordinaryF 0 span22.skip.length = true :=
  pointRange_join span22_points_0 span22_points_1 rfl rfl
theorem span23_points : span23.points softplusOne hardWords ordinaryF 0 span23.skip.length = true := by decide +kernel
theorem span24_points_0 : span24.points softplusOne hardWords ordinaryF 0 23 = true := by decide +kernel
theorem span24_points_1 : span24.points softplusOne hardWords ordinaryF 23 23 = true := by decide +kernel
theorem span24_points : span24.points softplusOne hardWords ordinaryF 0 span24.skip.length = true :=
  pointRange_join span24_points_0 span24_points_1 rfl rfl
theorem span25_points_0 : span25.points softplusOne hardWords ordinaryF 0 22 = true := by decide +kernel
theorem span25_points_1 : span25.points softplusOne hardWords ordinaryF 22 21 = true := by decide +kernel
theorem span25_points : span25.points softplusOne hardWords ordinaryF 0 span25.skip.length = true :=
  pointRange_join span25_points_0 span25_points_1 rfl rfl
theorem span26_points_0 : span26.points softplusOne hardWords ordinaryF 0 21 = true := by decide +kernel
theorem span26_points_1 : span26.points softplusOne hardWords ordinaryF 21 21 = true := by decide +kernel
theorem span26_points : span26.points softplusOne hardWords ordinaryF 0 span26.skip.length = true :=
  pointRange_join span26_points_0 span26_points_1 rfl rfl

end AsIf.Softplus
