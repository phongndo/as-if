import AsIf.MathCore.InvcloglogRuns
import AsIf.MathCore.InvcloglogMain

/-! The inputs that the sweeps of `invcloglogf` skip, part 1: each is computed on its own. -/

namespace AsIf.Invcloglog
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span0_points : span0.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span0.skip.length = true := by decide +kernel
theorem span1_points : span1.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span1.skip.length = true := by decide +kernel
theorem span2_points : span2.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span2.skip.length = true := by decide +kernel
theorem span3_points : span3.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span3.skip.length = true := by decide +kernel
theorem span4_points : span4.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span4.skip.length = true := by decide +kernel
theorem span5_points : span5.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span5.skip.length = true := by decide +kernel
theorem span6_points : span6.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span6.skip.length = true := by decide +kernel
theorem span7_points : span7.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span7.skip.length = true := by decide +kernel
theorem span8_points : span8.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span8.skip.length = true := by decide +kernel
theorem span9_points : span9.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span9.skip.length = true := by decide +kernel
theorem span10_points : span10.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span10.skip.length = true := by decide +kernel
theorem span11_points : span11.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span11.skip.length = true := by decide +kernel
theorem span12_points : span12.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span12.skip.length = true := by decide +kernel
theorem span13_points : span13.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span13.skip.length = true := by decide +kernel
theorem span14_points : span14.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span14.skip.length = true := by decide +kernel
theorem span15_points : span15.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span15.skip.length = true := by decide +kernel
theorem span16_points : span16.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span16.skip.length = true := by decide +kernel
theorem span17_points : span17.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span17.skip.length = true := by decide +kernel
theorem span18_points : span18.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span18.skip.length = true := by decide +kernel
theorem span19_points : span19.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span19.skip.length = true := by decide +kernel
theorem span20_points : span20.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span20.skip.length = true := by decide +kernel
theorem span21_points : span21.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span21.skip.length = true := by decide +kernel
theorem span22_points : span22.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span22.skip.length = true := by decide +kernel
theorem span23_points : span23.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span23.skip.length = true := by decide +kernel
theorem span24_points : span24.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span24.skip.length = true := by decide +kernel
theorem span25_points : span25.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span25.skip.length = true := by decide +kernel
theorem span26_points_0 : span26.points (cloglogAt 1 12 14) hardWords ordinaryF 0 33 = true := by decide +kernel
theorem span26_points_1 : span26.points (cloglogAt 1 12 14) hardWords ordinaryF 33 33 = true := by decide +kernel
theorem span26_points_2 : span26.points (cloglogAt 1 12 14) hardWords ordinaryF 66 33 = true := by decide +kernel
theorem span26_points_3 : span26.points (cloglogAt 1 12 14) hardWords ordinaryF 99 33 = true := by decide +kernel
theorem span26_points_4 : span26.points (cloglogAt 1 12 14) hardWords ordinaryF 132 32 = true := by decide +kernel
theorem span26_points_01 : span26.points (cloglogAt 1 12 14) hardWords ordinaryF 0 66 = true :=
  pointRange_join span26_points_0 span26_points_1 rfl rfl
theorem span26_points_02 : span26.points (cloglogAt 1 12 14) hardWords ordinaryF 0 99 = true :=
  pointRange_join span26_points_01 span26_points_2 rfl rfl
theorem span26_points_03 : span26.points (cloglogAt 1 12 14) hardWords ordinaryF 0 132 = true :=
  pointRange_join span26_points_02 span26_points_3 rfl rfl
theorem span26_points : span26.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span26.skip.length = true :=
  pointRange_join span26_points_03 span26_points_4 rfl rfl
theorem span27_points_0 : span27.points (cloglogAt 1 12 14) hardWords ordinaryF 0 38 = true := by decide +kernel
theorem span27_points_1 : span27.points (cloglogAt 1 12 14) hardWords ordinaryF 38 38 = true := by decide +kernel
theorem span27_points : span27.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span27.skip.length = true :=
  pointRange_join span27_points_0 span27_points_1 rfl rfl

end AsIf.Invcloglog
