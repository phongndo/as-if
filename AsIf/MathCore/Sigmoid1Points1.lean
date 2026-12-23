import AsIf.MathCore.Sigmoid1Runs
import AsIf.MathCore.Sigmoid1Main

/-! The inputs that the sweeps of `sigmoidf` skip, part 1: each is computed on its own. -/

namespace AsIf.Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span0_points_0 : span0.points (sigmoidAt 1 12) hardWords ordinaryF 0 38 = true := by decide +kernel
theorem span0_points_1 : span0.points (sigmoidAt 1 12) hardWords ordinaryF 38 38 = true := by decide +kernel
theorem span0_points : span0.points (sigmoidAt 1 12) hardWords ordinaryF 0 span0.skip.length = true :=
  pointRange_join span0_points_0 span0_points_1 rfl rfl
theorem span1_points : span1.points (sigmoidAt 1 12) hardWords ordinaryF 0 span1.skip.length = true := by decide +kernel
theorem span2_points : span2.points (sigmoidAt 1 12) hardWords ordinaryF 0 span2.skip.length = true := by decide +kernel
theorem span3_points : span3.points (sigmoidAt 1 12) hardWords ordinaryF 0 span3.skip.length = true := by decide +kernel
theorem span4_points_0 : span4.points (sigmoidAt 1 12) hardWords ordinaryF 0 27 = true := by decide +kernel
theorem span4_points_1 : span4.points (sigmoidAt 1 12) hardWords ordinaryF 27 27 = true := by decide +kernel
theorem span4_points : span4.points (sigmoidAt 1 12) hardWords ordinaryF 0 span4.skip.length = true :=
  pointRange_join span4_points_0 span4_points_1 rfl rfl
theorem span5_points : span5.points (sigmoidAt 1 12) hardWords ordinaryF 0 span5.skip.length = true := by decide +kernel
theorem span6_points : span6.points (sigmoidAt 1 12) hardWords ordinaryF 0 span6.skip.length = true := by decide +kernel
theorem span7_points : span7.points (sigmoidAt 1 12) hardWords ordinaryF 0 span7.skip.length = true := by decide +kernel
theorem span8_points_0 : span8.points (sigmoidAt 1 12) hardWords ordinaryF 0 23 = true := by decide +kernel
theorem span8_points_1 : span8.points (sigmoidAt 1 12) hardWords ordinaryF 23 23 = true := by decide +kernel
theorem span8_points : span8.points (sigmoidAt 1 12) hardWords ordinaryF 0 span8.skip.length = true :=
  pointRange_join span8_points_0 span8_points_1 rfl rfl
theorem span9_points_0 : span9.points (sigmoidAt 1 12) hardWords ordinaryF 0 35 = true := by decide +kernel
theorem span9_points_1 : span9.points (sigmoidAt 1 12) hardWords ordinaryF 35 34 = true := by decide +kernel
theorem span9_points : span9.points (sigmoidAt 1 12) hardWords ordinaryF 0 span9.skip.length = true :=
  pointRange_join span9_points_0 span9_points_1 rfl rfl

end AsIf.Sigmoid1
