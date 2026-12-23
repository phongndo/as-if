import AsIf.MathCore.SoftplusPoint
import AsIf.MathCore.SoftplusRuns
import AsIf.MathCore.SoftplusMain

/-! The inputs that the sweeps of `softplusf` skip, part 2: each is computed on its own. -/

namespace AsIf.Softplus
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span27_points : span27.points softplusOne hardWords ordinaryF 0 span27.skip.length = true := by decide +kernel
theorem span28_points_0 : span28.points softplusOne hardWords ordinaryF 0 21 = true := by decide +kernel
theorem span28_points_1 : span28.points softplusOne hardWords ordinaryF 21 20 = true := by decide +kernel
theorem span28_points : span28.points softplusOne hardWords ordinaryF 0 span28.skip.length = true :=
  pointRange_join span28_points_0 span28_points_1 rfl rfl
theorem span29_points_0 : span29.points softplusOne hardWords ordinaryF 0 25 = true := by decide +kernel
theorem span29_points_1 : span29.points softplusOne hardWords ordinaryF 25 25 = true := by decide +kernel
theorem span29_points : span29.points softplusOne hardWords ordinaryF 0 span29.skip.length = true :=
  pointRange_join span29_points_0 span29_points_1 rfl rfl
theorem span30_points : span30.points softplusOne hardWords ordinaryF 0 span30.skip.length = true := by decide +kernel
theorem span31_points : span31.points softplusOne hardWords ordinaryF 0 span31.skip.length = true := by decide +kernel
theorem span32_points_0 : span32.points softplusOne hardWords ordinaryF 0 22 = true := by decide +kernel
theorem span32_points_1 : span32.points softplusOne hardWords ordinaryF 22 21 = true := by decide +kernel
theorem span32_points : span32.points softplusOne hardWords ordinaryF 0 span32.skip.length = true :=
  pointRange_join span32_points_0 span32_points_1 rfl rfl
theorem span33_points : span33.points softplusOne hardWords ordinaryF 0 span33.skip.length = true := by decide +kernel
theorem span34_points : span34.points softplusOne hardWords ordinaryF 0 span34.skip.length = true := by decide +kernel
theorem span35_points : span35.points softplusOne hardWords ordinaryF 0 span35.skip.length = true := by decide +kernel
theorem span36_points : span36.points softplusOne hardWords ordinaryF 0 span36.skip.length = true := by decide +kernel
theorem span37_points_0 : span37.points softplusOne hardWords ordinaryF 0 28 = true := by decide +kernel
theorem span37_points_1 : span37.points softplusOne hardWords ordinaryF 28 28 = true := by decide +kernel
theorem span37_points : span37.points softplusOne hardWords ordinaryF 0 span37.skip.length = true :=
  pointRange_join span37_points_0 span37_points_1 rfl rfl
theorem span38_points_0 : span38.points softplusOne hardWords ordinaryF 0 28 = true := by decide +kernel
theorem span38_points_1 : span38.points softplusOne hardWords ordinaryF 28 28 = true := by decide +kernel
theorem span38_points : span38.points softplusOne hardWords ordinaryF 0 span38.skip.length = true :=
  pointRange_join span38_points_0 span38_points_1 rfl rfl
theorem span39_points : span39.points softplusOne hardWords ordinaryF 0 span39.skip.length = true := by decide +kernel
theorem span40_points : span40.points softplusOne hardWords ordinaryF 0 span40.skip.length = true := by decide +kernel
theorem span41_points_0 : span41.points softplusOne hardWords ordinaryF 0 29 = true := by decide +kernel
theorem span41_points_1 : span41.points softplusOne hardWords ordinaryF 29 29 = true := by decide +kernel
theorem span41_points : span41.points softplusOne hardWords ordinaryF 0 span41.skip.length = true :=
  pointRange_join span41_points_0 span41_points_1 rfl rfl
theorem span42_points_0 : span42.points softplusOne hardWords ordinaryF 0 29 = true := by decide +kernel
theorem span42_points_1 : span42.points softplusOne hardWords ordinaryF 29 29 = true := by decide +kernel
theorem span42_points : span42.points softplusOne hardWords ordinaryF 0 span42.skip.length = true :=
  pointRange_join span42_points_0 span42_points_1 rfl rfl
theorem span43_points_0 : span43.points softplusOne hardWords ordinaryF 0 29 = true := by decide +kernel
theorem span43_points_1 : span43.points softplusOne hardWords ordinaryF 29 29 = true := by decide +kernel
theorem span43_points : span43.points softplusOne hardWords ordinaryF 0 span43.skip.length = true :=
  pointRange_join span43_points_0 span43_points_1 rfl rfl
theorem span44_points_0 : span44.points softplusOne hardWords ordinaryF 0 25 = true := by decide +kernel
theorem span44_points_1 : span44.points softplusOne hardWords ordinaryF 25 24 = true := by decide +kernel
theorem span44_points : span44.points softplusOne hardWords ordinaryF 0 span44.skip.length = true :=
  pointRange_join span44_points_0 span44_points_1 rfl rfl
theorem span45_points : span45.points softplusOne hardWords ordinaryF 0 span45.skip.length = true := by decide +kernel
theorem span46_points : span46.points softplusOne hardWords ordinaryF 0 span46.skip.length = true := by decide +kernel
theorem span47_points : span47.points softplusOne hardWords ordinaryF 0 span47.skip.length = true := by decide +kernel
theorem span48_points : span48.points softplusOne hardWords ordinaryF 0 span48.skip.length = true := by decide +kernel
theorem span49_points : span49.points softplusOne hardWords ordinaryF 0 span49.skip.length = true := by decide +kernel
theorem span50_points : span50.points softplusOne hardWords ordinaryF 0 span50.skip.length = true := by decide +kernel
theorem span51_points : span51.points softplusOne hardWords ordinaryF 0 span51.skip.length = true := by decide +kernel
theorem span52_points : span52.points softplusOne hardWords ordinaryF 0 span52.skip.length = true := by decide +kernel
theorem span53_points_0 : span53.points softplusOne hardWords ordinaryF 0 23 = true := by decide +kernel
theorem span53_points_1 : span53.points softplusOne hardWords ordinaryF 23 23 = true := by decide +kernel
theorem span53_points : span53.points softplusOne hardWords ordinaryF 0 span53.skip.length = true :=
  pointRange_join span53_points_0 span53_points_1 rfl rfl
theorem span54_points : span54.points softplusOne hardWords ordinaryF 0 span54.skip.length = true := by decide +kernel
theorem span55_points : span55.points softplusOne hardWords ordinaryF 0 span55.skip.length = true := by decide +kernel

end AsIf.Softplus
