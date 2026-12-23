import AsIf.MathCore.InvcloglogRuns
import AsIf.MathCore.InvcloglogMain

/-! The inputs that the sweeps of `invcloglogf` skip, part 3: each is computed on its own. -/

namespace AsIf.Invcloglog
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span41_points : span41.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span41.skip.length = true := by decide +kernel
theorem span42_points : span42.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span42.skip.length = true := by decide +kernel
theorem span43_points : span43.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span43.skip.length = true := by decide +kernel
theorem span44_points : span44.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span44.skip.length = true := by decide +kernel
theorem span45_points : span45.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span45.skip.length = true := by decide +kernel
theorem span46_points : span46.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span46.skip.length = true := by decide +kernel
theorem span47_points : span47.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span47.skip.length = true := by decide +kernel
theorem span48_points : span48.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span48.skip.length = true := by decide +kernel
theorem span49_points : span49.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span49.skip.length = true := by decide +kernel
theorem span50_points : span50.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span50.skip.length = true := by decide +kernel
theorem span51_points : span51.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span51.skip.length = true := by decide +kernel
theorem span52_points : span52.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span52.skip.length = true := by decide +kernel
theorem span53_points : span53.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span53.skip.length = true := by decide +kernel
theorem span54_points : span54.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span54.skip.length = true := by decide +kernel
theorem span55_points : span55.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span55.skip.length = true := by decide +kernel
theorem span56_points : span56.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span56.skip.length = true := by decide +kernel
theorem span57_points_0 : span57.points (cloglogAt 1 12 14) hardWords ordinaryF 0 26 = true := by decide +kernel
theorem span57_points_1 : span57.points (cloglogAt 1 12 14) hardWords ordinaryF 26 25 = true := by decide +kernel
theorem span57_points : span57.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span57.skip.length = true :=
  pointRange_join span57_points_0 span57_points_1 rfl rfl
theorem span58_points : span58.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span58.skip.length = true := by decide +kernel
theorem span59_points : span59.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span59.skip.length = true := by decide +kernel
theorem span60_points : span60.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span60.skip.length = true := by decide +kernel
theorem span61_points_0 : span61.points (cloglogAt 1 12 14) hardWords ordinaryF 0 34 = true := by decide +kernel
theorem span61_points_1 : span61.points (cloglogAt 1 12 14) hardWords ordinaryF 34 34 = true := by decide +kernel
theorem span61_points_2 : span61.points (cloglogAt 1 12 14) hardWords ordinaryF 68 32 = true := by decide +kernel
theorem span61_points_01 : span61.points (cloglogAt 1 12 14) hardWords ordinaryF 0 68 = true :=
  pointRange_join span61_points_0 span61_points_1 rfl rfl
theorem span61_points : span61.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span61.skip.length = true :=
  pointRange_join span61_points_01 span61_points_2 rfl rfl
theorem span62_points_0 : span62.points (cloglogAt 1 12 14) hardWords ordinaryF 0 22 = true := by decide +kernel
theorem span62_points_1 : span62.points (cloglogAt 1 12 14) hardWords ordinaryF 22 21 = true := by decide +kernel
theorem span62_points : span62.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span62.skip.length = true :=
  pointRange_join span62_points_0 span62_points_1 rfl rfl

end AsIf.Invcloglog
