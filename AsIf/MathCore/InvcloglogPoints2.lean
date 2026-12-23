import AsIf.MathCore.InvcloglogRuns
import AsIf.MathCore.InvcloglogMain

/-! The inputs that the sweeps of `invcloglogf` skip, part 2: each is computed on its own. -/

namespace AsIf.Invcloglog
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span28_points : span28.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span28.skip.length = true := by decide +kernel
theorem span29_points_0 : span29.points (cloglogAt 1 12 14) hardWords ordinaryF 0 32 = true := by decide +kernel
theorem span29_points_1 : span29.points (cloglogAt 1 12 14) hardWords ordinaryF 32 32 = true := by decide +kernel
theorem span29_points_2 : span29.points (cloglogAt 1 12 14) hardWords ordinaryF 64 30 = true := by decide +kernel
theorem span29_points_01 : span29.points (cloglogAt 1 12 14) hardWords ordinaryF 0 64 = true :=
  pointRange_join span29_points_0 span29_points_1 rfl rfl
theorem span29_points : span29.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span29.skip.length = true :=
  pointRange_join span29_points_01 span29_points_2 rfl rfl
theorem span30_points : span30.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span30.skip.length = true := by decide +kernel
theorem span31_points_0 : span31.points (cloglogAt 1 12 14) hardWords ordinaryF 0 24 = true := by decide +kernel
theorem span31_points_1 : span31.points (cloglogAt 1 12 14) hardWords ordinaryF 24 24 = true := by decide +kernel
theorem span31_points : span31.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span31.skip.length = true :=
  pointRange_join span31_points_0 span31_points_1 rfl rfl
theorem span32_points : span32.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span32.skip.length = true := by decide +kernel
theorem span33_points : span33.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span33.skip.length = true := by decide +kernel
theorem span34_points : span34.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span34.skip.length = true := by decide +kernel
theorem span35_points : span35.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span35.skip.length = true := by decide +kernel
theorem span36_points_0 : span36.points (cloglogAt 1 12 14) hardWords ordinaryF 0 22 = true := by decide +kernel
theorem span36_points_1 : span36.points (cloglogAt 1 12 14) hardWords ordinaryF 22 21 = true := by decide +kernel
theorem span36_points : span36.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span36.skip.length = true :=
  pointRange_join span36_points_0 span36_points_1 rfl rfl
theorem span37_points_0 : span37.points (cloglogAt 1 12 14) hardWords ordinaryF 0 21 = true := by decide +kernel
theorem span37_points_1 : span37.points (cloglogAt 1 12 14) hardWords ordinaryF 21 20 = true := by decide +kernel
theorem span37_points : span37.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span37.skip.length = true :=
  pointRange_join span37_points_0 span37_points_1 rfl rfl
theorem span38_points : span38.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span38.skip.length = true := by decide +kernel
theorem span39_points : span39.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span39.skip.length = true := by decide +kernel
theorem span40_points : span40.points (cloglogAt 1 12 14) hardWords ordinaryF 0 span40.skip.length = true := by decide +kernel

end AsIf.Invcloglog
