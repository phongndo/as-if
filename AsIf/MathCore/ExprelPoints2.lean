import AsIf.MathCore.ExprelRuns
import AsIf.MathCore.ExprelMain

/-! The inputs that the sweeps of `exprelf` skip, part 2: each is computed on its own. -/

namespace AsIf.Exprel
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span34_points : span34.points (exprelAt 1 12) hardWords (branchF false) 0 span34.skip.length = true := by decide +kernel
theorem span35_points : span35.points (exprelAt 1 12) hardWords (branchF false) 0 span35.skip.length = true := by decide +kernel
theorem span36_points_0 : span36.points (exprelAt 1 12) hardWords (branchF false) 0 25 = true := by decide +kernel
theorem span36_points_1 : span36.points (exprelAt 1 12) hardWords (branchF false) 25 24 = true := by decide +kernel
theorem span36_points : span36.points (exprelAt 1 12) hardWords (branchF false) 0 span36.skip.length = true :=
  pointRange_join span36_points_0 span36_points_1 rfl rfl
theorem span37_points_0 : span37.points (exprelAt 1 12) hardWords (branchF false) 0 30 = true := by decide +kernel
theorem span37_points_1 : span37.points (exprelAt 1 12) hardWords (branchF false) 30 30 = true := by decide +kernel
theorem span37_points : span37.points (exprelAt 1 12) hardWords (branchF false) 0 span37.skip.length = true :=
  pointRange_join span37_points_0 span37_points_1 rfl rfl
theorem span38_points_0 : span38.points (exprelAt 1 12) hardWords (branchF false) 0 29 = true := by decide +kernel
theorem span38_points_1 : span38.points (exprelAt 1 12) hardWords (branchF false) 29 28 = true := by decide +kernel
theorem span38_points : span38.points (exprelAt 1 12) hardWords (branchF false) 0 span38.skip.length = true :=
  pointRange_join span38_points_0 span38_points_1 rfl rfl
theorem span39_points_0 : span39.points (exprelAt 1 12) hardWords (branchF false) 0 30 = true := by decide +kernel
theorem span39_points_1 : span39.points (exprelAt 1 12) hardWords (branchF false) 30 29 = true := by decide +kernel
theorem span39_points : span39.points (exprelAt 1 12) hardWords (branchF false) 0 span39.skip.length = true :=
  pointRange_join span39_points_0 span39_points_1 rfl rfl
theorem span40_points_0 : span40.points (exprelAt 1 12) hardWords (branchF false) 0 31 = true := by decide +kernel
theorem span40_points_1 : span40.points (exprelAt 1 12) hardWords (branchF false) 31 31 = true := by decide +kernel
theorem span40_points_2 : span40.points (exprelAt 1 12) hardWords (branchF false) 62 30 = true := by decide +kernel
theorem span40_points_01 : span40.points (exprelAt 1 12) hardWords (branchF false) 0 62 = true :=
  pointRange_join span40_points_0 span40_points_1 rfl rfl
theorem span40_points : span40.points (exprelAt 1 12) hardWords (branchF false) 0 span40.skip.length = true :=
  pointRange_join span40_points_01 span40_points_2 rfl rfl
theorem span41_points : span41.points (exprelAt 1 12) hardWords (branchF true) 0 span41.skip.length = true := by decide +kernel
theorem span42_points : span42.points (exprelAt 1 12) hardWords (branchF true) 0 span42.skip.length = true := by decide +kernel
theorem span43_points : span43.points (exprelAt 1 12) hardWords (branchF true) 0 span43.skip.length = true := by decide +kernel
theorem span44_points : span44.points (exprelAt 1 12) hardWords (branchF true) 0 span44.skip.length = true := by decide +kernel
theorem span45_points : span45.points (exprelAt 1 12) hardWords (branchF true) 0 span45.skip.length = true := by decide +kernel
theorem span46_points : span46.points (exprelAt 1 12) hardWords (branchF true) 0 span46.skip.length = true := by decide +kernel
theorem span47_points : span47.points (exprelAt 1 12) hardWords (branchF true) 0 span47.skip.length = true := by decide +kernel
theorem span48_points : span48.points (exprelAt 1 12) hardWords (branchF true) 0 span48.skip.length = true := by decide +kernel
theorem span49_points : span49.points (exprelAt 1 12) hardWords (branchF true) 0 span49.skip.length = true := by decide +kernel
theorem span50_points : span50.points (exprelAt 1 12) hardWords (branchF true) 0 span50.skip.length = true := by decide +kernel
theorem span51_points : span51.points (exprelAt 1 12) hardWords (branchF true) 0 span51.skip.length = true := by decide +kernel
theorem span52_points : span52.points (exprelAt 1 12) hardWords (branchF true) 0 span52.skip.length = true := by decide +kernel
theorem span53_points : span53.points (exprelAt 1 12) hardWords (branchF true) 0 span53.skip.length = true := by decide +kernel
theorem span54_points : span54.points (exprelAt 1 12) hardWords (branchF true) 0 span54.skip.length = true := by decide +kernel
theorem span55_points : span55.points (exprelAt 1 12) hardWords (branchF true) 0 span55.skip.length = true := by decide +kernel
theorem span56_points : span56.points (exprelAt 1 12) hardWords (branchF true) 0 span56.skip.length = true := by decide +kernel
theorem span57_points : span57.points (exprelAt 1 12) hardWords (branchF true) 0 span57.skip.length = true := by decide +kernel
theorem span58_points : span58.points (exprelAt 1 12) hardWords (branchF true) 0 span58.skip.length = true := by decide +kernel
theorem span59_points : span59.points (exprelAt 1 12) hardWords (branchF true) 0 span59.skip.length = true := by decide +kernel
theorem span60_points : span60.points (exprelAt 1 12) hardWords (branchF true) 0 span60.skip.length = true := by decide +kernel
theorem span61_points_0 : span61.points (exprelAt 1 12) hardWords (branchF false) 0 35 = true := by decide +kernel
theorem span61_points_1 : span61.points (exprelAt 1 12) hardWords (branchF false) 35 34 = true := by decide +kernel
theorem span61_points : span61.points (exprelAt 1 12) hardWords (branchF false) 0 span61.skip.length = true :=
  pointRange_join span61_points_0 span61_points_1 rfl rfl

end AsIf.Exprel
