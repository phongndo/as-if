import AsIf.MathCore.GeluTanhRuns
import AsIf.MathCore.GeluTanhMain

/-! The inputs that the sweeps of `gelu_tanhf` skip, part 2: each is computed on its own. -/

namespace AsIf.GeluTanh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span38_points : span38.points (geluAt true 1 12) hardWords (branchF false true) 0 span38.skip.length = true := by decide +kernel
theorem span39_points : span39.points (geluAt true 1 12) hardWords (branchF false true) 0 span39.skip.length = true := by decide +kernel
theorem span40_points : span40.points (geluAt true 1 12) hardWords (branchF false true) 0 span40.skip.length = true := by decide +kernel
theorem span41_points_0 : span41.points (geluAt true 1 12) hardWords (branchF false true) 0 21 = true := by decide +kernel
theorem span41_points_1 : span41.points (geluAt true 1 12) hardWords (branchF false true) 21 20 = true := by decide +kernel
theorem span41_points : span41.points (geluAt true 1 12) hardWords (branchF false true) 0 span41.skip.length = true :=
  pointRange_join span41_points_0 span41_points_1 rfl rfl
theorem span42_points : span42.points (geluAt true 1 12) hardWords (branchF false true) 0 span42.skip.length = true := by decide +kernel
theorem span43_points : span43.points (geluAt true 1 12) hardWords (branchF false true) 0 span43.skip.length = true := by decide +kernel
theorem span44_points : span44.points (geluAt true 1 12) hardWords (branchF false true) 0 span44.skip.length = true := by decide +kernel
theorem span45_points : span45.points (geluAt true 1 12) hardWords (branchF false true) 0 span45.skip.length = true := by decide +kernel
theorem span46_points : span46.points (geluAt true 1 12) hardWords (branchF false true) 0 span46.skip.length = true := by decide +kernel
theorem span47_points : span47.points (geluAt true 1 12) hardWords (branchF false true) 0 span47.skip.length = true := by decide +kernel
theorem span48_points : span48.points (geluAt true 1 12) hardWords (branchF false true) 0 span48.skip.length = true := by decide +kernel
theorem span49_points : span49.points (geluAt true 1 12) hardWords (branchF false true) 0 span49.skip.length = true := by decide +kernel
theorem span50_points : span50.points (geluAt true 1 12) hardWords (branchF false true) 0 span50.skip.length = true := by decide +kernel
theorem span51_points : span51.points (geluAt true 1 12) hardWords (branchF false true) 0 span51.skip.length = true := by decide +kernel
theorem span52_points_0 : span52.points (geluAt true 1 12) hardWords (branchF false true) 0 37 = true := by decide +kernel
theorem span52_points_1 : span52.points (geluAt true 1 12) hardWords (branchF false true) 37 37 = true := by decide +kernel
theorem span52_points : span52.points (geluAt true 1 12) hardWords (branchF false true) 0 span52.skip.length = true :=
  pointRange_join span52_points_0 span52_points_1 rfl rfl
theorem span53_points : span53.points (geluAt true 1 12) hardWords (branchF false true) 0 span53.skip.length = true := by decide +kernel
theorem span54_points : span54.points (geluAt true 1 12) hardWords (branchF false true) 0 span54.skip.length = true := by decide +kernel
theorem span55_points_0 : span55.points (geluAt true 1 12) hardWords (branchF false true) 0 28 = true := by decide +kernel
theorem span55_points_1 : span55.points (geluAt true 1 12) hardWords (branchF false true) 28 28 = true := by decide +kernel
theorem span55_points : span55.points (geluAt true 1 12) hardWords (branchF false true) 0 span55.skip.length = true :=
  pointRange_join span55_points_0 span55_points_1 rfl rfl
theorem span56_points : span56.points (geluAt true 1 12) hardWords (branchF false true) 0 span56.skip.length = true := by decide +kernel
theorem span57_points : span57.points (geluAt true 1 12) hardWords (branchF false true) 0 span57.skip.length = true := by decide +kernel
theorem span58_points : span58.points (geluAt true 1 12) hardWords (branchF false true) 0 span58.skip.length = true := by decide +kernel
theorem span59_points_0 : span59.points (geluAt true 1 12) hardWords (branchF false true) 0 21 = true := by decide +kernel
theorem span59_points_1 : span59.points (geluAt true 1 12) hardWords (branchF false true) 21 20 = true := by decide +kernel
theorem span59_points : span59.points (geluAt true 1 12) hardWords (branchF false true) 0 span59.skip.length = true :=
  pointRange_join span59_points_0 span59_points_1 rfl rfl
theorem span60_points : span60.points (geluAt true 1 12) hardWords (branchF false true) 0 span60.skip.length = true := by decide +kernel
theorem span61_points_0 : span61.points (geluAt true 1 12) hardWords (branchF false true) 0 23 = true := by decide +kernel
theorem span61_points_1 : span61.points (geluAt true 1 12) hardWords (branchF false true) 23 23 = true := by decide +kernel
theorem span61_points : span61.points (geluAt true 1 12) hardWords (branchF false true) 0 span61.skip.length = true :=
  pointRange_join span61_points_0 span61_points_1 rfl rfl

end AsIf.GeluTanh
