import AsIf.MathCore.GeluTanhRuns
import AsIf.MathCore.GeluTanhMain

/-! The inputs that the sweeps of `gelu_tanhf` skip, part 3: each is computed on its own. -/

namespace AsIf.GeluTanh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span62_points : span62.points (geluAt true 1 12) hardWords (branchF false true) 0 span62.skip.length = true := by decide +kernel
theorem span63_points : span63.points (geluAt true 1 12) hardWords (branchF false true) 0 span63.skip.length = true := by decide +kernel
theorem span64_points : span64.points (geluAt true 1 12) hardWords (branchF false true) 0 span64.skip.length = true := by decide +kernel
theorem span65_points : span65.points (geluAt true 1 12) hardWords (branchF false true) 0 span65.skip.length = true := by decide +kernel
theorem span66_points : span66.points (geluAt true 1 12) hardWords (branchF false true) 0 span66.skip.length = true := by decide +kernel
theorem span67_points : span67.points (geluAt true 1 12) hardWords (branchF false true) 0 span67.skip.length = true := by decide +kernel
theorem span68_points : span68.points (geluAt true 1 12) hardWords (branchF false true) 0 span68.skip.length = true := by decide +kernel
theorem span69_points : span69.points (geluAt true 1 12) hardWords (branchF false true) 0 span69.skip.length = true := by decide +kernel
theorem span70_points : span70.points (geluAt true 1 12) hardWords (branchF false true) 0 span70.skip.length = true := by decide +kernel
theorem span71_points : span71.points (geluAt true 1 12) hardWords (branchF false true) 0 span71.skip.length = true := by decide +kernel
theorem span72_points : span72.points (geluAt true 1 12) hardWords (branchF false true) 0 span72.skip.length = true := by decide +kernel
theorem span73_points_0 : span73.points (geluAt true 1 12) hardWords (branchF false true) 0 25 = true := by decide +kernel
theorem span73_points_1 : span73.points (geluAt true 1 12) hardWords (branchF false true) 25 24 = true := by decide +kernel
theorem span73_points : span73.points (geluAt true 1 12) hardWords (branchF false true) 0 span73.skip.length = true :=
  pointRange_join span73_points_0 span73_points_1 rfl rfl
theorem span74_points : span74.points (geluAt true 1 12) hardWords (branchF false true) 0 span74.skip.length = true := by decide +kernel
theorem span75_points_0 : span75.points (geluAt true 1 12) hardWords (branchF false true) 0 24 = true := by decide +kernel
theorem span75_points_1 : span75.points (geluAt true 1 12) hardWords (branchF false true) 24 24 = true := by decide +kernel
theorem span75_points : span75.points (geluAt true 1 12) hardWords (branchF false true) 0 span75.skip.length = true :=
  pointRange_join span75_points_0 span75_points_1 rfl rfl
theorem span76_points : span76.points (geluAt true 1 12) hardWords (branchF false true) 0 span76.skip.length = true := by decide +kernel
theorem span77_points : span77.points (geluAt true 1 12) hardWords (branchF false true) 0 span77.skip.length = true := by decide +kernel
theorem span78_points : span78.points (geluAt true 1 12) hardWords (branchF false true) 0 span78.skip.length = true := by decide +kernel
theorem span79_points : span79.points (geluAt true 1 12) hardWords (branchF false true) 0 span79.skip.length = true := by decide +kernel

end AsIf.GeluTanh
