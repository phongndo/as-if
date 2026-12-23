import AsIf.MathCore.ExprelRuns
import AsIf.MathCore.ExprelMain

/-! The inputs that the sweeps of `exprelf` skip, part 3: each is computed on its own. -/

namespace AsIf.Exprel
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span62_points_0 : span62.points (exprelAt 1 12) hardWords (branchF false) 0 39 = true := by decide +kernel
theorem span62_points_1 : span62.points (exprelAt 1 12) hardWords (branchF false) 39 39 = true := by decide +kernel
theorem span62_points_2 : span62.points (exprelAt 1 12) hardWords (branchF false) 78 37 = true := by decide +kernel
theorem span62_points_01 : span62.points (exprelAt 1 12) hardWords (branchF false) 0 78 = true :=
  pointRange_join span62_points_0 span62_points_1 rfl rfl
theorem span62_points : span62.points (exprelAt 1 12) hardWords (branchF false) 0 span62.skip.length = true :=
  pointRange_join span62_points_01 span62_points_2 rfl rfl
theorem span63_points_0 : span63.points (exprelAt 1 12) hardWords (branchF false) 0 36 = true := by decide +kernel
theorem span63_points_1 : span63.points (exprelAt 1 12) hardWords (branchF false) 36 36 = true := by decide +kernel
theorem span63_points : span63.points (exprelAt 1 12) hardWords (branchF false) 0 span63.skip.length = true :=
  pointRange_join span63_points_0 span63_points_1 rfl rfl
theorem span64_points : span64.points (exprelAt 1 12) hardWords (branchF false) 0 span64.skip.length = true := by decide +kernel
theorem span65_points_0 : span65.points (exprelAt 1 12) hardWords (branchF false) 0 24 = true := by decide +kernel
theorem span65_points_1 : span65.points (exprelAt 1 12) hardWords (branchF false) 24 24 = true := by decide +kernel
theorem span65_points : span65.points (exprelAt 1 12) hardWords (branchF false) 0 span65.skip.length = true :=
  pointRange_join span65_points_0 span65_points_1 rfl rfl
theorem span66_points : span66.points (exprelAt 1 12) hardWords (branchF false) 0 span66.skip.length = true := by decide +kernel
theorem span67_points : span67.points (exprelAt 1 12) hardWords (branchF false) 0 span67.skip.length = true := by decide +kernel
theorem span68_points : span68.points (exprelAt 1 12) hardWords (branchF false) 0 span68.skip.length = true := by decide +kernel
theorem span69_points : span69.points (exprelAt 1 12) hardWords (branchF false) 0 span69.skip.length = true := by decide +kernel
theorem span70_points : span70.points (exprelAt 1 12) hardWords (branchF false) 0 span70.skip.length = true := by decide +kernel
theorem span71_points : span71.points (exprelAt 1 12) hardWords (branchF false) 0 span71.skip.length = true := by decide +kernel
theorem span72_points : span72.points (exprelAt 1 12) hardWords (branchF false) 0 span72.skip.length = true := by decide +kernel
theorem span73_points : span73.points (exprelAt 1 12) hardWords (branchF false) 0 span73.skip.length = true := by decide +kernel
theorem span74_points : span74.points (exprelAt 1 12) hardWords (branchF false) 0 span74.skip.length = true := by decide +kernel
theorem span75_points : span75.points (exprelAt 1 12) hardWords (branchF false) 0 span75.skip.length = true := by decide +kernel
theorem span76_points : span76.points (exprelAt 1 12) hardWords (branchF false) 0 span76.skip.length = true := by decide +kernel
theorem span77_points : span77.points (exprelAt 1 12) hardWords (branchF false) 0 span77.skip.length = true := by decide +kernel
theorem span78_points : span78.points (exprelAt 1 12) hardWords (branchF false) 0 span78.skip.length = true := by decide +kernel
theorem span79_points : span79.points (exprelAt 1 12) hardWords (branchF false) 0 span79.skip.length = true := by decide +kernel
theorem span80_points : span80.points (exprelAt 1 12) hardWords (branchF false) 0 span80.skip.length = true := by decide +kernel
theorem span81_points : span81.points (exprelAt 1 12) hardWords (branchF false) 0 span81.skip.length = true := by decide +kernel
theorem span82_points : span82.points (exprelAt 1 12) hardWords (branchF false) 0 span82.skip.length = true := by decide +kernel

end AsIf.Exprel
