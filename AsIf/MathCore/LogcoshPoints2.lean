import AsIf.MathCore.LogcoshPoint
import AsIf.MathCore.LogcoshRuns
import AsIf.MathCore.LogcoshMain

/-! The inputs that the sweeps of `logcoshf` skip, part 2: each is computed on its own. -/

namespace AsIf.Logcosh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span67_points : span67.points (pointAt span67.g) hardWords fastN 0 span67.skip.length = true := by decide +kernel
theorem span68_points_0 : span68.points (pointAt span68.g) hardWords fastN 0 29 = true := by decide +kernel
theorem span68_points_1 : span68.points (pointAt span68.g) hardWords fastN 29 29 = true := by decide +kernel
theorem span68_points : span68.points (pointAt span68.g) hardWords fastN 0 span68.skip.length = true :=
  pointRange_join span68_points_0 span68_points_1 rfl rfl
theorem span69_points_0 : span69.points (pointAt span69.g) hardWords fastN 0 29 = true := by decide +kernel
theorem span69_points_1 : span69.points (pointAt span69.g) hardWords fastN 29 29 = true := by decide +kernel
theorem span69_points : span69.points (pointAt span69.g) hardWords fastN 0 span69.skip.length = true :=
  pointRange_join span69_points_0 span69_points_1 rfl rfl
theorem span70_points : span70.points (pointAt span70.g) hardWords fastN 0 span70.skip.length = true := by decide +kernel
theorem span71_points_0 : span71.points (pointAt span71.g) hardWords fastN 0 29 = true := by decide +kernel
theorem span71_points_1 : span71.points (pointAt span71.g) hardWords fastN 29 29 = true := by decide +kernel
theorem span71_points : span71.points (pointAt span71.g) hardWords fastN 0 span71.skip.length = true :=
  pointRange_join span71_points_0 span71_points_1 rfl rfl
theorem span72_points : span72.points (pointAt span72.g) hardWords fastN 0 span72.skip.length = true := by decide +kernel
theorem span73_points : span73.points (pointAt span73.g) hardWords fastN 0 span73.skip.length = true := by decide +kernel
theorem span74_points : span74.points (pointAt span74.g) hardWords fastN 0 span74.skip.length = true := by decide +kernel
theorem span75_points : span75.points (pointAt span75.g) hardWords fastN 0 span75.skip.length = true := by decide +kernel
theorem span76_points : span76.points (pointAt span76.g) hardWords fastN 0 span76.skip.length = true := by decide +kernel
theorem span77_points_0 : span77.points (pointAt span77.g) hardWords fastN 0 31 = true := by decide +kernel
theorem span77_points_1 : span77.points (pointAt span77.g) hardWords fastN 31 31 = true := by decide +kernel
theorem span77_points : span77.points (pointAt span77.g) hardWords fastN 0 span77.skip.length = true :=
  pointRange_join span77_points_0 span77_points_1 rfl rfl
theorem span78_points_0 : span78.points (pointAt span78.g) hardWords fastN 0 23 = true := by decide +kernel
theorem span78_points_1 : span78.points (pointAt span78.g) hardWords fastN 23 22 = true := by decide +kernel
theorem span78_points : span78.points (pointAt span78.g) hardWords fastN 0 span78.skip.length = true :=
  pointRange_join span78_points_0 span78_points_1 rfl rfl
theorem span79_points_0 : span79.points (pointAt span79.g) hardWords fastN 0 38 = true := by decide +kernel
theorem span79_points_1 : span79.points (pointAt span79.g) hardWords fastN 38 38 = true := by decide +kernel
theorem span79_points : span79.points (pointAt span79.g) hardWords fastN 0 span79.skip.length = true :=
  pointRange_join span79_points_0 span79_points_1 rfl rfl
theorem span80_points_0 : span80.points (pointAt span80.g) hardWords fastN 0 29 = true := by decide +kernel
theorem span80_points_1 : span80.points (pointAt span80.g) hardWords fastN 29 29 = true := by decide +kernel
theorem span80_points : span80.points (pointAt span80.g) hardWords fastN 0 span80.skip.length = true :=
  pointRange_join span80_points_0 span80_points_1 rfl rfl
theorem span81_points : span81.points (pointAt span81.g) hardWords fastN 0 span81.skip.length = true := by decide +kernel
theorem span82_points_0 : span82.points (pointAt span82.g) hardWords fastN 0 35 = true := by decide +kernel
theorem span82_points_1 : span82.points (pointAt span82.g) hardWords fastN 35 35 = true := by decide +kernel
theorem span82_points_2 : span82.points (pointAt span82.g) hardWords fastN 70 35 = true := by decide +kernel
theorem span82_points_3 : span82.points (pointAt span82.g) hardWords fastN 105 34 = true := by decide +kernel
theorem span82_points_01 : span82.points (pointAt span82.g) hardWords fastN 0 70 = true :=
  pointRange_join span82_points_0 span82_points_1 rfl rfl
theorem span82_points_02 : span82.points (pointAt span82.g) hardWords fastN 0 105 = true :=
  pointRange_join span82_points_01 span82_points_2 rfl rfl
theorem span82_points : span82.points (pointAt span82.g) hardWords fastN 0 span82.skip.length = true :=
  pointRange_join span82_points_02 span82_points_3 rfl rfl
theorem span83_points_0 : span83.points (pointAt span83.g) hardWords fastN 0 38 = true := by decide +kernel
theorem span83_points_1 : span83.points (pointAt span83.g) hardWords fastN 38 38 = true := by decide +kernel
theorem span83_points_2 : span83.points (pointAt span83.g) hardWords fastN 76 38 = true := by decide +kernel
theorem span83_points_3 : span83.points (pointAt span83.g) hardWords fastN 114 38 = true := by decide +kernel
theorem span83_points_01 : span83.points (pointAt span83.g) hardWords fastN 0 76 = true :=
  pointRange_join span83_points_0 span83_points_1 rfl rfl
theorem span83_points_02 : span83.points (pointAt span83.g) hardWords fastN 0 114 = true :=
  pointRange_join span83_points_01 span83_points_2 rfl rfl
theorem span83_points : span83.points (pointAt span83.g) hardWords fastN 0 span83.skip.length = true :=
  pointRange_join span83_points_02 span83_points_3 rfl rfl
theorem span84_points : span84.points (pointAt span84.g) hardWords fastN 0 span84.skip.length = true := by decide +kernel

end AsIf.Logcosh
