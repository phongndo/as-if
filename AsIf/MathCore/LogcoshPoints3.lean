import AsIf.MathCore.LogcoshPoint
import AsIf.MathCore.LogcoshRuns
import AsIf.MathCore.LogcoshMain

/-! The inputs that the sweeps of `logcoshf` skip, part 3: each is computed on its own. -/

namespace AsIf.Logcosh
open Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem span85_points : span85.points (pointAt span85.g) hardWords fastN 0 span85.skip.length = true := by decide +kernel
theorem span86_points : span86.points (pointAt span86.g) hardWords fastN 0 span86.skip.length = true := by decide +kernel
theorem span87_points : span87.points (pointAt span87.g) hardWords fastN 0 span87.skip.length = true := by decide +kernel
theorem span88_points : span88.points (pointAt span88.g) hardWords fastN 0 span88.skip.length = true := by decide +kernel
theorem span89_points_0 : span89.points (pointAt span89.g) hardWords fastN 0 38 = true := by decide +kernel
theorem span89_points_1 : span89.points (pointAt span89.g) hardWords fastN 38 37 = true := by decide +kernel
theorem span89_points : span89.points (pointAt span89.g) hardWords fastN 0 span89.skip.length = true :=
  pointRange_join span89_points_0 span89_points_1 rfl rfl
theorem span90_points_0 : span90.points (pointAt span90.g) hardWords fastN 0 31 = true := by decide +kernel
theorem span90_points_1 : span90.points (pointAt span90.g) hardWords fastN 31 31 = true := by decide +kernel
theorem span90_points_2 : span90.points (pointAt span90.g) hardWords fastN 62 31 = true := by decide +kernel
theorem span90_points_3 : span90.points (pointAt span90.g) hardWords fastN 93 31 = true := by decide +kernel
theorem span90_points_01 : span90.points (pointAt span90.g) hardWords fastN 0 62 = true :=
  pointRange_join span90_points_0 span90_points_1 rfl rfl
theorem span90_points_02 : span90.points (pointAt span90.g) hardWords fastN 0 93 = true :=
  pointRange_join span90_points_01 span90_points_2 rfl rfl
theorem span90_points : span90.points (pointAt span90.g) hardWords fastN 0 span90.skip.length = true :=
  pointRange_join span90_points_02 span90_points_3 rfl rfl
theorem span91_points : span91.points (pointAt span91.g) hardWords fastN 0 span91.skip.length = true := by decide +kernel
theorem span92_points : span92.points (pointAt span92.g) hardWords fastN 0 span92.skip.length = true := by decide +kernel
theorem span93_points : span93.points (pointAt span93.g) hardWords fastN 0 span93.skip.length = true := by decide +kernel
theorem span94_points : span94.points (pointAt span94.g) hardWords fastN 0 span94.skip.length = true := by decide +kernel
theorem span95_points : span95.points (pointAt span95.g) hardWords fastN 0 span95.skip.length = true := by decide +kernel
theorem span96_points : span96.points (pointAt span96.g) hardWords fastN 0 span96.skip.length = true := by decide +kernel
theorem span97_points : span97.points (pointAt span97.g) hardWords fastN 0 span97.skip.length = true := by decide +kernel
theorem span98_points_0 : span98.points (pointAt span98.g) hardWords fastN 0 31 = true := by decide +kernel
theorem span98_points_1 : span98.points (pointAt span98.g) hardWords fastN 31 31 = true := by decide +kernel
theorem span98_points_2 : span98.points (pointAt span98.g) hardWords fastN 62 31 = true := by decide +kernel
theorem span98_points_3 : span98.points (pointAt span98.g) hardWords fastN 93 30 = true := by decide +kernel
theorem span98_points_01 : span98.points (pointAt span98.g) hardWords fastN 0 62 = true :=
  pointRange_join span98_points_0 span98_points_1 rfl rfl
theorem span98_points_02 : span98.points (pointAt span98.g) hardWords fastN 0 93 = true :=
  pointRange_join span98_points_01 span98_points_2 rfl rfl
theorem span98_points : span98.points (pointAt span98.g) hardWords fastN 0 span98.skip.length = true :=
  pointRange_join span98_points_02 span98_points_3 rfl rfl
theorem span99_points_0 : span99.points (pointAt span99.g) hardWords fastN 0 32 = true := by decide +kernel
theorem span99_points_1 : span99.points (pointAt span99.g) hardWords fastN 32 32 = true := by decide +kernel
theorem span99_points_2 : span99.points (pointAt span99.g) hardWords fastN 64 32 = true := by decide +kernel
theorem span99_points_3 : span99.points (pointAt span99.g) hardWords fastN 96 32 = true := by decide +kernel
theorem span99_points_01 : span99.points (pointAt span99.g) hardWords fastN 0 64 = true :=
  pointRange_join span99_points_0 span99_points_1 rfl rfl
theorem span99_points_02 : span99.points (pointAt span99.g) hardWords fastN 0 96 = true :=
  pointRange_join span99_points_01 span99_points_2 rfl rfl
theorem span99_points : span99.points (pointAt span99.g) hardWords fastN 0 span99.skip.length = true :=
  pointRange_join span99_points_02 span99_points_3 rfl rfl
theorem span100_points : span100.points (pointAt span100.g) hardWords fastN 0 span100.skip.length = true := by decide +kernel
theorem span101_points : span101.points (pointAt span101.g) hardWords fastN 0 span101.skip.length = true := by decide +kernel
theorem span102_points : span102.points (pointAt span102.g) hardWords fastN 0 span102.skip.length = true := by decide +kernel
theorem span103_points : span103.points (pointAt span103.g) hardWords fastN 0 span103.skip.length = true := by decide +kernel
theorem span104_points_0 : span104.points (pointAt span104.g) hardWords fastN 0 38 = true := by decide +kernel
theorem span104_points_1 : span104.points (pointAt span104.g) hardWords fastN 38 38 = true := by decide +kernel
theorem span104_points : span104.points (pointAt span104.g) hardWords fastN 0 span104.skip.length = true :=
  pointRange_join span104_points_0 span104_points_1 rfl rfl
theorem span105_points : span105.points (pointAt span105.g) hardWords fastN 0 span105.skip.length = true := by decide +kernel
theorem span106_points_0 : span106.points (pointAt span106.g) hardWords fastN 0 32 = true := by decide +kernel
theorem span106_points_1 : span106.points (pointAt span106.g) hardWords fastN 32 32 = true := by decide +kernel
theorem span106_points_2 : span106.points (pointAt span106.g) hardWords fastN 64 31 = true := by decide +kernel
theorem span106_points_01 : span106.points (pointAt span106.g) hardWords fastN 0 64 = true :=
  pointRange_join span106_points_0 span106_points_1 rfl rfl
theorem span106_points : span106.points (pointAt span106.g) hardWords fastN 0 span106.skip.length = true :=
  pointRange_join span106_points_01 span106_points_2 rfl rfl
theorem span107_points_0 : span107.points (pointAt span107.g) hardWords fastN 0 28 = true := by decide +kernel
theorem span107_points_1 : span107.points (pointAt span107.g) hardWords fastN 28 28 = true := by decide +kernel
theorem span107_points_2 : span107.points (pointAt span107.g) hardWords fastN 56 26 = true := by decide +kernel
theorem span107_points_01 : span107.points (pointAt span107.g) hardWords fastN 0 56 = true :=
  pointRange_join span107_points_0 span107_points_1 rfl rfl
theorem span107_points : span107.points (pointAt span107.g) hardWords fastN 0 span107.skip.length = true :=
  pointRange_join span107_points_01 span107_points_2 rfl rfl
theorem span108_points : span108.points (pointAt span108.g) hardWords fastN 0 span108.skip.length = true := by decide +kernel
theorem span109_points : span109.points (pointAt span109.g) hardWords fastN 0 span109.skip.length = true := by decide +kernel
theorem span110_points : span110.points (pointAt span110.g) hardWords fastN 0 span110.skip.length = true := by decide +kernel
theorem span111_points : span111.points (pointAt span111.g) hardWords fastN 0 span111.skip.length = true := by decide +kernel

end AsIf.Logcosh
