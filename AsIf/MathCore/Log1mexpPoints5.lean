import AsIf.MathCore.Log1mexpRuns

/-! The inputs that the sweeps skip, part 5: each is computed on its own. -/

namespace AsIf.Log1mexp
open MathCore EFT EFT.Lane Sigmoid1
open Logit

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walk341_points_0 : job.settled walk341 0 28 = true := by decide +kernel
theorem walk341_points_1 : job.settled walk341 28 28 = true := by decide +kernel
theorem walk341_points_2 : job.settled walk341 56 27 = true := by decide +kernel
theorem walk341_points_01 : job.settled walk341 0 56 = true :=
  settled_join walk341_points_0 walk341_points_1 rfl rfl
theorem walk341_points : job.settled walk341 0 walk341.r.skip.length = true :=
  settled_join walk341_points_01 walk341_points_2 rfl rfl
theorem walk342_points : job.settled walk342 0 walk342.r.skip.length = true := by decide +kernel
theorem walk343_points_0 : job.settled walk343 0 31 = true := by decide +kernel
theorem walk343_points_1 : job.settled walk343 31 31 = true := by decide +kernel
theorem walk343_points_2 : job.settled walk343 62 31 = true := by decide +kernel
theorem walk343_points_01 : job.settled walk343 0 62 = true :=
  settled_join walk343_points_0 walk343_points_1 rfl rfl
theorem walk343_points : job.settled walk343 0 walk343.r.skip.length = true :=
  settled_join walk343_points_01 walk343_points_2 rfl rfl
theorem walk344_points : job.settled walk344 0 walk344.r.skip.length = true := by decide +kernel
theorem walk345_points : job.settled walk345 0 walk345.r.skip.length = true := by decide +kernel
theorem direct0_points : direct0.r.points (sizeOne direct0.c) hardWords magF 0 direct0.r.skip.length = true := by decide +kernel
theorem direct1_points_0 : direct1.r.points (sizeOne direct1.c) hardWords magF 0 28 = true := by decide +kernel
theorem direct1_points_1 : direct1.r.points (sizeOne direct1.c) hardWords magF 28 28 = true := by decide +kernel
theorem direct1_points_2 : direct1.r.points (sizeOne direct1.c) hardWords magF 56 26 = true := by decide +kernel
theorem direct1_points_01 : direct1.r.points (sizeOne direct1.c) hardWords magF 0 56 = true :=
  pointRange_join direct1_points_0 direct1_points_1 rfl rfl
theorem direct1_points : direct1.r.points (sizeOne direct1.c) hardWords magF 0 direct1.r.skip.length = true :=
  pointRange_join direct1_points_01 direct1_points_2 rfl rfl
theorem direct2_points : direct2.r.points (sizeOne direct2.c) hardWords magF 0 direct2.r.skip.length = true := by decide +kernel
theorem direct3_points : direct3.r.points (sizeOne direct3.c) hardWords magF 0 direct3.r.skip.length = true := by decide +kernel
theorem direct4_points : direct4.r.points (sizeOne direct4.c) hardWords magF 0 direct4.r.skip.length = true := by decide +kernel
theorem direct5_points : direct5.r.points (sizeOne direct5.c) hardWords magF 0 direct5.r.skip.length = true := by decide +kernel
theorem direct6_points : direct6.r.points (sizeOne direct6.c) hardWords magF 0 direct6.r.skip.length = true := by decide +kernel
theorem direct7_points : direct7.r.points (sizeOne direct7.c) hardWords magF 0 direct7.r.skip.length = true := by decide +kernel
theorem direct8_points_0 : direct8.r.points (sizeOne direct8.c) hardWords magF 0 31 = true := by decide +kernel
theorem direct8_points_1 : direct8.r.points (sizeOne direct8.c) hardWords magF 31 30 = true := by decide +kernel
theorem direct8_points : direct8.r.points (sizeOne direct8.c) hardWords magF 0 direct8.r.skip.length = true :=
  pointRange_join direct8_points_0 direct8_points_1 rfl rfl
theorem direct9_points : direct9.r.points (sizeOne direct9.c) hardWords magF 0 direct9.r.skip.length = true := by decide +kernel
theorem direct10_points : direct10.r.points (sizeOne direct10.c) hardWords magF 0 direct10.r.skip.length = true := by decide +kernel
theorem direct11_points : direct11.r.points (sizeOne direct11.c) hardWords magF 0 direct11.r.skip.length = true := by decide +kernel

end AsIf.Log1mexp
