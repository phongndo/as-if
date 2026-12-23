import AsIf.MathCore.CloglogRuns

/-! The inputs that the sweeps skip, part 7: each is computed on its own. -/

namespace AsIf.Cloglog
open MathCore EFT EFT.Lane Sigmoid1
open Logit

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walk320_points_0 : job.settled walk320 0 38 = true := by decide +kernel
theorem walk320_points_1 : job.settled walk320 38 38 = true := by decide +kernel
theorem walk320_points_2 : job.settled walk320 76 38 = true := by decide +kernel
theorem walk320_points_3 : job.settled walk320 114 36 = true := by decide +kernel
theorem walk320_points_01 : job.settled walk320 0 76 = true :=
  settled_join walk320_points_0 walk320_points_1 rfl rfl
theorem walk320_points_02 : job.settled walk320 0 114 = true :=
  settled_join walk320_points_01 walk320_points_2 rfl rfl
theorem walk320_points : job.settled walk320 0 walk320.r.skip.length = true :=
  settled_join walk320_points_02 walk320_points_3 rfl rfl
theorem walk321_points : job.settled walk321 0 walk321.r.skip.length = true := by decide +kernel
theorem direct0_points : direct0.r.points (sizeOne direct0.up direct0.c direct0.c') hardWords (magF direct0.up) 0 direct0.r.skip.length = true := by decide +kernel
theorem direct1_points : direct1.r.points (sizeOne direct1.up direct1.c direct1.c') hardWords (magF direct1.up) 0 direct1.r.skip.length = true := by decide +kernel
theorem direct2_points : direct2.r.points (sizeOne direct2.up direct2.c direct2.c') hardWords (magF direct2.up) 0 direct2.r.skip.length = true := by decide +kernel
theorem direct3_points : direct3.r.points (sizeOne direct3.up direct3.c direct3.c') hardWords (magF direct3.up) 0 direct3.r.skip.length = true := by decide +kernel
theorem direct4_points : direct4.r.points (sizeOne direct4.up direct4.c direct4.c') hardWords (magF direct4.up) 0 direct4.r.skip.length = true := by decide +kernel
theorem direct5_points : direct5.r.points (sizeOne direct5.up direct5.c direct5.c') hardWords (magF direct5.up) 0 direct5.r.skip.length = true := by decide +kernel
theorem direct6_points : direct6.r.points (sizeOne direct6.up direct6.c direct6.c') hardWords (magF direct6.up) 0 direct6.r.skip.length = true := by decide +kernel
theorem direct7_points : direct7.r.points (sizeOne direct7.up direct7.c direct7.c') hardWords (magF direct7.up) 0 direct7.r.skip.length = true := by decide +kernel
theorem direct8_points : direct8.r.points (sizeOne direct8.up direct8.c direct8.c') hardWords (magF direct8.up) 0 direct8.r.skip.length = true := by decide +kernel
theorem direct9_points : direct9.r.points (sizeOne direct9.up direct9.c direct9.c') hardWords (magF direct9.up) 0 direct9.r.skip.length = true := by decide +kernel
theorem direct10_points : direct10.r.points (sizeOne direct10.up direct10.c direct10.c') hardWords (magF direct10.up) 0 direct10.r.skip.length = true := by decide +kernel
theorem direct11_points : direct11.r.points (sizeOne direct11.up direct11.c direct11.c') hardWords (magF direct11.up) 0 direct11.r.skip.length = true := by decide +kernel
theorem direct12_points : direct12.r.points (sizeOne direct12.up direct12.c direct12.c') hardWords (magF direct12.up) 0 direct12.r.skip.length = true := by decide +kernel
theorem direct13_points : direct13.r.points (sizeOne direct13.up direct13.c direct13.c') hardWords (magF direct13.up) 0 direct13.r.skip.length = true := by decide +kernel
theorem direct14_points : direct14.r.points (sizeOne direct14.up direct14.c direct14.c') hardWords (magF direct14.up) 0 direct14.r.skip.length = true := by decide +kernel
theorem direct15_points : direct15.r.points (sizeOne direct15.up direct15.c direct15.c') hardWords (magF direct15.up) 0 direct15.r.skip.length = true := by decide +kernel
theorem direct16_points : direct16.r.points (sizeOne direct16.up direct16.c direct16.c') hardWords (magF direct16.up) 0 direct16.r.skip.length = true := by decide +kernel
theorem direct17_points : direct17.r.points (sizeOne direct17.up direct17.c direct17.c') hardWords (magF direct17.up) 0 direct17.r.skip.length = true := by decide +kernel
theorem direct18_points : direct18.r.points (sizeOne direct18.up direct18.c direct18.c') hardWords (magF direct18.up) 0 direct18.r.skip.length = true := by decide +kernel
theorem direct19_points : direct19.r.points (sizeOne direct19.up direct19.c direct19.c') hardWords (magF direct19.up) 0 direct19.r.skip.length = true := by decide +kernel
theorem direct20_points : direct20.r.points (sizeOne direct20.up direct20.c direct20.c') hardWords (magF direct20.up) 0 direct20.r.skip.length = true := by decide +kernel
theorem direct21_points : direct21.r.points (sizeOne direct21.up direct21.c direct21.c') hardWords (magF direct21.up) 0 direct21.r.skip.length = true := by decide +kernel
theorem direct22_points : direct22.r.points (sizeOne direct22.up direct22.c direct22.c') hardWords (magF direct22.up) 0 direct22.r.skip.length = true := by decide +kernel
theorem direct23_points : direct23.r.points (sizeOne direct23.up direct23.c direct23.c') hardWords (magF direct23.up) 0 direct23.r.skip.length = true := by decide +kernel
theorem direct24_points : direct24.r.points (sizeOne direct24.up direct24.c direct24.c') hardWords (magF direct24.up) 0 direct24.r.skip.length = true := by decide +kernel
theorem direct25_points : direct25.r.points (sizeOne direct25.up direct25.c direct25.c') hardWords (magF direct25.up) 0 direct25.r.skip.length = true := by decide +kernel
theorem direct26_points : direct26.r.points (sizeOne direct26.up direct26.c direct26.c') hardWords (magF direct26.up) 0 direct26.r.skip.length = true := by decide +kernel
theorem direct27_points : direct27.r.points (sizeOne direct27.up direct27.c direct27.c') hardWords (magF direct27.up) 0 direct27.r.skip.length = true := by decide +kernel
theorem direct28_points : direct28.r.points (sizeOne direct28.up direct28.c direct28.c') hardWords (magF direct28.up) 0 direct28.r.skip.length = true := by decide +kernel
theorem direct29_points : direct29.r.points (sizeOne direct29.up direct29.c direct29.c') hardWords (magF direct29.up) 0 direct29.r.skip.length = true := by decide +kernel
theorem direct30_points : direct30.r.points (sizeOne direct30.up direct30.c direct30.c') hardWords (magF direct30.up) 0 direct30.r.skip.length = true := by decide +kernel
theorem direct31_points : direct31.r.points (sizeOne direct31.up direct31.c direct31.c') hardWords (magF direct31.up) 0 direct31.r.skip.length = true := by decide +kernel
theorem direct32_points : direct32.r.points (sizeOne direct32.up direct32.c direct32.c') hardWords (magF direct32.up) 0 direct32.r.skip.length = true := by decide +kernel
theorem direct33_points : direct33.r.points (sizeOne direct33.up direct33.c direct33.c') hardWords (magF direct33.up) 0 direct33.r.skip.length = true := by decide +kernel
theorem direct34_points : direct34.r.points (sizeOne direct34.up direct34.c direct34.c') hardWords (magF direct34.up) 0 direct34.r.skip.length = true := by decide +kernel
theorem direct35_points : direct35.r.points (sizeOne direct35.up direct35.c direct35.c') hardWords (magF direct35.up) 0 direct35.r.skip.length = true := by decide +kernel
theorem direct36_points : direct36.r.points (sizeOne direct36.up direct36.c direct36.c') hardWords (magF direct36.up) 0 direct36.r.skip.length = true := by decide +kernel
theorem direct37_points : direct37.r.points (sizeOne direct37.up direct37.c direct37.c') hardWords (magF direct37.up) 0 direct37.r.skip.length = true := by decide +kernel

end AsIf.Cloglog
