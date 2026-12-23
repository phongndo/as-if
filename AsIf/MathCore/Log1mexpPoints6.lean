import AsIf.MathCore.Log1mexpRuns

/-! The inputs that the sweeps skip, part 6: each is computed on its own. -/

namespace AsIf.Log1mexp
open MathCore EFT EFT.Lane Sigmoid1
open Logit

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem direct12_points_0 : direct12.r.points (sizeOne direct12.c) hardWords magF 0 39 = true := by decide +kernel
theorem direct12_points_1 : direct12.r.points (sizeOne direct12.c) hardWords magF 39 38 = true := by decide +kernel
theorem direct12_points : direct12.r.points (sizeOne direct12.c) hardWords magF 0 direct12.r.skip.length = true :=
  pointRange_join direct12_points_0 direct12_points_1 rfl rfl
theorem direct13_points_0 : direct13.r.points (sizeOne direct13.c) hardWords magF 0 31 = true := by decide +kernel
theorem direct13_points_1 : direct13.r.points (sizeOne direct13.c) hardWords magF 31 31 = true := by decide +kernel
theorem direct13_points : direct13.r.points (sizeOne direct13.c) hardWords magF 0 direct13.r.skip.length = true :=
  pointRange_join direct13_points_0 direct13_points_1 rfl rfl
theorem direct14_points : direct14.r.points (sizeOne direct14.c) hardWords magF 0 direct14.r.skip.length = true := by decide +kernel
theorem direct15_points : direct15.r.points (sizeOne direct15.c) hardWords magF 0 direct15.r.skip.length = true := by decide +kernel
theorem direct16_points_0 : direct16.r.points (sizeOne direct16.c) hardWords magF 0 23 = true := by decide +kernel
theorem direct16_points_1 : direct16.r.points (sizeOne direct16.c) hardWords magF 23 23 = true := by decide +kernel
theorem direct16_points : direct16.r.points (sizeOne direct16.c) hardWords magF 0 direct16.r.skip.length = true :=
  pointRange_join direct16_points_0 direct16_points_1 rfl rfl
theorem direct17_points_0 : direct17.r.points (sizeOne direct17.c) hardWords magF 0 37 = true := by decide +kernel
theorem direct17_points_1 : direct17.r.points (sizeOne direct17.c) hardWords magF 37 37 = true := by decide +kernel
theorem direct17_points_2 : direct17.r.points (sizeOne direct17.c) hardWords magF 74 35 = true := by decide +kernel
theorem direct17_points_01 : direct17.r.points (sizeOne direct17.c) hardWords magF 0 74 = true :=
  pointRange_join direct17_points_0 direct17_points_1 rfl rfl
theorem direct17_points : direct17.r.points (sizeOne direct17.c) hardWords magF 0 direct17.r.skip.length = true :=
  pointRange_join direct17_points_01 direct17_points_2 rfl rfl
theorem direct18_points : direct18.r.points (sizeOne direct18.c) hardWords magF 0 direct18.r.skip.length = true := by decide +kernel
theorem direct19_points : direct19.r.points (sizeOne direct19.c) hardWords magF 0 direct19.r.skip.length = true := by decide +kernel
theorem direct20_points : direct20.r.points (sizeOne direct20.c) hardWords magF 0 direct20.r.skip.length = true := by decide +kernel
theorem direct21_points : direct21.r.points (sizeOne direct21.c) hardWords magF 0 direct21.r.skip.length = true := by decide +kernel

end AsIf.Log1mexp
