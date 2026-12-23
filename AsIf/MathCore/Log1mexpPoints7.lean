import AsIf.MathCore.Log1mexpRuns

/-! The inputs that the sweeps skip, part 7: each is computed on its own. -/

namespace AsIf.Log1mexp
open MathCore EFT EFT.Lane Sigmoid1
open Logit

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem direct22_points_0 : direct22.r.points (sizeOne direct22.c) hardWords magF 0 39 = true := by decide +kernel
theorem direct22_points_1 : direct22.r.points (sizeOne direct22.c) hardWords magF 39 39 = true := by decide +kernel
theorem direct22_points_2 : direct22.r.points (sizeOne direct22.c) hardWords magF 78 39 = true := by decide +kernel
theorem direct22_points_3 : direct22.r.points (sizeOne direct22.c) hardWords magF 117 39 = true := by decide +kernel
theorem direct22_points_4 : direct22.r.points (sizeOne direct22.c) hardWords magF 156 39 = true := by decide +kernel
theorem direct22_points_5 : direct22.r.points (sizeOne direct22.c) hardWords magF 195 35 = true := by decide +kernel
theorem direct22_points_01 : direct22.r.points (sizeOne direct22.c) hardWords magF 0 78 = true :=
  pointRange_join direct22_points_0 direct22_points_1 rfl rfl
theorem direct22_points_02 : direct22.r.points (sizeOne direct22.c) hardWords magF 0 117 = true :=
  pointRange_join direct22_points_01 direct22_points_2 rfl rfl
theorem direct22_points_03 : direct22.r.points (sizeOne direct22.c) hardWords magF 0 156 = true :=
  pointRange_join direct22_points_02 direct22_points_3 rfl rfl
theorem direct22_points_04 : direct22.r.points (sizeOne direct22.c) hardWords magF 0 195 = true :=
  pointRange_join direct22_points_03 direct22_points_4 rfl rfl
theorem direct22_points : direct22.r.points (sizeOne direct22.c) hardWords magF 0 direct22.r.skip.length = true :=
  pointRange_join direct22_points_04 direct22_points_5 rfl rfl
theorem direct23_points : direct23.r.points (sizeOne direct23.c) hardWords magF 0 direct23.r.skip.length = true := by decide +kernel
theorem direct24_points : direct24.r.points (sizeOne direct24.c) hardWords magF 0 direct24.r.skip.length = true := by decide +kernel
theorem direct25_points : direct25.r.points (sizeOne direct25.c) hardWords magF 0 direct25.r.skip.length = true := by decide +kernel
theorem direct26_points : direct26.r.points (sizeOne direct26.c) hardWords magF 0 direct26.r.skip.length = true := by decide +kernel
theorem direct27_points : direct27.r.points (sizeOne direct27.c) hardWords magF 0 direct27.r.skip.length = true := by decide +kernel
theorem direct28_points : direct28.r.points (sizeOne direct28.c) hardWords magF 0 direct28.r.skip.length = true := by decide +kernel
theorem direct29_points : direct29.r.points (sizeOne direct29.c) hardWords magF 0 direct29.r.skip.length = true := by decide +kernel
theorem direct30_points : direct30.r.points (sizeOne direct30.c) hardWords magF 0 direct30.r.skip.length = true := by decide +kernel
theorem direct31_points : direct31.r.points (sizeOne direct31.c) hardWords magF 0 direct31.r.skip.length = true := by decide +kernel
theorem direct32_points : direct32.r.points (sizeOne direct32.c) hardWords magF 0 direct32.r.skip.length = true := by decide +kernel
theorem direct33_points : direct33.r.points (sizeOne direct33.c) hardWords magF 0 direct33.r.skip.length = true := by decide +kernel
theorem direct34_points : direct34.r.points (sizeOne direct34.c) hardWords magF 0 direct34.r.skip.length = true := by decide +kernel
theorem direct35_points : direct35.r.points (sizeOne direct35.c) hardWords magF 0 direct35.r.skip.length = true := by decide +kernel
theorem direct36_points : direct36.r.points (sizeOne direct36.c) hardWords magF 0 direct36.r.skip.length = true := by decide +kernel
theorem direct37_points : direct37.r.points (sizeOne direct37.c) hardWords magF 0 direct37.r.skip.length = true := by decide +kernel
theorem direct38_points : direct38.r.points (sizeOne direct38.c) hardWords magF 0 direct38.r.skip.length = true := by decide +kernel
theorem direct39_points : direct39.r.points (sizeOne direct39.c) hardWords magF 0 direct39.r.skip.length = true := by decide +kernel
theorem direct40_points : direct40.r.points (sizeOne direct40.c) hardWords magF 0 direct40.r.skip.length = true := by decide +kernel
theorem direct41_points : direct41.r.points (sizeOne direct41.c) hardWords magF 0 direct41.r.skip.length = true := by decide +kernel
theorem direct42_points : direct42.r.points (sizeOne direct42.c) hardWords magF 0 direct42.r.skip.length = true := by decide +kernel
theorem direct43_points : direct43.r.points (sizeOne direct43.c) hardWords magF 0 direct43.r.skip.length = true := by decide +kernel
theorem direct44_points : direct44.r.points (sizeOne direct44.c) hardWords magF 0 direct44.r.skip.length = true := by decide +kernel
theorem direct45_points : direct45.r.points (sizeOne direct45.c) hardWords magF 0 direct45.r.skip.length = true := by decide +kernel
theorem direct46_points : direct46.r.points (sizeOne direct46.c) hardWords magF 0 direct46.r.skip.length = true := by decide +kernel
theorem direct47_points : direct47.r.points (sizeOne direct47.c) hardWords magF 0 direct47.r.skip.length = true := by decide +kernel
theorem direct48_points : direct48.r.points (sizeOne direct48.c) hardWords magF 0 direct48.r.skip.length = true := by decide +kernel
theorem direct49_points : direct49.r.points (sizeOne direct49.c) hardWords magF 0 direct49.r.skip.length = true := by decide +kernel

end AsIf.Log1mexp
