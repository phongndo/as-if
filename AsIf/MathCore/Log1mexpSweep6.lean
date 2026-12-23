import AsIf.MathCore.Log1mexpRuns

/-! The sweeps of the function, part 6. -/

namespace AsIf.Log1mexp
open MathCore EFT EFT.Lane Sigmoid1
open Logit

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem direct14_clear_0 : direct14.r.part (sizeAt direct14.r.n 11 11 direct14.c) 0 8 = true := by decide +kernel
theorem direct14_clear_1 : direct14.r.part (sizeAt direct14.r.n 11 11 direct14.c) 8 8 = true := by decide +kernel
theorem direct14_clear_2 : direct14.r.part (sizeAt direct14.r.n 11 11 direct14.c) 16 8 = true := by decide +kernel
theorem direct14_clear_3 : direct14.r.part (sizeAt direct14.r.n 11 11 direct14.c) 24 8 = true := by decide +kernel
theorem direct14_clear_4 : direct14.r.part (sizeAt direct14.r.n 11 11 direct14.c) 32 6 = true := by decide +kernel
theorem direct14_clear_01 : direct14.r.part (sizeAt direct14.r.n 11 11 direct14.c) 0 16 = true :=
  Span.join direct14_clear_0 direct14_clear_1 rfl rfl
theorem direct14_clear_02 : direct14.r.part (sizeAt direct14.r.n 11 11 direct14.c) 0 24 = true :=
  Span.join direct14_clear_01 direct14_clear_2 rfl rfl
theorem direct14_clear_03 : direct14.r.part (sizeAt direct14.r.n 11 11 direct14.c) 0 32 = true :=
  Span.join direct14_clear_02 direct14_clear_3 rfl rfl
theorem direct14_clear : direct14.r.part (sizeAt direct14.r.n 11 11 direct14.c) 0 direct14.r.count = true :=
  Span.join direct14_clear_03 direct14_clear_4 rfl rfl
theorem direct15_clear : direct15.r.part (sizeAt direct15.r.n 11 11 direct15.c) 0 direct15.r.count = true := by decide +kernel
theorem direct16_clear_0 : direct16.r.part (sizeAt direct16.r.n 11 11 direct16.c) 0 9 = true := by decide +kernel
theorem direct16_clear_1 : direct16.r.part (sizeAt direct16.r.n 11 11 direct16.c) 9 9 = true := by decide +kernel
theorem direct16_clear_2 : direct16.r.part (sizeAt direct16.r.n 11 11 direct16.c) 18 7 = true := by decide +kernel
theorem direct16_clear_01 : direct16.r.part (sizeAt direct16.r.n 11 11 direct16.c) 0 18 = true :=
  Span.join direct16_clear_0 direct16_clear_1 rfl rfl
theorem direct16_clear : direct16.r.part (sizeAt direct16.r.n 11 11 direct16.c) 0 direct16.r.count = true :=
  Span.join direct16_clear_01 direct16_clear_2 rfl rfl
theorem direct17_clear_0 : direct17.r.part (sizeAt direct17.r.n 10 10 direct17.c) 0 8 = true := by decide +kernel
theorem direct17_clear_1 : direct17.r.part (sizeAt direct17.r.n 10 10 direct17.c) 8 8 = true := by decide +kernel
theorem direct17_clear_2 : direct17.r.part (sizeAt direct17.r.n 10 10 direct17.c) 16 8 = true := by decide +kernel
theorem direct17_clear_3 : direct17.r.part (sizeAt direct17.r.n 10 10 direct17.c) 24 6 = true := by decide +kernel
theorem direct17_clear_01 : direct17.r.part (sizeAt direct17.r.n 10 10 direct17.c) 0 16 = true :=
  Span.join direct17_clear_0 direct17_clear_1 rfl rfl
theorem direct17_clear_02 : direct17.r.part (sizeAt direct17.r.n 10 10 direct17.c) 0 24 = true :=
  Span.join direct17_clear_01 direct17_clear_2 rfl rfl
theorem direct17_clear : direct17.r.part (sizeAt direct17.r.n 10 10 direct17.c) 0 direct17.r.count = true :=
  Span.join direct17_clear_02 direct17_clear_3 rfl rfl
theorem direct18_clear : direct18.r.part (sizeAt direct18.r.n 9 9 direct18.c) 0 direct18.r.count = true := by decide +kernel
theorem direct19_clear : direct19.r.part (sizeAt direct19.r.n 9 9 direct19.c) 0 direct19.r.count = true := by decide +kernel
theorem direct20_clear : direct20.r.part (sizeAt direct20.r.n 9 9 direct20.c) 0 direct20.r.count = true := by decide +kernel
theorem direct21_clear : direct21.r.part (sizeAt direct21.r.n 9 9 direct21.c) 0 direct21.r.count = true := by decide +kernel
theorem direct22_clear_0 : direct22.r.part (sizeAt direct22.r.n 9 9 direct22.c) 0 8 = true := by decide +kernel
theorem direct22_clear_1 : direct22.r.part (sizeAt direct22.r.n 9 9 direct22.c) 8 8 = true := by decide +kernel
theorem direct22_clear_2 : direct22.r.part (sizeAt direct22.r.n 9 9 direct22.c) 16 8 = true := by decide +kernel
theorem direct22_clear_3 : direct22.r.part (sizeAt direct22.r.n 9 9 direct22.c) 24 8 = true := by decide +kernel
theorem direct22_clear_01 : direct22.r.part (sizeAt direct22.r.n 9 9 direct22.c) 0 16 = true :=
  Span.join direct22_clear_0 direct22_clear_1 rfl rfl
theorem direct22_clear_02 : direct22.r.part (sizeAt direct22.r.n 9 9 direct22.c) 0 24 = true :=
  Span.join direct22_clear_01 direct22_clear_2 rfl rfl
theorem direct22_clear : direct22.r.part (sizeAt direct22.r.n 9 9 direct22.c) 0 direct22.r.count = true :=
  Span.join direct22_clear_02 direct22_clear_3 rfl rfl
theorem direct23_clear : direct23.r.part (sizeAt direct23.r.n 8 8 direct23.c) 0 direct23.r.count = true := by decide +kernel
theorem direct24_clear : direct24.r.part (sizeAt direct24.r.n 7 7 direct24.c) 0 direct24.r.count = true := by decide +kernel
theorem direct25_clear : direct25.r.part (sizeAt direct25.r.n 7 7 direct25.c) 0 direct25.r.count = true := by decide +kernel
theorem direct26_clear : direct26.r.part (sizeAt direct26.r.n 7 7 direct26.c) 0 direct26.r.count = true := by decide +kernel
theorem direct27_clear_0 : direct27.r.part (sizeAt direct27.r.n 8 8 direct27.c) 0 8 = true := by decide +kernel
theorem direct27_clear_1 : direct27.r.part (sizeAt direct27.r.n 8 8 direct27.c) 8 8 = true := by decide +kernel
theorem direct27_clear_2 : direct27.r.part (sizeAt direct27.r.n 8 8 direct27.c) 16 8 = true := by decide +kernel
theorem direct27_clear_3 : direct27.r.part (sizeAt direct27.r.n 8 8 direct27.c) 24 8 = true := by decide +kernel
theorem direct27_clear_4 : direct27.r.part (sizeAt direct27.r.n 8 8 direct27.c) 32 8 = true := by decide +kernel
theorem direct27_clear_5 : direct27.r.part (sizeAt direct27.r.n 8 8 direct27.c) 40 8 = true := by decide +kernel
theorem direct27_clear_6 : direct27.r.part (sizeAt direct27.r.n 8 8 direct27.c) 48 8 = true := by decide +kernel
theorem direct27_clear_01 : direct27.r.part (sizeAt direct27.r.n 8 8 direct27.c) 0 16 = true :=
  Span.join direct27_clear_0 direct27_clear_1 rfl rfl
theorem direct27_clear_02 : direct27.r.part (sizeAt direct27.r.n 8 8 direct27.c) 0 24 = true :=
  Span.join direct27_clear_01 direct27_clear_2 rfl rfl
theorem direct27_clear_03 : direct27.r.part (sizeAt direct27.r.n 8 8 direct27.c) 0 32 = true :=
  Span.join direct27_clear_02 direct27_clear_3 rfl rfl
theorem direct27_clear_04 : direct27.r.part (sizeAt direct27.r.n 8 8 direct27.c) 0 40 = true :=
  Span.join direct27_clear_03 direct27_clear_4 rfl rfl
theorem direct27_clear_05 : direct27.r.part (sizeAt direct27.r.n 8 8 direct27.c) 0 48 = true :=
  Span.join direct27_clear_04 direct27_clear_5 rfl rfl
theorem direct27_clear : direct27.r.part (sizeAt direct27.r.n 8 8 direct27.c) 0 direct27.r.count = true :=
  Span.join direct27_clear_05 direct27_clear_6 rfl rfl
theorem direct28_clear_0 : direct28.r.part (sizeAt direct28.r.n 6 6 direct28.c) 0 8 = true := by decide +kernel
theorem direct28_clear_1 : direct28.r.part (sizeAt direct28.r.n 6 6 direct28.c) 8 8 = true := by decide +kernel
theorem direct28_clear_2 : direct28.r.part (sizeAt direct28.r.n 6 6 direct28.c) 16 8 = true := by decide +kernel
theorem direct28_clear_3 : direct28.r.part (sizeAt direct28.r.n 6 6 direct28.c) 24 8 = true := by decide +kernel
theorem direct28_clear_4 : direct28.r.part (sizeAt direct28.r.n 6 6 direct28.c) 32 8 = true := by decide +kernel
theorem direct28_clear_5 : direct28.r.part (sizeAt direct28.r.n 6 6 direct28.c) 40 8 = true := by decide +kernel
theorem direct28_clear_6 : direct28.r.part (sizeAt direct28.r.n 6 6 direct28.c) 48 8 = true := by decide +kernel
theorem direct28_clear_7 : direct28.r.part (sizeAt direct28.r.n 6 6 direct28.c) 56 8 = true := by decide +kernel
theorem direct28_clear_01 : direct28.r.part (sizeAt direct28.r.n 6 6 direct28.c) 0 16 = true :=
  Span.join direct28_clear_0 direct28_clear_1 rfl rfl
theorem direct28_clear_02 : direct28.r.part (sizeAt direct28.r.n 6 6 direct28.c) 0 24 = true :=
  Span.join direct28_clear_01 direct28_clear_2 rfl rfl
theorem direct28_clear_03 : direct28.r.part (sizeAt direct28.r.n 6 6 direct28.c) 0 32 = true :=
  Span.join direct28_clear_02 direct28_clear_3 rfl rfl
theorem direct28_clear_04 : direct28.r.part (sizeAt direct28.r.n 6 6 direct28.c) 0 40 = true :=
  Span.join direct28_clear_03 direct28_clear_4 rfl rfl
theorem direct28_clear_05 : direct28.r.part (sizeAt direct28.r.n 6 6 direct28.c) 0 48 = true :=
  Span.join direct28_clear_04 direct28_clear_5 rfl rfl
theorem direct28_clear_06 : direct28.r.part (sizeAt direct28.r.n 6 6 direct28.c) 0 56 = true :=
  Span.join direct28_clear_05 direct28_clear_6 rfl rfl
theorem direct28_clear : direct28.r.part (sizeAt direct28.r.n 6 6 direct28.c) 0 direct28.r.count = true :=
  Span.join direct28_clear_06 direct28_clear_7 rfl rfl
theorem direct29_clear_0 : direct29.r.part (sizeAt direct29.r.n 7 7 direct29.c) 0 9 = true := by decide +kernel
theorem direct29_clear_1 : direct29.r.part (sizeAt direct29.r.n 7 7 direct29.c) 9 9 = true := by decide +kernel
theorem direct29_clear_2 : direct29.r.part (sizeAt direct29.r.n 7 7 direct29.c) 18 9 = true := by decide +kernel
theorem direct29_clear_01 : direct29.r.part (sizeAt direct29.r.n 7 7 direct29.c) 0 18 = true :=
  Span.join direct29_clear_0 direct29_clear_1 rfl rfl
theorem direct29_clear : direct29.r.part (sizeAt direct29.r.n 7 7 direct29.c) 0 direct29.r.count = true :=
  Span.join direct29_clear_01 direct29_clear_2 rfl rfl
theorem direct30_clear : direct30.r.part (sizeAt direct30.r.n 6 6 direct30.c) 0 direct30.r.count = true := by decide +kernel
theorem direct31_clear : direct31.r.part (sizeAt direct31.r.n 5 5 direct31.c) 0 direct31.r.count = true := by decide +kernel
theorem direct32_clear : direct32.r.part (sizeAt direct32.r.n 6 6 direct32.c) 0 direct32.r.count = true := by decide +kernel
theorem direct33_clear_0 : direct33.r.part (sizeAt direct33.r.n 7 7 direct33.c) 0 5 = true := by decide +kernel
theorem direct33_clear_1 : direct33.r.part (sizeAt direct33.r.n 7 7 direct33.c) 5 5 = true := by decide +kernel
theorem direct33_clear : direct33.r.part (sizeAt direct33.r.n 7 7 direct33.c) 0 direct33.r.count = true :=
  Span.join direct33_clear_0 direct33_clear_1 rfl rfl
theorem direct34_clear : direct34.r.part (sizeAt direct34.r.n 6 6 direct34.c) 0 direct34.r.count = true := by decide +kernel
theorem direct35_clear : direct35.r.part (sizeAt direct35.r.n 5 5 direct35.c) 0 direct35.r.count = true := by decide +kernel
theorem direct36_clear : direct36.r.part (sizeAt direct36.r.n 6 6 direct36.c) 0 direct36.r.count = true := by decide +kernel
theorem direct37_clear_0 : direct37.r.part (sizeAt direct37.r.n 7 7 direct37.c) 0 7 = true := by decide +kernel
theorem direct37_clear_1 : direct37.r.part (sizeAt direct37.r.n 7 7 direct37.c) 7 7 = true := by decide +kernel
theorem direct37_clear_2 : direct37.r.part (sizeAt direct37.r.n 7 7 direct37.c) 14 7 = true := by decide +kernel
theorem direct37_clear_01 : direct37.r.part (sizeAt direct37.r.n 7 7 direct37.c) 0 14 = true :=
  Span.join direct37_clear_0 direct37_clear_1 rfl rfl
theorem direct37_clear : direct37.r.part (sizeAt direct37.r.n 7 7 direct37.c) 0 direct37.r.count = true :=
  Span.join direct37_clear_01 direct37_clear_2 rfl rfl
theorem direct38_clear : direct38.r.part (sizeAt direct38.r.n 6 6 direct38.c) 0 direct38.r.count = true := by decide +kernel
theorem direct39_clear : direct39.r.part (sizeAt direct39.r.n 7 7 direct39.c) 0 direct39.r.count = true := by decide +kernel
theorem direct40_clear : direct40.r.part (sizeAt direct40.r.n 7 7 direct40.c) 0 direct40.r.count = true := by decide +kernel
theorem direct41_clear : direct41.r.part (sizeAt direct41.r.n 6 6 direct41.c) 0 direct41.r.count = true := by decide +kernel
theorem direct42_clear : direct42.r.part (sizeAt direct42.r.n 6 6 direct42.c) 0 direct42.r.count = true := by decide +kernel

end AsIf.Log1mexp
