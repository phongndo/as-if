import AsIf.MathCore.Log1pDivRuns

/-! The sweeps of the function, part 17. -/

namespace AsIf.Log1pDiv
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem run151_clear_0 : run151.r.part run151.make 0 13 = true := by decide +kernel
theorem run151_clear_1 : run151.r.part run151.make 13 13 = true := by decide +kernel
theorem run151_clear_2 : run151.r.part run151.make 26 13 = true := by decide +kernel
theorem run151_clear_3 : run151.r.part run151.make 39 13 = true := by decide +kernel
theorem run151_clear_4 : run151.r.part run151.make 52 13 = true := by decide +kernel
theorem run151_clear_5 : run151.r.part run151.make 65 13 = true := by decide +kernel
theorem run151_clear_6 : run151.r.part run151.make 78 13 = true := by decide +kernel
theorem run151_clear_7 : run151.r.part run151.make 91 13 = true := by decide +kernel
theorem run151_clear_8 : run151.r.part run151.make 104 13 = true := by decide +kernel
theorem run151_clear_9 : run151.r.part run151.make 117 11 = true := by decide +kernel
theorem run151_clear_01 : run151.r.part run151.make 0 26 = true :=
  Span.join run151_clear_0 run151_clear_1 rfl rfl
theorem run151_clear_02 : run151.r.part run151.make 0 39 = true :=
  Span.join run151_clear_01 run151_clear_2 rfl rfl
theorem run151_clear_03 : run151.r.part run151.make 0 52 = true :=
  Span.join run151_clear_02 run151_clear_3 rfl rfl
theorem run151_clear_04 : run151.r.part run151.make 0 65 = true :=
  Span.join run151_clear_03 run151_clear_4 rfl rfl
theorem run151_clear_05 : run151.r.part run151.make 0 78 = true :=
  Span.join run151_clear_04 run151_clear_5 rfl rfl
theorem run151_clear_06 : run151.r.part run151.make 0 91 = true :=
  Span.join run151_clear_05 run151_clear_6 rfl rfl
theorem run151_clear_07 : run151.r.part run151.make 0 104 = true :=
  Span.join run151_clear_06 run151_clear_7 rfl rfl
theorem run151_clear_08 : run151.r.part run151.make 0 117 = true :=
  Span.join run151_clear_07 run151_clear_8 rfl rfl
theorem run151_clear : run151.r.part run151.make 0 run151.r.count = true :=
  Span.join run151_clear_08 run151_clear_9 rfl rfl
theorem run152_clear_0 : run152.r.part run152.make 0 14 = true := by decide +kernel
theorem run152_clear_1 : run152.r.part run152.make 14 14 = true := by decide +kernel
theorem run152_clear : run152.r.part run152.make 0 run152.r.count = true :=
  Span.join run152_clear_0 run152_clear_1 rfl rfl
theorem run153_clear : run153.r.part run153.make 0 run153.r.count = true := by decide +kernel
theorem run154_clear : run154.r.part run154.make 0 run154.r.count = true := by decide +kernel
theorem run155_clear : run155.r.part run155.make 0 run155.r.count = true := by decide +kernel
theorem run156_clear_0 : run156.r.part run156.make 0 13 = true := by decide +kernel
theorem run156_clear_1 : run156.r.part run156.make 13 13 = true := by decide +kernel
theorem run156_clear_2 : run156.r.part run156.make 26 13 = true := by decide +kernel
theorem run156_clear_3 : run156.r.part run156.make 39 13 = true := by decide +kernel
theorem run156_clear_4 : run156.r.part run156.make 52 13 = true := by decide +kernel
theorem run156_clear_5 : run156.r.part run156.make 65 13 = true := by decide +kernel
theorem run156_clear_6 : run156.r.part run156.make 78 13 = true := by decide +kernel
theorem run156_clear_7 : run156.r.part run156.make 91 8 = true := by decide +kernel
theorem run156_clear_01 : run156.r.part run156.make 0 26 = true :=
  Span.join run156_clear_0 run156_clear_1 rfl rfl
theorem run156_clear_02 : run156.r.part run156.make 0 39 = true :=
  Span.join run156_clear_01 run156_clear_2 rfl rfl
theorem run156_clear_03 : run156.r.part run156.make 0 52 = true :=
  Span.join run156_clear_02 run156_clear_3 rfl rfl
theorem run156_clear_04 : run156.r.part run156.make 0 65 = true :=
  Span.join run156_clear_03 run156_clear_4 rfl rfl
theorem run156_clear_05 : run156.r.part run156.make 0 78 = true :=
  Span.join run156_clear_04 run156_clear_5 rfl rfl
theorem run156_clear_06 : run156.r.part run156.make 0 91 = true :=
  Span.join run156_clear_05 run156_clear_6 rfl rfl
theorem run156_clear : run156.r.part run156.make 0 run156.r.count = true :=
  Span.join run156_clear_06 run156_clear_7 rfl rfl
theorem run157_clear_0 : run157.r.part run157.make 0 13 = true := by decide +kernel
theorem run157_clear_1 : run157.r.part run157.make 13 13 = true := by decide +kernel
theorem run157_clear_2 : run157.r.part run157.make 26 13 = true := by decide +kernel
theorem run157_clear_3 : run157.r.part run157.make 39 13 = true := by decide +kernel
theorem run157_clear_4 : run157.r.part run157.make 52 13 = true := by decide +kernel
theorem run157_clear_5 : run157.r.part run157.make 65 13 = true := by decide +kernel
theorem run157_clear_6 : run157.r.part run157.make 78 13 = true := by decide +kernel
theorem run157_clear_7 : run157.r.part run157.make 91 13 = true := by decide +kernel
theorem run157_clear_8 : run157.r.part run157.make 104 13 = true := by decide +kernel
theorem run157_clear_9 : run157.r.part run157.make 117 11 = true := by decide +kernel
theorem run157_clear_01 : run157.r.part run157.make 0 26 = true :=
  Span.join run157_clear_0 run157_clear_1 rfl rfl
theorem run157_clear_02 : run157.r.part run157.make 0 39 = true :=
  Span.join run157_clear_01 run157_clear_2 rfl rfl
theorem run157_clear_03 : run157.r.part run157.make 0 52 = true :=
  Span.join run157_clear_02 run157_clear_3 rfl rfl
theorem run157_clear_04 : run157.r.part run157.make 0 65 = true :=
  Span.join run157_clear_03 run157_clear_4 rfl rfl
theorem run157_clear_05 : run157.r.part run157.make 0 78 = true :=
  Span.join run157_clear_04 run157_clear_5 rfl rfl
theorem run157_clear_06 : run157.r.part run157.make 0 91 = true :=
  Span.join run157_clear_05 run157_clear_6 rfl rfl
theorem run157_clear_07 : run157.r.part run157.make 0 104 = true :=
  Span.join run157_clear_06 run157_clear_7 rfl rfl
theorem run157_clear_08 : run157.r.part run157.make 0 117 = true :=
  Span.join run157_clear_07 run157_clear_8 rfl rfl
theorem run157_clear : run157.r.part run157.make 0 run157.r.count = true :=
  Span.join run157_clear_08 run157_clear_9 rfl rfl
theorem run158_clear_0 : run158.r.part run158.make 0 11 = true := by decide +kernel
theorem run158_clear_1 : run158.r.part run158.make 11 11 = true := by decide +kernel
theorem run158_clear_2 : run158.r.part run158.make 22 11 = true := by decide +kernel
theorem run158_clear_01 : run158.r.part run158.make 0 22 = true :=
  Span.join run158_clear_0 run158_clear_1 rfl rfl
theorem run158_clear : run158.r.part run158.make 0 run158.r.count = true :=
  Span.join run158_clear_01 run158_clear_2 rfl rfl
theorem run159_clear : run159.r.part run159.make 0 run159.r.count = true := by decide +kernel
theorem run160_clear : run160.r.part run160.make 0 run160.r.count = true := by decide +kernel
theorem run161_clear_0 : run161.r.part run161.make 0 14 = true := by decide +kernel
theorem run161_clear_1 : run161.r.part run161.make 14 14 = true := by decide +kernel
theorem run161_clear_2 : run161.r.part run161.make 28 14 = true := by decide +kernel
theorem run161_clear_3 : run161.r.part run161.make 42 14 = true := by decide +kernel
theorem run161_clear_4 : run161.r.part run161.make 56 14 = true := by decide +kernel
theorem run161_clear_5 : run161.r.part run161.make 70 14 = true := by decide +kernel
theorem run161_clear_6 : run161.r.part run161.make 84 10 = true := by decide +kernel
theorem run161_clear_01 : run161.r.part run161.make 0 28 = true :=
  Span.join run161_clear_0 run161_clear_1 rfl rfl
theorem run161_clear_02 : run161.r.part run161.make 0 42 = true :=
  Span.join run161_clear_01 run161_clear_2 rfl rfl
theorem run161_clear_03 : run161.r.part run161.make 0 56 = true :=
  Span.join run161_clear_02 run161_clear_3 rfl rfl
theorem run161_clear_04 : run161.r.part run161.make 0 70 = true :=
  Span.join run161_clear_03 run161_clear_4 rfl rfl
theorem run161_clear_05 : run161.r.part run161.make 0 84 = true :=
  Span.join run161_clear_04 run161_clear_5 rfl rfl
theorem run161_clear : run161.r.part run161.make 0 run161.r.count = true :=
  Span.join run161_clear_05 run161_clear_6 rfl rfl

end AsIf.Log1pDiv
