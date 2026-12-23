import AsIf.MathCore.LogitRuns

/-! The sweeps of the function, part 4. -/

namespace AsIf.Logit
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walk300_clear_0 : walk300.r.part (backAt job.inv walk300.r.g walk300.u walk300.r.n 6 6) 0 24 = true := by decide +kernel
theorem walk300_clear_1 : walk300.r.part (backAt job.inv walk300.r.g walk300.u walk300.r.n 6 6) 24 23 = true := by decide +kernel
theorem walk300_clear : walk300.r.part (backAt job.inv walk300.r.g walk300.u walk300.r.n 6 6) 0 walk300.r.count = true :=
  Span.join walk300_clear_0 walk300_clear_1 rfl rfl
theorem walk301_clear : walk301.r.part (backAt job.inv walk301.r.g walk301.u walk301.r.n 5 5) 0 walk301.r.count = true := by decide +kernel
theorem walk302_clear_0 : walk302.r.part (backAt job.inv walk302.r.g walk302.u walk302.r.n 6 6) 0 24 = true := by decide +kernel
theorem walk302_clear_1 : walk302.r.part (backAt job.inv walk302.r.g walk302.u walk302.r.n 6 6) 24 23 = true := by decide +kernel
theorem walk302_clear : walk302.r.part (backAt job.inv walk302.r.g walk302.u walk302.r.n 6 6) 0 walk302.r.count = true :=
  Span.join walk302_clear_0 walk302_clear_1 rfl rfl
theorem walk303_clear_0 : walk303.r.part (backAt job.inv walk303.r.g walk303.u walk303.r.n 5 5) 0 22 = true := by decide +kernel
theorem walk303_clear_1 : walk303.r.part (backAt job.inv walk303.r.g walk303.u walk303.r.n 5 5) 22 22 = true := by decide +kernel
theorem walk303_clear_2 : walk303.r.part (backAt job.inv walk303.r.g walk303.u walk303.r.n 5 5) 44 22 = true := by decide +kernel
theorem walk303_clear_3 : walk303.r.part (backAt job.inv walk303.r.g walk303.u walk303.r.n 5 5) 66 22 = true := by decide +kernel
theorem walk303_clear_4 : walk303.r.part (backAt job.inv walk303.r.g walk303.u walk303.r.n 5 5) 88 22 = true := by decide +kernel
theorem walk303_clear_01 : walk303.r.part (backAt job.inv walk303.r.g walk303.u walk303.r.n 5 5) 0 44 = true :=
  Span.join walk303_clear_0 walk303_clear_1 rfl rfl
theorem walk303_clear_02 : walk303.r.part (backAt job.inv walk303.r.g walk303.u walk303.r.n 5 5) 0 66 = true :=
  Span.join walk303_clear_01 walk303_clear_2 rfl rfl
theorem walk303_clear_03 : walk303.r.part (backAt job.inv walk303.r.g walk303.u walk303.r.n 5 5) 0 88 = true :=
  Span.join walk303_clear_02 walk303_clear_3 rfl rfl
theorem walk303_clear : walk303.r.part (backAt job.inv walk303.r.g walk303.u walk303.r.n 5 5) 0 walk303.r.count = true :=
  Span.join walk303_clear_03 walk303_clear_4 rfl rfl
theorem direct0_clear : direct0.r.part (oddsAt direct0.r.n 7 direct0.c) 0 direct0.r.count = true := by decide +kernel
theorem direct1_clear_0 : direct1.r.part (oddsAt direct1.r.n 6 direct1.c) 0 17 = true := by decide +kernel
theorem direct1_clear_1 : direct1.r.part (oddsAt direct1.r.n 6 direct1.c) 17 17 = true := by decide +kernel
theorem direct1_clear : direct1.r.part (oddsAt direct1.r.n 6 direct1.c) 0 direct1.r.count = true :=
  Span.join direct1_clear_0 direct1_clear_1 rfl rfl
theorem direct2_clear_0 : direct2.r.part (oddsAt direct2.r.n 7 direct2.c) 0 15 = true := by decide +kernel
theorem direct2_clear_1 : direct2.r.part (oddsAt direct2.r.n 7 direct2.c) 15 14 = true := by decide +kernel
theorem direct2_clear : direct2.r.part (oddsAt direct2.r.n 7 direct2.c) 0 direct2.r.count = true :=
  Span.join direct2_clear_0 direct2_clear_1 rfl rfl
theorem direct3_clear_0 : direct3.r.part (oddsAt direct3.r.n 7 direct3.c) 0 13 = true := by decide +kernel
theorem direct3_clear_1 : direct3.r.part (oddsAt direct3.r.n 7 direct3.c) 13 12 = true := by decide +kernel
theorem direct3_clear : direct3.r.part (oddsAt direct3.r.n 7 direct3.c) 0 direct3.r.count = true :=
  Span.join direct3_clear_0 direct3_clear_1 rfl rfl
theorem direct4_clear : direct4.r.part (oddsAt direct4.r.n 7 direct4.c) 0 direct4.r.count = true := by decide +kernel
theorem direct5_clear : direct5.r.part (oddsAt direct5.r.n 7 direct5.c) 0 direct5.r.count = true := by decide +kernel
theorem direct6_clear : direct6.r.part (oddsAt direct6.r.n 7 direct6.c) 0 direct6.r.count = true := by decide +kernel
theorem direct7_clear : direct7.r.part (oddsAt direct7.r.n 8 direct7.c) 0 direct7.r.count = true := by decide +kernel
theorem direct8_clear : direct8.r.part (oddsAt direct8.r.n 7 direct8.c) 0 direct8.r.count = true := by decide +kernel
theorem direct9_clear : direct9.r.part (oddsAt direct9.r.n 7 direct9.c) 0 direct9.r.count = true := by decide +kernel
theorem direct10_clear : direct10.r.part (oddsAt direct10.r.n 7 direct10.c) 0 direct10.r.count = true := by decide +kernel
theorem direct11_clear : direct11.r.part (oddsAt direct11.r.n 6 direct11.c) 0 direct11.r.count = true := by decide +kernel
theorem direct12_clear : direct12.r.part (oddsAt direct12.r.n 5 direct12.c) 0 direct12.r.count = true := by decide +kernel
theorem direct13_clear : direct13.r.part (oddsAt direct13.r.n 5 direct13.c) 0 direct13.r.count = true := by decide +kernel
theorem direct14_clear : direct14.r.part (oddsAt direct14.r.n 5 direct14.c) 0 direct14.r.count = true := by decide +kernel

end AsIf.Logit
