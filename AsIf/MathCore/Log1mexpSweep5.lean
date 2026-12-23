import AsIf.MathCore.Log1mexpRuns

/-! The sweeps of the function, part 5. -/

namespace AsIf.Log1mexp
open MathCore EFT EFT.Lane Sigmoid1
open Logit

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem direct1_clear_0 : direct1.r.part (sizeAt direct1.r.n 6 6 direct1.c) 0 22 = true := by decide +kernel
theorem direct1_clear_1 : direct1.r.part (sizeAt direct1.r.n 6 6 direct1.c) 22 22 = true := by decide +kernel
theorem direct1_clear_2 : direct1.r.part (sizeAt direct1.r.n 6 6 direct1.c) 44 22 = true := by decide +kernel
theorem direct1_clear_3 : direct1.r.part (sizeAt direct1.r.n 6 6 direct1.c) 66 22 = true := by decide +kernel
theorem direct1_clear_4 : direct1.r.part (sizeAt direct1.r.n 6 6 direct1.c) 88 21 = true := by decide +kernel
theorem direct1_clear_01 : direct1.r.part (sizeAt direct1.r.n 6 6 direct1.c) 0 44 = true :=
  Span.join direct1_clear_0 direct1_clear_1 rfl rfl
theorem direct1_clear_02 : direct1.r.part (sizeAt direct1.r.n 6 6 direct1.c) 0 66 = true :=
  Span.join direct1_clear_01 direct1_clear_2 rfl rfl
theorem direct1_clear_03 : direct1.r.part (sizeAt direct1.r.n 6 6 direct1.c) 0 88 = true :=
  Span.join direct1_clear_02 direct1_clear_3 rfl rfl
theorem direct1_clear : direct1.r.part (sizeAt direct1.r.n 6 6 direct1.c) 0 direct1.r.count = true :=
  Span.join direct1_clear_03 direct1_clear_4 rfl rfl
theorem direct2_clear_0 : direct2.r.part (sizeAt direct2.r.n 6 6 direct2.c) 0 17 = true := by decide +kernel
theorem direct2_clear_1 : direct2.r.part (sizeAt direct2.r.n 6 6 direct2.c) 17 17 = true := by decide +kernel
theorem direct2_clear_2 : direct2.r.part (sizeAt direct2.r.n 6 6 direct2.c) 34 16 = true := by decide +kernel
theorem direct2_clear_01 : direct2.r.part (sizeAt direct2.r.n 6 6 direct2.c) 0 34 = true :=
  Span.join direct2_clear_0 direct2_clear_1 rfl rfl
theorem direct2_clear : direct2.r.part (sizeAt direct2.r.n 6 6 direct2.c) 0 direct2.r.count = true :=
  Span.join direct2_clear_01 direct2_clear_2 rfl rfl
theorem direct3_clear : direct3.r.part (sizeAt direct3.r.n 7 7 direct3.c) 0 direct3.r.count = true := by decide +kernel
theorem direct4_clear_0 : direct4.r.part (sizeAt direct4.r.n 6 6 direct4.c) 0 23 = true := by decide +kernel
theorem direct4_clear_1 : direct4.r.part (sizeAt direct4.r.n 6 6 direct4.c) 23 23 = true := by decide +kernel
theorem direct4_clear : direct4.r.part (sizeAt direct4.r.n 6 6 direct4.c) 0 direct4.r.count = true :=
  Span.join direct4_clear_0 direct4_clear_1 rfl rfl
theorem direct5_clear : direct5.r.part (sizeAt direct5.r.n 5 5 direct5.c) 0 direct5.r.count = true := by decide +kernel
theorem direct6_clear : direct6.r.part (sizeAt direct6.r.n 5 5 direct6.c) 0 direct6.r.count = true := by decide +kernel
theorem direct7_clear : direct7.r.part (sizeAt direct7.r.n 7 7 direct7.c) 0 direct7.r.count = true := by decide +kernel
theorem direct8_clear_0 : direct8.r.part (sizeAt direct8.r.n 6 6 direct8.c) 0 22 = true := by decide +kernel
theorem direct8_clear_1 : direct8.r.part (sizeAt direct8.r.n 6 6 direct8.c) 22 22 = true := by decide +kernel
theorem direct8_clear_2 : direct8.r.part (sizeAt direct8.r.n 6 6 direct8.c) 44 20 = true := by decide +kernel
theorem direct8_clear_01 : direct8.r.part (sizeAt direct8.r.n 6 6 direct8.c) 0 44 = true :=
  Span.join direct8_clear_0 direct8_clear_1 rfl rfl
theorem direct8_clear : direct8.r.part (sizeAt direct8.r.n 6 6 direct8.c) 0 direct8.r.count = true :=
  Span.join direct8_clear_01 direct8_clear_2 rfl rfl
theorem direct9_clear : direct9.r.part (sizeAt direct9.r.n 5 5 direct9.c) 0 direct9.r.count = true := by decide +kernel
theorem direct10_clear : direct10.r.part (sizeAt direct10.r.n 5 5 direct10.c) 0 direct10.r.count = true := by decide +kernel
theorem direct11_clear : direct11.r.part (sizeAt direct11.r.n 6 6 direct11.c) 0 direct11.r.count = true := by decide +kernel
theorem direct12_clear_0 : direct12.r.part (sizeAt direct12.r.n 7 7 direct12.c) 0 21 = true := by decide +kernel
theorem direct12_clear_1 : direct12.r.part (sizeAt direct12.r.n 7 7 direct12.c) 21 21 = true := by decide +kernel
theorem direct12_clear_2 : direct12.r.part (sizeAt direct12.r.n 7 7 direct12.c) 42 20 = true := by decide +kernel
theorem direct12_clear_01 : direct12.r.part (sizeAt direct12.r.n 7 7 direct12.c) 0 42 = true :=
  Span.join direct12_clear_0 direct12_clear_1 rfl rfl
theorem direct12_clear : direct12.r.part (sizeAt direct12.r.n 7 7 direct12.c) 0 direct12.r.count = true :=
  Span.join direct12_clear_01 direct12_clear_2 rfl rfl
theorem direct13_clear_0 : direct13.r.part (sizeAt direct13.r.n 7 7 direct13.c) 0 16 = true := by decide +kernel
theorem direct13_clear_1 : direct13.r.part (sizeAt direct13.r.n 7 7 direct13.c) 16 16 = true := by decide +kernel
theorem direct13_clear : direct13.r.part (sizeAt direct13.r.n 7 7 direct13.c) 0 direct13.r.count = true :=
  Span.join direct13_clear_0 direct13_clear_1 rfl rfl

end AsIf.Log1mexp
