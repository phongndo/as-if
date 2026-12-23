import AsIf.MathCore.InvsoftplusRuns

/-! Sweeps of `invsoftplusf`, part 9. -/

namespace AsIf.Invsoftplus
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem walk181_clear_0 : walk181.r.part (backAt walk181.r.g walk181.u walk181.r.n 6 8) 0 254 = true := by decide +kernel
theorem walk181_clear_1 : walk181.r.part (backAt walk181.r.g walk181.u walk181.r.n 6 8) 254 254 = true := by decide +kernel
theorem walk181_clear_2 : walk181.r.part (backAt walk181.r.g walk181.u walk181.r.n 6 8) 508 252 = true := by decide +kernel
theorem walk181_clear_01 : walk181.r.part (backAt walk181.r.g walk181.u walk181.r.n 6 8) 0 508 = true :=
  Span.join walk181_clear_0 walk181_clear_1 rfl rfl
theorem walk181_clear : walk181.r.part (backAt walk181.r.g walk181.u walk181.r.n 6 8) 0 walk181.r.count = true :=
  Span.join walk181_clear_01 walk181_clear_2 rfl rfl
theorem walk182_clear : walk182.r.part (backAt walk182.r.g walk182.u walk182.r.n 6 8) 0 walk182.r.count = true := by decide +kernel
theorem direct0_clear : direct0.r.part (sizeAt direct0.up direct0.r.n 6 8 direct0.c) 0 direct0.r.count = true := by decide +kernel
theorem direct1_clear : direct1.r.part (sizeAt direct1.up direct1.r.n 6 8 direct1.c) 0 direct1.r.count = true := by decide +kernel
theorem direct2_clear : direct2.r.part (sizeAt direct2.up direct2.r.n 6 8 direct2.c) 0 direct2.r.count = true := by decide +kernel
theorem direct3_clear : direct3.r.part (sizeAt direct3.up direct3.r.n 6 8 direct3.c) 0 direct3.r.count = true := by decide +kernel
theorem direct4_clear : direct4.r.part (sizeAt direct4.up direct4.r.n 6 8 direct4.c) 0 direct4.r.count = true := by decide +kernel
theorem direct5_clear_0 : direct5.r.part (sizeAt direct5.up direct5.r.n 6 8 direct5.c) 0 192 = true := by decide +kernel
theorem direct5_clear_1 : direct5.r.part (sizeAt direct5.up direct5.r.n 6 8 direct5.c) 192 192 = true := by decide +kernel
theorem direct5_clear : direct5.r.part (sizeAt direct5.up direct5.r.n 6 8 direct5.c) 0 direct5.r.count = true :=
  Span.join direct5_clear_0 direct5_clear_1 rfl rfl
theorem direct6_clear : direct6.r.part (sizeAt direct6.up direct6.r.n 6 8 direct6.c) 0 direct6.r.count = true := by decide +kernel
theorem direct7_clear : direct7.r.part (sizeAt direct7.up direct7.r.n 6 8 direct7.c) 0 direct7.r.count = true := by decide +kernel
theorem direct8_clear : direct8.r.part (sizeAt direct8.up direct8.r.n 6 8 direct8.c) 0 direct8.r.count = true := by decide +kernel
theorem direct9_clear : direct9.r.part (sizeAt direct9.up direct9.r.n 6 8 direct9.c) 0 direct9.r.count = true := by decide +kernel
theorem direct10_clear : direct10.r.part (sizeAt direct10.up direct10.r.n 6 8 direct10.c) 0 direct10.r.count = true := by decide +kernel
theorem direct11_clear : direct11.r.part (sizeAt direct11.up direct11.r.n 6 8 direct11.c) 0 direct11.r.count = true := by decide +kernel
theorem direct12_clear : direct12.r.part (sizeAt direct12.up direct12.r.n 6 8 direct12.c) 0 direct12.r.count = true := by decide +kernel
theorem direct13_clear : direct13.r.part (sizeAt direct13.up direct13.r.n 6 8 direct13.c) 0 direct13.r.count = true := by decide +kernel
theorem direct14_clear : direct14.r.part (sizeAt direct14.up direct14.r.n 6 8 direct14.c) 0 direct14.r.count = true := by decide +kernel
theorem direct15_clear : direct15.r.part (sizeAt direct15.up direct15.r.n 6 8 direct15.c) 0 direct15.r.count = true := by decide +kernel
theorem direct16_clear : direct16.r.part (sizeAt direct16.up direct16.r.n 6 8 direct16.c) 0 direct16.r.count = true := by decide +kernel
theorem direct17_clear : direct17.r.part (sizeAt direct17.up direct17.r.n 6 8 direct17.c) 0 direct17.r.count = true := by decide +kernel
theorem direct18_clear : direct18.r.part (sizeAt direct18.up direct18.r.n 6 8 direct18.c) 0 direct18.r.count = true := by decide +kernel
theorem direct19_clear : direct19.r.part (sizeAt direct19.up direct19.r.n 6 8 direct19.c) 0 direct19.r.count = true := by decide +kernel
theorem direct20_clear : direct20.r.part (sizeAt direct20.up direct20.r.n 6 8 direct20.c) 0 direct20.r.count = true := by decide +kernel
theorem direct21_clear : direct21.r.part (sizeAt direct21.up direct21.r.n 6 8 direct21.c) 0 direct21.r.count = true := by decide +kernel

end AsIf.Invsoftplus
