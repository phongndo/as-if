import AsIf.MathCore.InvsoftplusRuns

/-! Sweeps of `invsoftplusf`, part 14. -/

namespace AsIf.Invsoftplus
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem direct106_clear_0 : direct106.r.part (sizeAt direct106.up direct106.r.n 6 8 direct106.c) 0 256 = true := by decide +kernel
theorem direct106_clear_1 : direct106.r.part (sizeAt direct106.up direct106.r.n 6 8 direct106.c) 256 256 = true := by decide +kernel
theorem direct106_clear : direct106.r.part (sizeAt direct106.up direct106.r.n 6 8 direct106.c) 0 direct106.r.count = true :=
  Span.join direct106_clear_0 direct106_clear_1 rfl rfl
theorem direct107_clear_0 : direct107.r.part (sizeAt direct107.up direct107.r.n 6 8 direct107.c) 0 256 = true := by decide +kernel
theorem direct107_clear_1 : direct107.r.part (sizeAt direct107.up direct107.r.n 6 8 direct107.c) 256 256 = true := by decide +kernel
theorem direct107_clear_2 : direct107.r.part (sizeAt direct107.up direct107.r.n 6 8 direct107.c) 512 256 = true := by decide +kernel
theorem direct107_clear_3 : direct107.r.part (sizeAt direct107.up direct107.r.n 6 8 direct107.c) 768 256 = true := by decide +kernel
theorem direct107_clear_01 : direct107.r.part (sizeAt direct107.up direct107.r.n 6 8 direct107.c) 0 512 = true :=
  Span.join direct107_clear_0 direct107_clear_1 rfl rfl
theorem direct107_clear_02 : direct107.r.part (sizeAt direct107.up direct107.r.n 6 8 direct107.c) 0 768 = true :=
  Span.join direct107_clear_01 direct107_clear_2 rfl rfl
theorem direct107_clear : direct107.r.part (sizeAt direct107.up direct107.r.n 6 8 direct107.c) 0 direct107.r.count = true :=
  Span.join direct107_clear_02 direct107_clear_3 rfl rfl

end AsIf.Invsoftplus
