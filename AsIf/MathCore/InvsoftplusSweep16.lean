import AsIf.MathCore.InvsoftplusRuns

/-! Sweeps of `invsoftplusf`, part 16. -/

namespace AsIf.Invsoftplus
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem direct108_clear_0 : direct108.r.part (sizeAt direct108.up direct108.r.n 6 8 direct108.c) 0 256 = true := by decide +kernel
theorem direct108_clear_1 : direct108.r.part (sizeAt direct108.up direct108.r.n 6 8 direct108.c) 256 256 = true := by decide +kernel
theorem direct108_clear_2 : direct108.r.part (sizeAt direct108.up direct108.r.n 6 8 direct108.c) 512 256 = true := by decide +kernel
theorem direct108_clear_3 : direct108.r.part (sizeAt direct108.up direct108.r.n 6 8 direct108.c) 768 256 = true := by decide +kernel
theorem direct108_clear_01 : direct108.r.part (sizeAt direct108.up direct108.r.n 6 8 direct108.c) 0 512 = true :=
  Span.join direct108_clear_0 direct108_clear_1 rfl rfl
theorem direct108_clear_02 : direct108.r.part (sizeAt direct108.up direct108.r.n 6 8 direct108.c) 0 768 = true :=
  Span.join direct108_clear_01 direct108_clear_2 rfl rfl
theorem direct108_clear : direct108.r.part (sizeAt direct108.up direct108.r.n 6 8 direct108.c) 0 direct108.r.count = true :=
  Span.join direct108_clear_02 direct108_clear_3 rfl rfl

end AsIf.Invsoftplus
