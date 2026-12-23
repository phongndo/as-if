import AsIf.MathCore.InvsoftplusRuns

/-! Sweeps of `invsoftplusf`, part 13. -/

namespace AsIf.Invsoftplus
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem direct94_clear : direct94.r.part (sizeAt direct94.up direct94.r.n 6 8 direct94.c) 0 direct94.r.count = true := by decide +kernel
theorem direct95_clear : direct95.r.part (sizeAt direct95.up direct95.r.n 6 8 direct95.c) 0 direct95.r.count = true := by decide +kernel
theorem direct96_clear : direct96.r.part (sizeAt direct96.up direct96.r.n 6 8 direct96.c) 0 direct96.r.count = true := by decide +kernel
theorem direct97_clear : direct97.r.part (sizeAt direct97.up direct97.r.n 6 8 direct97.c) 0 direct97.r.count = true := by decide +kernel
theorem direct98_clear : direct98.r.part (sizeAt direct98.up direct98.r.n 6 8 direct98.c) 0 direct98.r.count = true := by decide +kernel
theorem direct99_clear : direct99.r.part (sizeAt direct99.up direct99.r.n 6 8 direct99.c) 0 direct99.r.count = true := by decide +kernel
theorem direct100_clear : direct100.r.part (sizeAt direct100.up direct100.r.n 6 8 direct100.c) 0 direct100.r.count = true := by decide +kernel
theorem direct101_clear : direct101.r.part (sizeAt direct101.up direct101.r.n 6 8 direct101.c) 0 direct101.r.count = true := by decide +kernel
theorem direct102_clear : direct102.r.part (sizeAt direct102.up direct102.r.n 6 8 direct102.c) 0 direct102.r.count = true := by decide +kernel
theorem direct103_clear_0 : direct103.r.part (sizeAt direct103.up direct103.r.n 6 8 direct103.c) 0 256 = true := by decide +kernel
theorem direct103_clear_1 : direct103.r.part (sizeAt direct103.up direct103.r.n 6 8 direct103.c) 256 256 = true := by decide +kernel
theorem direct103_clear : direct103.r.part (sizeAt direct103.up direct103.r.n 6 8 direct103.c) 0 direct103.r.count = true :=
  Span.join direct103_clear_0 direct103_clear_1 rfl rfl
theorem direct104_clear_0 : direct104.r.part (sizeAt direct104.up direct104.r.n 6 8 direct104.c) 0 256 = true := by decide +kernel
theorem direct104_clear_1 : direct104.r.part (sizeAt direct104.up direct104.r.n 6 8 direct104.c) 256 256 = true := by decide +kernel
theorem direct104_clear : direct104.r.part (sizeAt direct104.up direct104.r.n 6 8 direct104.c) 0 direct104.r.count = true :=
  Span.join direct104_clear_0 direct104_clear_1 rfl rfl
theorem direct105_clear_0 : direct105.r.part (sizeAt direct105.up direct105.r.n 6 8 direct105.c) 0 256 = true := by decide +kernel
theorem direct105_clear_1 : direct105.r.part (sizeAt direct105.up direct105.r.n 6 8 direct105.c) 256 256 = true := by decide +kernel
theorem direct105_clear : direct105.r.part (sizeAt direct105.up direct105.r.n 6 8 direct105.c) 0 direct105.r.count = true :=
  Span.join direct105_clear_0 direct105_clear_1 rfl rfl

end AsIf.Invsoftplus
