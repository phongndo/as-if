import AsIf.MathCore.InvsoftplusRuns

/-! Sweeps of `invsoftplusf`, part 15. -/

namespace AsIf.Invsoftplus
open MathCore EFT EFT.Lane Sigmoid1

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem direct109_clear : direct109.r.part (sizeAt direct109.up direct109.r.n 6 8 direct109.c) 0 direct109.r.count = true := by decide +kernel

end AsIf.Invsoftplus
