import AsIf.MathCore.LambertWRuns

/-! Sweeps of `lambert_w0f`, part 1. -/

namespace AsIf.Lam

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p17s0 : p17.w.part 0 158 = true := by decide +kernel
theorem p17s158 : p17.w.part 158 158 = true := by decide +kernel
theorem p17s316 : p17.w.part 316 158 = true := by decide +kernel
theorem p17s474 : p17.w.part 474 158 = true := by decide +kernel
theorem p17s632 : p17.w.part 632 158 = true := by decide +kernel
theorem p17s790 : p17.w.part 790 158 = true := by decide +kernel
theorem p18s0 : p18.w.part 0 123 = true := by decide +kernel
theorem p18s123 : p18.w.part 123 123 = true := by decide +kernel
theorem p18s246 : p18.w.part 246 123 = true := by decide +kernel

end AsIf.Lam
