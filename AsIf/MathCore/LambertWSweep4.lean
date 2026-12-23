import AsIf.MathCore.LambertWRuns

/-! Sweeps of `lambert_w0f`, part 4. -/

namespace AsIf.Lam

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p20s74 : p20.w.part 74 74 = true := by decide +kernel
theorem p20s148 : p20.w.part 148 74 = true := by decide +kernel
theorem p20s222 : p20.w.part 222 74 = true := by decide +kernel
theorem p20s296 : p20.w.part 296 74 = true := by decide +kernel
theorem p20ts0 : p20t.w.part 0 1 = true := by decide +kernel

end AsIf.Lam
