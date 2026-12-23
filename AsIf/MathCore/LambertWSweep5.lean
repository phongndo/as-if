import AsIf.MathCore.LambertWRuns

/-! Sweeps of `lambert_w0f`, part 5. -/

namespace AsIf.Lam

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p21s0 : p21.w.part 0 23 = true := by decide +kernel
theorem p21s23 : p21.w.part 23 23 = true := by decide +kernel
theorem p21s46 : p21.w.part 46 23 = true := by decide +kernel
theorem p21s69 : p21.w.part 69 24 = true := by decide +kernel
theorem p21s93 : p21.w.part 93 23 = true := by decide +kernel
theorem p21s116 : p21.w.part 116 23 = true := by decide +kernel
theorem p21s139 : p21.w.part 139 23 = true := by decide +kernel

end AsIf.Lam
