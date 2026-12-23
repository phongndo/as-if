import AsIf.MathCore.LambertWRuns

/-! Sweeps of `lambert_w0f`, part 6. -/

namespace AsIf.Lam

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p21s162 : p21.w.part 162 24 = true := by decide +kernel
theorem p21ts0 : p21t.w.part 0 1 = true := by decide +kernel
theorem p22s0 : p22.w.part 0 11 = true := by decide +kernel
theorem p22s11 : p22.w.part 11 12 = true := by decide +kernel
theorem p22s23 : p22.w.part 23 11 = true := by decide +kernel
theorem p22s34 : p22.w.part 34 12 = true := by decide +kernel
theorem p22s46 : p22.w.part 46 12 = true := by decide +kernel
theorem p22s58 : p22.w.part 58 11 = true := by decide +kernel
theorem p22s69 : p22.w.part 69 12 = true := by decide +kernel
theorem p22s81 : p22.w.part 81 12 = true := by decide +kernel
theorem p22ts0 : p22t.w.part 0 1 = true := by decide +kernel
theorem p23s0 : p23.w.part 0 5 = true := by decide +kernel
theorem p23s5 : p23.w.part 5 6 = true := by decide +kernel
theorem p23s11 : p23.w.part 11 6 = true := by decide +kernel
theorem p23s17 : p23.w.part 17 6 = true := by decide +kernel
theorem p23s23 : p23.w.part 23 6 = true := by decide +kernel

end AsIf.Lam
