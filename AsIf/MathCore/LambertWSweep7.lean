import AsIf.MathCore.LambertWRuns

/-! Sweeps of `lambert_w0f`, part 7. -/

namespace AsIf.Lam

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p23s29 : p23.w.part 29 6 = true := by decide +kernel
theorem p23s35 : p23.w.part 35 6 = true := by decide +kernel
theorem p23s41 : p23.w.part 41 6 = true := by decide +kernel
theorem p23ts0 : p23t.w.part 0 1 = true := by decide +kernel
theorem p24s0 : p24.w.part 0 4 = true := by decide +kernel
theorem p24s4 : p24.w.part 4 4 = true := by decide +kernel
theorem p24s8 : p24.w.part 8 4 = true := by decide +kernel
theorem p24s12 : p24.w.part 12 4 = true := by decide +kernel
theorem p24s16 : p24.w.part 16 4 = true := by decide +kernel
theorem p24s20 : p24.w.part 20 4 = true := by decide +kernel
theorem p24ts0 : p24t.w.part 0 1 = true := by decide +kernel
theorem p25s0 : p25.w.part 0 2 = true := by decide +kernel
theorem p25s2 : p25.w.part 2 3 = true := by decide +kernel
theorem p25s5 : p25.w.part 5 2 = true := by decide +kernel
theorem p25s7 : p25.w.part 7 3 = true := by decide +kernel
theorem p25s10 : p25.w.part 10 3 = true := by decide +kernel
theorem p26s0 : p26.w.part 0 1 = true := by decide +kernel
theorem p26s1 : p26.w.part 1 2 = true := by decide +kernel
theorem p26s3 : p26.w.part 3 2 = true := by decide +kernel
theorem p26s5 : p26.w.part 5 2 = true := by decide +kernel
theorem p27s0 : p27.w.part 0 1 = true := by decide +kernel

end AsIf.Lam
