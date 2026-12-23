import AsIf.MathCore.LambertWRuns

/-! Sweeps of `lambert_w0f`, part 2. -/

namespace AsIf.Lam

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p18s369 : p18.w.part 369 123 = true := by decide +kernel
theorem p18s492 : p18.w.part 492 123 = true := by decide +kernel
theorem p18s615 : p18.w.part 615 124 = true := by decide +kernel
theorem p18s739 : p18.w.part 739 123 = true := by decide +kernel
theorem p18s862 : p18.w.part 862 123 = true := by decide +kernel
theorem p18s985 : p18.w.part 985 123 = true := by decide +kernel
theorem p18s1108 : p18.w.part 1108 123 = true := by decide +kernel
theorem p18s1231 : p18.w.part 1231 123 = true := by decide +kernel
theorem p18s1354 : p18.w.part 1354 124 = true := by decide +kernel
theorem p18ts0 : p18t.w.part 0 1 = true := by decide +kernel

end AsIf.Lam
