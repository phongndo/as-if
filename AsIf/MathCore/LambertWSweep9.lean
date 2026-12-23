import AsIf.MathCore.LambertWRuns

/-! Sweeps of `lambert_w0f`, part 9. -/

namespace AsIf.Lam

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p45as0 : p45a.w.part 0 1 = true := by decide +kernel
theorem p45bs0 : p45b.w.part 0 1 = true := by decide +kernel
theorem p46as0 : p46a.w.part 0 1 = true := by decide +kernel
theorem p46bs0 : p46b.w.part 0 1 = true := by decide +kernel
theorem p47as0 : p47a.w.part 0 1 = true := by decide +kernel
theorem p47bs0 : p47b.w.part 0 1 = true := by decide +kernel
theorem p48as0 : p48a.w.part 0 1 = true := by decide +kernel
theorem p48bs0 : p48b.w.part 0 1 = true := by decide +kernel
theorem p49as0 : p49a.w.part 0 1 = true := by decide +kernel
theorem p49bs0 : p49b.w.part 0 1 = true := by decide +kernel
theorem n24s0 : n24.w.part 0 4 = true := by decide +kernel
theorem n24s4 : n24.w.part 4 4 = true := by decide +kernel
theorem n24s8 : n24.w.part 8 4 = true := by decide +kernel
theorem n24s12 : n24.w.part 12 4 = true := by decide +kernel
theorem n24s16 : n24.w.part 16 4 = true := by decide +kernel
theorem n24s20 : n24.w.part 20 4 = true := by decide +kernel
theorem n25s0 : n25.w.part 0 2 = true := by decide +kernel
theorem n25s2 : n25.w.part 2 3 = true := by decide +kernel
theorem n25s5 : n25.w.part 5 2 = true := by decide +kernel
theorem n25s7 : n25.w.part 7 3 = true := by decide +kernel

end AsIf.Lam
