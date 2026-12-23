import AsIf.MathCore.LambertWRuns

/-! Sweeps of `lambert_w0f`, part 3. -/

namespace AsIf.Lam

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p19s0 : p19.w.part 0 92 = true := by decide +kernel
theorem p19s92 : p19.w.part 92 93 = true := by decide +kernel
theorem p19s185 : p19.w.part 185 92 = true := by decide +kernel
theorem p19s277 : p19.w.part 277 93 = true := by decide +kernel
theorem p19s370 : p19.w.part 370 92 = true := by decide +kernel
theorem p19s462 : p19.w.part 462 93 = true := by decide +kernel
theorem p19s555 : p19.w.part 555 92 = true := by decide +kernel
theorem p19s647 : p19.w.part 647 93 = true := by decide +kernel
theorem p19ts0 : p19t.w.part 0 1 = true := by decide +kernel
theorem p20s0 : p20.w.part 0 74 = true := by decide +kernel

end AsIf.Lam
