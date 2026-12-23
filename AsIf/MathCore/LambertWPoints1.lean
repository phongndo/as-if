import AsIf.MathCore.LambertWRuns

/-! Midpoints of `lambert_w0f` that the sweeps skip, part 1. -/

namespace AsIf.Lam

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p17i0 : p17.w.items exempt p17Items 0 43 = true := by decide +kernel
theorem p17i43 : p17.w.items exempt p17Items 43 44 = true := by decide +kernel
theorem p17i87 : p17.w.items exempt p17Items 87 43 = true := by decide +kernel
theorem p17i130 : p17.w.items exempt p17Items 130 44 = true := by decide +kernel
theorem p17i174 : p17.w.items exempt p17Items 174 44 = true := by decide +kernel
theorem p18i0 : p18.w.items exempt p18Items 0 47 = true := by decide +kernel
theorem p18i47 : p18.w.items exempt p18Items 47 47 = true := by decide +kernel
theorem p18i94 : p18.w.items exempt p18Items 94 47 = true := by decide +kernel
theorem p18i141 : p18.w.items exempt p18Items 141 47 = true := by decide +kernel
theorem p18i188 : p18.w.items exempt p18Items 188 48 = true := by decide +kernel
theorem p18i236 : p18.w.items exempt p18Items 236 47 = true := by decide +kernel
theorem p18i283 : p18.w.items exempt p18Items 283 47 = true := by decide +kernel
theorem p18i330 : p18.w.items exempt p18Items 330 47 = true := by decide +kernel
theorem p18i377 : p18.w.items exempt p18Items 377 47 = true := by decide +kernel
theorem p18i424 : p18.w.items exempt p18Items 424 48 = true := by decide +kernel
theorem p18ti0 : p18t.w.items exempt p18tItems 0 0 = true := by decide +kernel
theorem p19i0 : p19.w.items exempt p19Items 0 45 = true := by decide +kernel
theorem p19i45 : p19.w.items exempt p19Items 45 45 = true := by decide +kernel
theorem p19i90 : p19.w.items exempt p19Items 90 45 = true := by decide +kernel
theorem p19i135 : p19.w.items exempt p19Items 135 45 = true := by decide +kernel
theorem p19i180 : p19.w.items exempt p19Items 180 45 = true := by decide +kernel
theorem p19ti0 : p19t.w.items exempt p19tItems 0 0 = true := by decide +kernel
theorem p20i0 : p20.w.items exempt p20Items 0 39 = true := by decide +kernel
theorem p20i39 : p20.w.items exempt p20Items 39 39 = true := by decide +kernel
theorem p20i78 : p20.w.items exempt p20Items 78 39 = true := by decide +kernel
theorem p20ti0 : p20t.w.items exempt p20tItems 0 0 = true := by decide +kernel
theorem p21i0 : p21.w.items exempt p21Items 0 35 = true := by decide +kernel
theorem p21i35 : p21.w.items exempt p21Items 35 36 = true := by decide +kernel
theorem p21ti0 : p21t.w.items exempt p21tItems 0 0 = true := by decide +kernel

end AsIf.Lam
