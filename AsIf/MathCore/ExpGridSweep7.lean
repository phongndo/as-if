import AsIf.MathCore.ExpGridRuns

/-! Sweeps of `expf`, part 7. A theorem covers a few hundred cells, so that its numbers stay below 2 GiB. -/

namespace AsIf.Exp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem pm19_0 : pm19.part 0 1 = true := by decide +kernel
theorem pm19_clear : pm19.part 0 pm19.count = true := pm19_0

theorem nm19_0 : nm19.part 0 1 = true := by decide +kernel
theorem nm19_clear : nm19.part 0 nm19.count = true := nm19_0

theorem pm20_0 : pm20.part 0 1 = true := by decide +kernel
theorem pm20_clear : pm20.part 0 pm20.count = true := pm20_0

theorem nm20_0 : nm20.part 0 1 = true := by decide +kernel
theorem nm20_clear : nm20.part 0 nm20.count = true := nm20_0

theorem pm21_0 : pm21.part 0 1 = true := by decide +kernel
theorem pm21_clear : pm21.part 0 pm21.count = true := pm21_0

theorem nm21_0 : nm21.part 0 1 = true := by decide +kernel
theorem nm21_clear : nm21.part 0 nm21.count = true := nm21_0

theorem pm22_0 : pm22.part 0 1 = true := by decide +kernel
theorem pm22_clear : pm22.part 0 pm22.count = true := pm22_0

theorem nm22_0 : nm22.part 0 1 = true := by decide +kernel
theorem nm22_clear : nm22.part 0 nm22.count = true := nm22_0

theorem pm23_0 : pm23.part 0 1 = true := by decide +kernel
theorem pm23_clear : pm23.part 0 pm23.count = true := pm23_0

theorem nm23_0 : nm23.part 0 1 = true := by decide +kernel
theorem nm23_clear : nm23.part 0 nm23.count = true := nm23_0

theorem pm24_0 : pm24.part 0 1 = true := by decide +kernel
theorem pm24_clear : pm24.part 0 pm24.count = true := pm24_0

theorem nm24_0 : nm24.part 0 1 = true := by decide +kernel
theorem nm24_clear : nm24.part 0 nm24.count = true := nm24_0

theorem pm25_0 : pm25.part 0 1 = true := by decide +kernel
theorem pm25_clear : pm25.part 0 pm25.count = true := pm25_0

theorem nm25_0 : nm25.part 0 1 = true := by decide +kernel
theorem nm25_clear : nm25.part 0 nm25.count = true := nm25_0

end AsIf.Exp
