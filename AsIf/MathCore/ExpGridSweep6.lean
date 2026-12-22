import AsIf.MathCore.ExpGridRuns

/-! Sweeps of `expf`, part 6. A theorem covers a few hundred cells, so that its numbers stay below 2 GiB. -/

namespace AsIf.Exp

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem nm8_0 : nm8.part 0 1 = true := by decide +kernel
theorem nm8_clear : nm8.part 0 nm8.count = true := nm8_0

theorem pm9_0 : pm9.part 0 1 = true := by decide +kernel
theorem pm9_clear : pm9.part 0 pm9.count = true := pm9_0

theorem nm9_0 : nm9.part 0 1 = true := by decide +kernel
theorem nm9_clear : nm9.part 0 nm9.count = true := nm9_0

theorem pm10_0 : pm10.part 0 1 = true := by decide +kernel
theorem pm10_clear : pm10.part 0 pm10.count = true := pm10_0

theorem nm10_0 : nm10.part 0 1 = true := by decide +kernel
theorem nm10_clear : nm10.part 0 nm10.count = true := nm10_0

theorem pm11_0 : pm11.part 0 1 = true := by decide +kernel
theorem pm11_clear : pm11.part 0 pm11.count = true := pm11_0

theorem nm11_0 : nm11.part 0 1 = true := by decide +kernel
theorem nm11_clear : nm11.part 0 nm11.count = true := nm11_0

theorem pm12_0 : pm12.part 0 1 = true := by decide +kernel
theorem pm12_clear : pm12.part 0 pm12.count = true := pm12_0

theorem nm12_0 : nm12.part 0 1 = true := by decide +kernel
theorem nm12_clear : nm12.part 0 nm12.count = true := nm12_0

theorem pm13_0 : pm13.part 0 1 = true := by decide +kernel
theorem pm13_clear : pm13.part 0 pm13.count = true := pm13_0

theorem nm13_0 : nm13.part 0 1 = true := by decide +kernel
theorem nm13_clear : nm13.part 0 nm13.count = true := nm13_0

theorem pm14_0 : pm14.part 0 1 = true := by decide +kernel
theorem pm14_clear : pm14.part 0 pm14.count = true := pm14_0

theorem nm14_0 : nm14.part 0 1 = true := by decide +kernel
theorem nm14_clear : nm14.part 0 nm14.count = true := nm14_0

theorem pm15_0 : pm15.part 0 1 = true := by decide +kernel
theorem pm15_clear : pm15.part 0 pm15.count = true := pm15_0

theorem nm15_0 : nm15.part 0 1 = true := by decide +kernel
theorem nm15_clear : nm15.part 0 nm15.count = true := nm15_0

theorem pm16_0 : pm16.part 0 1 = true := by decide +kernel
theorem pm16_clear : pm16.part 0 pm16.count = true := pm16_0

theorem nm16_0 : nm16.part 0 1 = true := by decide +kernel
theorem nm16_clear : nm16.part 0 nm16.count = true := nm16_0

theorem pm17_0 : pm17.part 0 1 = true := by decide +kernel
theorem pm17_clear : pm17.part 0 pm17.count = true := pm17_0

theorem nm17_0 : nm17.part 0 1 = true := by decide +kernel
theorem nm17_clear : nm17.part 0 nm17.count = true := nm17_0

theorem pm18_0 : pm18.part 0 1 = true := by decide +kernel
theorem pm18_clear : pm18.part 0 pm18.count = true := pm18_0

theorem nm18_0 : nm18.part 0 1 = true := by decide +kernel
theorem nm18_clear : nm18.part 0 nm18.count = true := nm18_0

end AsIf.Exp
