import AsIf.MathCore.Exp10Runs

/-! Sweeps of `exp10f`, part 6. -/

namespace AsIf.Exp10
open AsIf.Exp (Run)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem nm4_0 : nm4.part 0 8 = true := by decide +kernel
theorem nm4_clear : nm4.part 0 nm4.count = true := nm4_0

theorem pm5_0 : pm5.part 0 4 = true := by decide +kernel
theorem pm5_clear : pm5.part 0 pm5.count = true := pm5_0

theorem nm5_0 : nm5.part 0 4 = true := by decide +kernel
theorem nm5_clear : nm5.part 0 nm5.count = true := nm5_0

theorem pm6_0 : pm6.part 0 3 = true := by decide +kernel
theorem pm6_clear : pm6.part 0 pm6.count = true := pm6_0

theorem nm6_0 : nm6.part 0 3 = true := by decide +kernel
theorem nm6_clear : nm6.part 0 nm6.count = true := nm6_0

theorem pm7_0 : pm7.part 0 2 = true := by decide +kernel
theorem pm7_clear : pm7.part 0 pm7.count = true := pm7_0

theorem nm7_0 : nm7.part 0 2 = true := by decide +kernel
theorem nm7_clear : nm7.part 0 nm7.count = true := nm7_0

theorem pm8_0 : pm8.part 0 1 = true := by decide +kernel
theorem pm8_clear : pm8.part 0 pm8.count = true := pm8_0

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

end AsIf.Exp10
