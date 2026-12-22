import AsIf.MathCore.Exp10Runs

/-! Sweeps of `exp10f`, part 8. -/

namespace AsIf.Exp10
open AsIf.Exp (Run)

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem nm24_0 : nm24.part 0 1 = true := by decide +kernel
theorem nm24_clear : nm24.part 0 nm24.count = true := nm24_0

theorem pm25_0 : pm25.part 0 1 = true := by decide +kernel
theorem pm25_clear : pm25.part 0 pm25.count = true := pm25_0

theorem nm25_0 : nm25.part 0 1 = true := by decide +kernel
theorem nm25_clear : nm25.part 0 nm25.count = true := nm25_0

theorem pm26_0 : pm26.part 0 1 = true := by decide +kernel
theorem pm26_clear : pm26.part 0 pm26.count = true := pm26_0

theorem nm26_0 : nm26.part 0 1 = true := by decide +kernel
theorem nm26_clear : nm26.part 0 nm26.count = true := nm26_0

theorem pm27_0 : pm27.part 0 1 = true := by decide +kernel
theorem pm27_clear : pm27.part 0 pm27.count = true := pm27_0

theorem nm27_0 : nm27.part 0 1 = true := by decide +kernel
theorem nm27_clear : nm27.part 0 nm27.count = true := nm27_0

end AsIf.Exp10
