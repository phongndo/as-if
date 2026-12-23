import AsIf.MathCore.AtanhRuns

/-! No unlisted input of `atanhf` has a result near a midpoint, part 7. -/

namespace AsIf.Atanh

set_option maxRecDepth 100000
set_option Elab.async false

theorem run13_clear : run13.all (·.clear) = true := by decide +kernel
theorem run14_clear : run14.all (·.clear) = true := by decide +kernel
theorem run15_clear : run15.all (·.clear) = true := by decide +kernel
theorem run16_clear : run16.all (·.clear) = true := by decide +kernel
theorem run17_clear : run17.all (·.clear) = true := by decide +kernel

end AsIf.Atanh
