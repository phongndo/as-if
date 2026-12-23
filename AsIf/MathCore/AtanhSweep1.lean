import AsIf.MathCore.AtanhRuns

/-! No unlisted input of `atanhf` has a result near a midpoint, part 1. -/

namespace AsIf.Atanh

set_option maxRecDepth 100000
set_option Elab.async false

theorem run0_clear : run0.all (·.clear) = true := by decide +kernel
theorem run1_clear : run1.all (·.clear) = true := by decide +kernel
theorem run2_clear : run2.all (·.clear) = true := by decide +kernel
theorem run3_clear : run3.all (·.clear) = true := by decide +kernel

end AsIf.Atanh
