import AsIf.MathCore.AtanhRuns

/-! No unlisted input of `atanhf` has a result near a midpoint, part 2. -/

namespace AsIf.Atanh

set_option maxRecDepth 100000
set_option Elab.async false

theorem run4_clear : run4.all (·.clear) = true := by decide +kernel
theorem run5_clear : run5.all (·.clear) = true := by decide +kernel
theorem run6_clear : run6.all (·.clear) = true := by decide +kernel

end AsIf.Atanh
