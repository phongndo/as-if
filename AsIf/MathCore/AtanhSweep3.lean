import AsIf.MathCore.AtanhRuns

/-! No unlisted input of `atanhf` has a result near a midpoint, part 3. -/

namespace AsIf.Atanh

set_option maxRecDepth 100000
set_option Elab.async false

theorem run7_clear : run7.all (·.clear) = true := by decide +kernel
theorem run8_clear : run8.all (·.clear) = true := by decide +kernel
theorem run9_clear : run9.all (·.clear) = true := by decide +kernel

end AsIf.Atanh
