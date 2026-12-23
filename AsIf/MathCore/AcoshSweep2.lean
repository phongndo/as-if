import AsIf.MathCore.AcoshRuns

/-! No unlisted midpoint of `acoshf` lies near the image of an input, part 2. -/

namespace AsIf.Acosh
open Asinh

set_option maxRecDepth 100000
set_option Elab.async false

theorem near7_clear : near7.all (·.swept) = true := by decide +kernel
theorem near8_clear : near8.all (·.swept) = true := by decide +kernel
theorem near9_clear : near9.all (·.swept) = true := by decide +kernel
theorem near10_clear : near10.all (·.swept) = true := by decide +kernel
theorem near11_clear : near11.all (·.swept) = true := by decide +kernel
theorem near12_clear : near12.all (·.swept) = true := by decide +kernel

end AsIf.Acosh
