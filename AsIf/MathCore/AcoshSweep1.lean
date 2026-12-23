import AsIf.MathCore.AcoshRuns

/-! No unlisted midpoint of `acoshf` lies near the image of an input, part 1. -/

namespace AsIf.Acosh
open Asinh

set_option maxRecDepth 100000
set_option Elab.async false

theorem near0_clear : near0.all (·.swept) = true := by decide +kernel
theorem near1_clear : near1.all (·.swept) = true := by decide +kernel
theorem near2_clear : near2.all (·.swept) = true := by decide +kernel
theorem near3_clear : near3.all (·.swept) = true := by decide +kernel
theorem near4_clear : near4.all (·.swept) = true := by decide +kernel
theorem near5_clear : near5.all (·.swept) = true := by decide +kernel
theorem near6_clear : near6.all (·.swept) = true := by decide +kernel

end AsIf.Acosh
