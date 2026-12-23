import AsIf.MathCore.AcoshRuns

/-! No unlisted midpoint of `acoshf` lies near the image of an input, part 3. -/

namespace AsIf.Acosh
open Asinh

set_option maxRecDepth 100000
set_option Elab.async false

theorem near13_clear : near13.all (·.swept) = true := by decide +kernel
theorem near14_clear : near14.all (·.swept) = true := by decide +kernel
theorem near15_clear : near15.all (·.swept) = true := by decide +kernel
theorem near16_clear : near16.all (·.swept) = true := by decide +kernel
theorem near17_clear : near17.all (·.swept) = true := by decide +kernel
theorem near18_clear : near18.all (·.swept) = true := by decide +kernel

end AsIf.Acosh
