import AsIf.MathCore.AcoshRuns

/-! No unlisted midpoint of `acoshf` lies near the image of an input, part 5. -/

namespace AsIf.Acosh
open Asinh

set_option maxRecDepth 100000
set_option Elab.async false

theorem near27_clear : near27.all (·.swept) = true := by decide +kernel
theorem near28_clear : near28.all (·.swept) = true := by decide +kernel
theorem near29_clear : near29.all (·.swept) = true := by decide +kernel
theorem near30_clear : near30.all (·.swept) = true := by decide +kernel
theorem near31_clear : near31.all (·.swept) = true := by decide +kernel
theorem near32_clear : near32.all (·.swept) = true := by decide +kernel
theorem near33_clear : near33.all (·.swept) = true := by decide +kernel
theorem near34_clear : near34.all (·.swept) = true := by decide +kernel
theorem near35_clear : near35.all (·.swept) = true := by decide +kernel
theorem near36_clear : near36.all (·.swept) = true := by decide +kernel
theorem near37_clear : near37.all (·.swept) = true := by decide +kernel
theorem near38_clear : near38.all (·.swept) = true := by decide +kernel
theorem near39_clear : near39.all (·.swept) = true := by decide +kernel
theorem near40_clear : near40.all (·.swept) = true := by decide +kernel
theorem near41_clear : near41.all (·.swept) = true := by decide +kernel

end AsIf.Acosh
