import AsIf.MathCore.AsinhRuns

/-! No unlisted midpoint of `asinhf` lies near the image of an input, part 4. -/

namespace AsIf.Asinh
open Asinh

set_option maxRecDepth 100000
set_option Elab.async false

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

end AsIf.Asinh
