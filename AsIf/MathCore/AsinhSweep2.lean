import AsIf.MathCore.AsinhRuns

/-! No unlisted midpoint of `asinhf` lies near the image of an input, part 2. -/

namespace AsIf.Asinh
open Asinh

set_option maxRecDepth 100000
set_option Elab.async false

theorem near10_clear : near10.all (·.swept) = true := by decide +kernel
theorem near11_clear : near11.all (·.swept) = true := by decide +kernel
theorem near12_clear : near12.all (·.swept) = true := by decide +kernel
theorem near13_clear : near13.all (·.swept) = true := by decide +kernel
theorem near14_clear : near14.all (·.swept) = true := by decide +kernel
theorem near15_clear : near15.all (·.swept) = true := by decide +kernel
theorem near16_clear : near16.all (·.swept) = true := by decide +kernel
theorem near17_clear : near17.all (·.swept) = true := by decide +kernel
theorem near18_clear : near18.all (·.swept) = true := by decide +kernel
theorem near19_clear : near19.all (·.swept) = true := by decide +kernel

end AsIf.Asinh
