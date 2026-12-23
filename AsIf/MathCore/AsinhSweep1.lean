import AsIf.MathCore.AsinhRuns

/-! No unlisted midpoint of `asinhf` lies near the image of an input, part 1. -/

namespace AsIf.Asinh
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
theorem near7_clear : near7.all (·.swept) = true := by decide +kernel
theorem near8_clear : near8.all (·.swept) = true := by decide +kernel
theorem near9_clear : near9.all (·.swept) = true := by decide +kernel

end AsIf.Asinh
