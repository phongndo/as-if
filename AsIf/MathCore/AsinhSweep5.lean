import AsIf.MathCore.AsinhRuns

/-! No unlisted midpoint of `asinhf` lies near the image of an input, part 5. -/

namespace AsIf.Asinh
open Asinh

set_option maxRecDepth 100000
set_option Elab.async false

theorem near41_clear : near41.all (·.swept) = true := by decide +kernel
theorem near42_clear : near42.all (·.swept) = true := by decide +kernel
theorem near43_clear : near43.all (·.swept) = true := by decide +kernel
theorem near44_clear : near44.all (·.swept) = true := by decide +kernel
theorem near45_clear : near45.all (·.swept) = true := by decide +kernel
theorem near46_clear : near46.all (·.swept) = true := by decide +kernel
theorem near47_clear : near47.all (·.swept) = true := by decide +kernel
theorem near48_clear : near48.all (·.swept) = true := by decide +kernel
theorem near49_clear : near49.all (·.swept) = true := by decide +kernel
theorem near50_clear : near50.all (·.swept) = true := by decide +kernel
theorem near51_clear : near51.all (·.swept) = true := by decide +kernel
theorem near52_clear : near52.all (·.swept) = true := by decide +kernel
theorem near53_clear : near53.all (·.swept) = true := by decide +kernel
theorem near54_clear : near54.all (·.swept) = true := by decide +kernel
theorem near55_clear : near55.all (·.swept) = true := by decide +kernel

end AsIf.Asinh
