import AsIf.MathCore.AsinhRuns

/-! No unlisted midpoint of `asinhf` lies near the image of an input, part 3. -/

namespace AsIf.Asinh
open Asinh

set_option maxRecDepth 100000
set_option Elab.async false

theorem near20_clear : near20.all (·.swept) = true := by decide +kernel
theorem near21_clear : near21.all (·.swept) = true := by decide +kernel
theorem near22_clear : near22.all (·.swept) = true := by decide +kernel
theorem near23_clear : near23.all (·.swept) = true := by decide +kernel
theorem near24_clear : near24.all (·.swept) = true := by decide +kernel
theorem near25_clear : near25.all (·.swept) = true := by decide +kernel
theorem near26_clear : near26.all (·.swept) = true := by decide +kernel
theorem near27_clear : near27.all (·.swept) = true := by decide +kernel
theorem near28_clear : near28.all (·.swept) = true := by decide +kernel

end AsIf.Asinh
