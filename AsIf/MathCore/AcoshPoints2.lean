import AsIf.MathCore.AcoshRuns

/-! The function is right at the inputs near the listed midpoints, part 2. -/

namespace AsIf.Acosh
open Asinh
set_option maxRecDepth 100000
set_option Elab.async false

theorem near27_right : near27.all (·.right good) = true := by decide +kernel
theorem near28_right : near28.all (·.right good) = true := by decide +kernel
theorem near29_right : near29.all (·.right good) = true := by decide +kernel
theorem near30_right : near30.all (·.right good) = true := by decide +kernel
theorem near31_right : near31.all (·.right good) = true := by decide +kernel
theorem near32_right : near32.all (·.right good) = true := by decide +kernel
theorem near33_right : near33.all (·.right good) = true := by decide +kernel
theorem near34_right : near34.all (·.right good) = true := by decide +kernel
theorem near35_right : near35.all (·.right good) = true := by decide +kernel
theorem near36_right : near36.all (·.right good) = true := by decide +kernel
theorem near37_right : near37.all (·.right good) = true := by decide +kernel
theorem near38_right : near38.all (·.right good) = true := by decide +kernel
theorem near39_right : near39.all (·.right good) = true := by decide +kernel

end AsIf.Acosh
