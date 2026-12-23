import AsIf.MathCore.AsinhRuns

/-! The function is right at the inputs near the listed midpoints, part 2. -/

namespace AsIf.Asinh

set_option maxRecDepth 100000
set_option Elab.async false

theorem near42_right : near42.all (·.right good) = true := by decide +kernel
theorem near43_right : near43.all (·.right good) = true := by decide +kernel
theorem near44_right : near44.all (·.right good) = true := by decide +kernel
theorem near45_right : near45.all (·.right good) = true := by decide +kernel
theorem near46_right : near46.all (·.right good) = true := by decide +kernel
theorem near47_right : near47.all (·.right good) = true := by decide +kernel
theorem near48_right : near48.all (·.right good) = true := by decide +kernel
theorem near49_right : near49.all (·.right good) = true := by decide +kernel
theorem near50_right : near50.all (·.right good) = true := by decide +kernel
theorem near51_right : near51.all (·.right good) = true := by decide +kernel
theorem near52_right : near52.all (·.right good) = true := by decide +kernel
theorem near53_right : near53.all (·.right good) = true := by decide +kernel
theorem near54_right : near54.all (·.right good) = true := by decide +kernel

end AsIf.Asinh
