import AsIf.MathCore.Log1pGrid

/-! The entries of the walks, part 1: the function is right at each input. -/

namespace AsIf.Log1p

set_option maxRecDepth 100000
set_option Elab.async false

theorem upm4_0 : settled upm4 0 162 = true := by decide +kernel
theorem upm3_0 : settled upm3 0 60 = true := by decide +kernel
theorem upm3_1 : settled upm3 60 60 = true := by decide +kernel
theorem upm3_2 : settled upm3 120 57 = true := by decide +kernel
theorem upm2_0 : settled upm2 0 121 = true := by decide +kernel
theorem upm2_1 : settled upm2 121 86 = true := by decide +kernel

end AsIf.Log1p
