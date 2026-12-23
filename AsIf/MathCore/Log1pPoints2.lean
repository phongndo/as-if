import AsIf.MathCore.Log1pGrid

/-! The entries of the walks, part 2: the function is right at each input. -/

namespace AsIf.Log1p

set_option maxRecDepth 100000
set_option Elab.async false

theorem upm1_0 : settled upm1 0 148 = true := by decide +kernel
theorem up0_0 : settled up0 0 87 = true := by decide +kernel
theorem up0_1 : settled up0 87 4 = true := by decide +kernel
theorem up1_0 : settled up1 0 101 = true := by decide +kernel
theorem up2_0 : settled up2 0 121 = true := by decide +kernel
theorem up2_1 : settled up2 121 27 = true := by decide +kernel
theorem up3_0 : settled up3 0 114 = true := by decide +kernel

end AsIf.Log1p
