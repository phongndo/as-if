import AsIf.MathCore.Log1pGrid

/-! The entries of the walks, part 3: the function is right at each input. -/

namespace AsIf.Log1p

set_option maxRecDepth 100000
set_option Elab.async false

theorem up3_1 : settled up3 114 115 = true := by decide +kernel
theorem up4_0 : settled up4 0 79 = true := by decide +kernel
theorem up4_1 : settled up4 79 61 = true := by decide +kernel
theorem up4_2 : settled up4 140 61 = true := by decide +kernel
theorem up4_3 : settled up4 201 55 = true := by decide +kernel

end AsIf.Log1p
