import AsIf.MathCore.Log1pGrid

/-! The entries of the walks, part 4: the function is right at each input. -/

namespace AsIf.Log1p

set_option maxRecDepth 100000
set_option Elab.async false

theorem up5_0 : settled up5 0 64 = true := by decide +kernel
theorem up5_1 : settled up5 64 64 = true := by decide +kernel
theorem up5_2 : settled up5 128 68 = true := by decide +kernel
theorem up5_3 : settled up5 196 66 = true := by decide +kernel
theorem up5_4 : settled up5 262 64 = true := by decide +kernel

end AsIf.Log1p
