import AsIf.MathCore.Log1pGrid

/-! The entries of the walks, part 5: the function is right at each input. -/

namespace AsIf.Log1p

set_option maxRecDepth 100000
set_option Elab.async false

theorem up5_5 : settled up5 326 60 = true := by decide +kernel
theorem up5_6 : settled up5 386 57 = true := by decide +kernel
theorem up6_0 : settled up6 0 65 = true := by decide +kernel
theorem up6_1 : settled up6 65 66 = true := by decide +kernel
theorem up6_2 : settled up6 131 65 = true := by decide +kernel

end AsIf.Log1p
