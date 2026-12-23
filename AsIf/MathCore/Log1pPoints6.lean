import AsIf.MathCore.Log1pGrid

/-! The entries of the walks, part 6: the function is right at each input. -/

namespace AsIf.Log1p

set_option maxRecDepth 100000
set_option Elab.async false

theorem up6_3 : settled up6 196 72 = true := by decide +kernel
theorem up6_4 : settled up6 268 50 = true := by decide +kernel
theorem downm3_0 : settled downm3 0 70 = true := by decide +kernel
theorem downm3_1 : settled downm3 70 60 = true := by decide +kernel
theorem downm3_2 : settled downm3 130 26 = true := by decide +kernel
theorem downm2_0 : settled downm2 0 84 = true := by decide +kernel

end AsIf.Log1p
