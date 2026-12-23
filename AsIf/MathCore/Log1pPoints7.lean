import AsIf.MathCore.Log1pGrid

/-! The entries of the walks, part 7: the function is right at each input. -/

namespace AsIf.Log1p

set_option maxRecDepth 100000
set_option Elab.async false

theorem downm2_1 : settled downm2 84 56 = true := by decide +kernel
theorem downm1_0 : settled downm1 0 128 = true := by decide +kernel
theorem down0_0 : settled down0 0 56 = true := by decide +kernel
theorem down1_0 : settled down1 0 80 = true := by decide +kernel
theorem down2_0 : settled down2 0 103 = true := by decide +kernel
theorem down3_0 : settled down3 0 158 = true := by decide +kernel
theorem down4_0 : settled down4 0 7 = true := by decide +kernel

end AsIf.Log1p
