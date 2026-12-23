import AsIf.MathCore.Log10p1Grid

/-! The entries of the walks, part 4: the function is right at each input. -/

namespace AsIf.Log10p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem downm3_0 : settled downm3 0 114 = true := by decide +kernel
theorem downm3_1 : settled downm3 114 28 = true := by decide +kernel
theorem downm2_0 : settled downm2 0 90 = true := by decide +kernel
theorem downm1_0 : settled downm1 0 64 = true := by decide +kernel
theorem down0_0 : settled down0 0 85 = true := by decide +kernel
theorem down1_0 : settled down1 0 113 = true := by decide +kernel
theorem down2_0 : settled down2 0 137 = true := by decide +kernel

end AsIf.Log10p1
