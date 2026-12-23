import AsIf.MathCore.Log10p1Grid

/-! The entries of the walks, part 2: the function is right at each input. -/

namespace AsIf.Log10p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem up1_0 : settled up1 0 111 = true := by decide +kernel
theorem up1_1 : settled up1 111 60 = true := by decide +kernel
theorem up2_0 : settled up2 0 105 = true := by decide +kernel
theorem up2_1 : settled up2 105 120 = true := by decide +kernel
theorem up2_2 : settled up2 225 28 = true := by decide +kernel
theorem up3_0 : settled up3 0 62 = true := by decide +kernel
theorem up3_1 : settled up3 62 61 = true := by decide +kernel
theorem up3_2 : settled up3 123 63 = true := by decide +kernel
theorem up3_3 : settled up3 186 59 = true := by decide +kernel
theorem up4_0 : settled up4 0 64 = true := by decide +kernel
theorem up4_1 : settled up4 64 64 = true := by decide +kernel

end AsIf.Log10p1
