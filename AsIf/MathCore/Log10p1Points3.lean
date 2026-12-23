import AsIf.MathCore.Log10p1Grid

/-! The entries of the walks, part 3: the function is right at each input. -/

namespace AsIf.Log10p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem up4_2 : settled up4 128 62 = true := by decide +kernel
theorem up4_3 : settled up4 190 62 = true := by decide +kernel
theorem up4_4 : settled up4 252 68 = true := by decide +kernel
theorem up4_5 : settled up4 320 63 = true := by decide +kernel
theorem up4_6 : settled up4 383 66 = true := by decide +kernel
theorem up4_7 : settled up4 449 15 = true := by decide +kernel
theorem up5_0 : settled up5 0 69 = true := by decide +kernel
theorem up5_1 : settled up5 69 72 = true := by decide +kernel
theorem downm5_0 : settled downm5 0 139 = true := by decide +kernel
theorem downm4_0 : settled downm4 0 60 = true := by decide +kernel
theorem downm4_1 : settled downm4 60 60 = true := by decide +kernel
theorem downm4_2 : settled downm4 120 23 = true := by decide +kernel

end AsIf.Log10p1
