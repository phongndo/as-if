import AsIf.MathCore.Log10p1Grid

/-! The entries of the walks, part 1: the function is right at each input. -/

namespace AsIf.Log10p1

set_option maxRecDepth 100000
set_option Elab.async false

theorem upm5_0 : settled upm5 0 194 = true := by decide +kernel
theorem upm5_1 : settled upm5 194 14 = true := by decide +kernel
theorem upm4_0 : settled upm4 0 60 = true := by decide +kernel
theorem upm4_1 : settled upm4 60 60 = true := by decide +kernel
theorem upm4_2 : settled upm4 120 102 = true := by decide +kernel
theorem upm4_3 : settled upm4 222 50 = true := by decide +kernel
theorem upm3_0 : settled upm3 0 116 = true := by decide +kernel
theorem upm3_1 : settled upm3 116 221 = true := by decide +kernel
theorem upm2_0 : settled upm2 0 115 = true := by decide +kernel
theorem upm2_1 : settled upm2 115 22 = true := by decide +kernel
theorem upm1_0 : settled upm1 0 90 = true := by decide +kernel
theorem upm1_1 : settled upm1 90 9 = true := by decide +kernel
theorem up0_0 : settled up0 0 123 = true := by decide +kernel
theorem up0_1 : settled up0 123 6 = true := by decide +kernel

end AsIf.Log10p1
