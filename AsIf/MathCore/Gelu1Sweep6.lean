import AsIf.MathCore.Gelu1Runs

namespace AsIf.Gelu
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem side_clear98 : sideClear 98 = true := by decide +kernel
theorem side_clear99 : sideClear 99 = true := by decide +kernel
theorem side_clear100 : sideClear 100 = true := by decide +kernel
theorem side_clear101 : sideClear 101 = true := by decide +kernel
theorem side_clear102 : sideClear 102 = true := by decide +kernel

end AsIf.Gelu
