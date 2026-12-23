import AsIf.MathCore.TrigSincSmall

/-! The walk of `sincf`'s small branch, binade `t = 29` (`2^-6 ≤ x < 2^-5`), levels 6737 to 16736. -/

set_option Elab.async false

namespace AsIf.TrigSinc

theorem small_29_0 : piece 29 6737 8388608 9822574 2501 = true := by decide +kernel
theorem small_29_1 : piece 29 9237 9822574 11072625 2501 = true := by decide +kernel
theorem small_29_2 : piece 29 11737 11072625 12195303 2501 = true := by decide +kernel
theorem small_29_3 : piece 29 14237 12195303 13223092 2501 = true := by decide +kernel

end AsIf.TrigSinc
