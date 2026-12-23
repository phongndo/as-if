import AsIf.MathCore.TrigSincSmall

/-! The walk of `sincf`'s small branch: the end of binade `t = 29`, and binade `t = 30` (`2^-7 ≤ x < 2^-6`). -/

set_option Elab.async false

namespace AsIf.TrigSinc

theorem small_29_8 : piece 29 26737 16714440 16777216 203 = true := by decide +kernel
theorem small_30_0 : piece 30 1684 8388608 13220620 2501 = true := by decide +kernel
theorem small_30_1 : piece 30 4184 13220620 16710661 2501 = true := by decide +kernel
theorem small_30_2 : piece 30 6684 16710661 16777216 55 = true := by decide +kernel

end AsIf.TrigSinc
