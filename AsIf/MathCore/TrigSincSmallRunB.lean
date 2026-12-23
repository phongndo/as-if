import AsIf.MathCore.TrigSincSmall

/-! The walk of `sincf`'s small branch, binade `t = 29`, levels 16737 to 26736. -/

set_option Elab.async false

namespace AsIf.TrigSinc

theorem small_29_4 : piece 29 16737 13223092 14176644 2501 = true := by decide +kernel
theorem small_29_5 : piece 29 19237 14176644 15070058 2501 = true := by decide +kernel
theorem small_29_6 : piece 29 21737 15070058 15913466 2501 = true := by decide +kernel
theorem small_29_7 : piece 29 24237 15913466 16714440 2501 = true := by decide +kernel

end AsIf.TrigSinc
