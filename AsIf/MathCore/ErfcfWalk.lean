import AsIf.MathCore.ErfcfMills

/-! The walks over the points of the tables, in parts. -/

namespace AsIf.Mills
set_option maxRecDepth 100000
set_option exponentiation.threshold 6000
set_option Elab.async false

theorem walk10 : walkTop 1 470 122 = true := by decide +kernel
theorem walk11 : walkPart 1 353 117 = true := by decide +kernel
theorem walk12 : walkPart 1 235 118 = true := by decide +kernel
theorem walk13 : walkPart 1 117 118 = true := by decide +kernel
theorem walk14 : walkPart 1 0 117 = true := by decide +kernel
theorem walk20 : walkTop 2 332 84 = true := by decide +kernel
theorem walk21 : walkPart 2 221 111 = true := by decide +kernel
theorem walk22 : walkPart 2 110 111 = true := by decide +kernel
theorem walk23 : walkPart 2 0 110 = true := by decide +kernel

end AsIf.Mills
