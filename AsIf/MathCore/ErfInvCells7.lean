import AsIf.MathCore.ErfInvStart
/-! Cells of the first values. -/

namespace AsIf.ErfInv
set_option Elab.async false
set_option exponentiation.threshold 6000

theorem far_ok13 : ((List.range' 252 13).all fun i => farOk i 16) = true := by decide +kernel
theorem far_ok14 : ((List.range' 265 13).all fun i => farOk i 16) = true := by decide +kernel
theorem far_ok15 : ((List.range' 278 13).all fun i => farOk i 16) = true := by decide +kernel

end AsIf.ErfInv
