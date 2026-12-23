import AsIf.MathCore.ErfInvStart
/-! Cells of the first values. -/

namespace AsIf.ErfInv
set_option Elab.async false
set_option exponentiation.threshold 6000

theorem far_ok1 : ((List.range' 96 13).all fun i => farOk i 16) = true := by decide +kernel
theorem far_ok2 : ((List.range' 109 13).all fun i => farOk i 16) = true := by decide +kernel
theorem far_ok3 : ((List.range' 122 13).all fun i => farOk i 16) = true := by decide +kernel

end AsIf.ErfInv
