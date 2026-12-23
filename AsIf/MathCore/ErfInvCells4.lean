import AsIf.MathCore.ErfInvStart
/-! Cells of the first values. -/

namespace AsIf.ErfInv
set_option Elab.async false
set_option exponentiation.threshold 6000

theorem far_ok4 : ((List.range' 135 13).all fun i => farOk i 16) = true := by decide +kernel
theorem far_ok5 : ((List.range' 148 13).all fun i => farOk i 16) = true := by decide +kernel
theorem far_ok6 : ((List.range' 161 13).all fun i => farOk i 16) = true := by decide +kernel

end AsIf.ErfInv
