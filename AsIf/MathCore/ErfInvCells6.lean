import AsIf.MathCore.ErfInvStart
/-! Cells of the first values. -/

namespace AsIf.ErfInv
set_option Elab.async false
set_option exponentiation.threshold 6000

theorem far_ok10 : ((List.range' 213 13).all fun i => farOk i 16) = true := by decide +kernel
theorem far_ok11 : ((List.range' 226 13).all fun i => farOk i 16) = true := by decide +kernel
theorem far_ok12 : ((List.range' 239 13).all fun i => farOk i 16) = true := by decide +kernel

end AsIf.ErfInv
