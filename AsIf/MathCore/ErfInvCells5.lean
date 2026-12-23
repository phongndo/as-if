import AsIf.MathCore.ErfInvStart
/-! Cells of the first values. -/

namespace AsIf.ErfInv
set_option Elab.async false
set_option exponentiation.threshold 6000

theorem far_ok7 : ((List.range' 174 13).all fun i => farOk i 16) = true := by decide +kernel
theorem far_ok8 : ((List.range' 187 13).all fun i => farOk i 16) = true := by decide +kernel
theorem far_ok9 : ((List.range' 200 13).all fun i => farOk i 16) = true := by decide +kernel

end AsIf.ErfInv
