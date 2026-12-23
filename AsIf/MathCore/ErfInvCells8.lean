import AsIf.MathCore.ErfInvStart
/-! Cells of the first values. -/

namespace AsIf.ErfInv
set_option Elab.async false
set_option exponentiation.threshold 6000

theorem far_ok16 : ((List.range' 291 13).all fun i => farOk i 16) = true := by decide +kernel
theorem far_ok17 : ((List.range' 304 13).all fun i => farOk i 16) = true := by decide +kernel
theorem far_ok18 : ((List.range' 317 10).all fun i => farOk i 16) = true := by decide +kernel

end AsIf.ErfInv
