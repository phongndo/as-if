import AsIf.MathCore.ErfInvStart
/-! Cells of the first values. -/

namespace AsIf.ErfInv
set_option Elab.async false
set_option exponentiation.threshold 6000

theorem mid_ok1 : ((List.range' 0 6).all midOk) = true := by decide +kernel
theorem mid_ok2 : ((List.range' 6 6).all midOk) = true := by decide +kernel
theorem mid_ok3 : ((List.range' 12 6).all midOk) = true := by decide +kernel

end AsIf.ErfInv
