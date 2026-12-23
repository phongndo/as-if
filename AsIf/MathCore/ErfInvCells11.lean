import AsIf.MathCore.ErfInvStart
/-! Cells of the first values. -/

namespace AsIf.ErfInv
set_option Elab.async false
set_option exponentiation.threshold 6000

theorem mid_ok4 : ((List.range' 18 6).all midOk) = true := by decide +kernel
theorem mid_ok5 : ((List.range' 24 6).all midOk) = true := by decide +kernel
theorem mid_ok6 : ((List.range' 30 6).all midOk) = true := by decide +kernel

end AsIf.ErfInv
