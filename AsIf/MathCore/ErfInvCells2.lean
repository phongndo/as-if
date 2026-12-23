import AsIf.MathCore.ErfInvStart
/-! Cells of the first values. -/

namespace AsIf.ErfInv
set_option Elab.async false
set_option exponentiation.threshold 6000

theorem near_ok2 : ((List.range' 67 30).all fun i => nearOk i (relOf i)) = true := by decide +kernel

end AsIf.ErfInv
