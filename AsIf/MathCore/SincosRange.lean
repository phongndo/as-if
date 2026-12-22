import AsIf.MathCore.SincosArg

/-! The error of every run. -/

namespace AsIf.Sincos

set_option maxRecDepth 100000
set_option Elab.async false

theorem range_check (i : Nat) (h : i < 60) : (nth i).rangeCheck = true := by
  iterate 60 (rcases i with _ | i; · decide +kernel)
  omega

end AsIf.Sincos
