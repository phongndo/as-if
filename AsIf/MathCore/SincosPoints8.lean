import AsIf.MathCore.SincosPoint

/-! The kernel runs the arithmetic on the exceptions of runs 55 to 59. -/

namespace AsIf.Sincos

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem points8 (i : Nat) (h : i < 5) : pointsOk (nth (55+i)) = true := by
  iterate 5 (rcases i with _ | i; · decide +kernel)
  omega

end AsIf.Sincos
