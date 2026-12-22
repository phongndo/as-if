import AsIf.MathCore.SincosPoint

/-! The kernel runs the arithmetic on the exceptions of runs 40 to 46. -/

namespace AsIf.Sincos

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem points6 (i : Nat) (h : i < 7) : pointsOk (nth (40+i)) = true := by
  iterate 7 (rcases i with _ | i; · decide +kernel)
  omega

end AsIf.Sincos
