import AsIf.MathCore.SincosPoint

/-! The kernel runs the arithmetic on the exceptions of runs 0 to 7. -/

namespace AsIf.Sincos

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem points1 (i : Nat) (h : i < 8) : pointsOk (nth (0+i)) = true := by
  iterate 8 (rcases i with _ | i; · decide +kernel)
  omega

end AsIf.Sincos
