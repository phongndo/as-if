import AsIf.MathCore.SincosPoint

/-! The kernel runs the arithmetic on the exceptions of runs 16 to 23. -/

namespace AsIf.Sincos

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem points3 (i : Nat) (h : i < 8) : pointsOk (nth (16+i)) = true := by
  iterate 8 (rcases i with _ | i; · decide +kernel)
  omega

end AsIf.Sincos
