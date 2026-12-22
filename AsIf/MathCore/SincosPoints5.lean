import AsIf.MathCore.SincosPoint

/-! The kernel runs the arithmetic on the exceptions of runs 32 to 39. -/

namespace AsIf.Sincos

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem points5 (i : Nat) (h : i < 8) : pointsOk (nth (32+i)) = true := by
  iterate 8 (rcases i with _ | i; · decide +kernel)
  omega

end AsIf.Sincos
