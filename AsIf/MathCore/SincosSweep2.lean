import AsIf.MathCore.SincosGrid

/-! The kernel sweeps the sine polynomial: runs 13 to 24. -/

namespace AsIf.Sincos

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem sweep2 (i : Nat) (h : i < 12) : (nth (13+i)).clear = true := by
  iterate 12 (rcases i with _ | i; · decide +kernel)
  omega

end AsIf.Sincos
