import AsIf.MathCore.SincosGrid

/-! The kernel sweeps the cosine polynomial: runs 53 to 59. -/

namespace AsIf.Sincos

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem sweep6 (i : Nat) (h : i < 7) : (nth (53+i)).clear = true := by
  iterate 7 (rcases i with _ | i; · decide +kernel)
  omega

end AsIf.Sincos
