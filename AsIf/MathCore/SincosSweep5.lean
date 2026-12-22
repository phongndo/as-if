import AsIf.MathCore.SincosGrid

/-! The kernel sweeps the cosine polynomial: runs 47 to 52. -/

namespace AsIf.Sincos

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem sweep5 (i : Nat) (h : i < 6) : (nth (47+i)).clear = true := by
  iterate 6 (rcases i with _ | i; · decide +kernel)
  omega

end AsIf.Sincos
