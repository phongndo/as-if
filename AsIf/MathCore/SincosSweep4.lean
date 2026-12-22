import AsIf.MathCore.SincosGrid

/-! The kernel sweeps the sine polynomial: runs 37 to 46. -/

namespace AsIf.Sincos

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem sweep4 (i : Nat) (h : i < 10) : (nth (37+i)).clear = true := by
  iterate 10 (rcases i with _ | i; · decide +kernel)
  omega

end AsIf.Sincos
