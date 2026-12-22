import AsIf.MathCore.SincosGrid

/-! The kernel sweeps the sine polynomial: runs 0 to 12. -/

namespace AsIf.Sincos

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem sweep1 (i : Nat) (h : i < 13) : (nth (0+i)).clear = true := by
  iterate 13 (rcases i with _ | i; · decide +kernel)
  omega

end AsIf.Sincos
