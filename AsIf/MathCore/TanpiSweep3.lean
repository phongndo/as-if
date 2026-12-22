import AsIf.MathCore.TanpiGrid

/-! The kernel sweeps the tangent and the cotangent: tiles 71 to 85. -/

namespace AsIf.Tanpi

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem sweep3 (i : Nat) (h : i < 15) : (tile (71+i)).far = true := by
  iterate 15 (rcases i with _ | i; · decide +kernel)
  omega

end AsIf.Tanpi
