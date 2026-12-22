import AsIf.MathCore.TanpiGrid

/-! The kernel sweeps the tangent and the cotangent: tiles 0 to 28. -/

namespace AsIf.Tanpi

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem sweep1 (i : Nat) (h : i < 29) : (tile (0+i)).far = true := by
  iterate 29 (rcases i with _ | i; · decide +kernel)
  omega

end AsIf.Tanpi
