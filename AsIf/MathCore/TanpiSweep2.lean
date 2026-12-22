import AsIf.MathCore.TanpiGrid

/-! The kernel sweeps the tangent and the cotangent: tiles 29 to 70. -/

namespace AsIf.Tanpi

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem sweep2 (i : Nat) (h : i < 42) : (tile (29+i)).far = true := by
  iterate 42 (rcases i with _ | i; · decide +kernel)
  omega

end AsIf.Tanpi
