import AsIf.MathCore.TanpiGrid

/-! The kernel sweeps the tangent and the cotangent: tiles 104 to 126. -/

namespace AsIf.Tanpi

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem sweep5 (i : Nat) (h : i < 23) : (tile (104+i)).far = true := by
  iterate 23 (rcases i with _ | i; · decide +kernel)
  omega

end AsIf.Tanpi
