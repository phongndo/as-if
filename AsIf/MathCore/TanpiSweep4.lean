import AsIf.MathCore.TanpiGrid

/-! The kernel sweeps the tangent and the cotangent: tiles 86 to 103. -/

namespace AsIf.Tanpi

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem sweep4 (i : Nat) (h : i < 18) : (tile (86+i)).far = true := by
  iterate 18 (rcases i with _ | i; · decide +kernel)
  omega

end AsIf.Tanpi
