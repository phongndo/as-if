import AsIf.MathCore.Exp2Points

/-! The kernel sweeps the 63 cells away from 0, and the subnormal results. -/

namespace AsIf.Exp2

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem cells_clear (i : Nat) (h : i < 63) : allClear (part cells 2 i) = true := by
  iterate 63 (rcases i with _ | i; · decide +kernel)
  omega

theorem cells_points (i : Nat) (h : i < 18) : pointsOk (part cells 7 i) = true := by
  iterate 18 (rcases i with _ | i; · decide +kernel)
  omega

theorem low_clear (i : Nat) (h : i < 8) : lowClear i = true := by
  iterate 8 (rcases i with _ | i; · decide +kernel)
  omega

end AsIf.Exp2
