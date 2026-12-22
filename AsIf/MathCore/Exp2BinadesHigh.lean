import AsIf.MathCore.Exp2Points

/-! The kernel sweeps the nine smaller binades around 0. -/

namespace AsIf.Exp2

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

theorem binades_clear_high (i : Nat) (h : i < 18) : allClear (part binades 1 (18+i)) = true := by
  iterate 18 (rcases i with _ | i; · decide +kernel)
  omega

theorem binades_points_high (i : Nat) (h : i < 18) : pointsOk (part binades 1 (18+i)) = true := by
  iterate 18 (rcases i with _ | i; · decide +kernel)
  omega

end AsIf.Exp2
