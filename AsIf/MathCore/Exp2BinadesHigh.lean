import AsIf.MathCore.Exp2Points

/-! The kernel sweeps the nine smaller binades around 0. -/

namespace AsIf.Exp2

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem binades_clear_high : allClear (binades.drop 18) = true := by decide +kernel

theorem binades_points_high : pointsOk (binades.drop 18) = true := by decide +kernel

end AsIf.Exp2
