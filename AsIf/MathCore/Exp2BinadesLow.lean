import AsIf.MathCore.Exp2Points

/-! The kernel sweeps the nine larger binades around 0. -/

namespace AsIf.Exp2

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem binades_clear_low : allClear (binades.take 18) = true := by decide +kernel

theorem binades_points_low : pointsOk (binades.take 18) = true := by decide +kernel

end AsIf.Exp2
