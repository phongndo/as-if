import AsIf.MathCore.Exp2Points

/-! The kernel sweeps the 63 cells away from 0, and the subnormal results. -/

namespace AsIf.Exp2

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cells_clear : allClear cells = true := by decide +kernel

theorem cells_points : pointsOk cells = true := by decide +kernel

theorem low_clear : lowClear = true := by decide +kernel

end AsIf.Exp2
