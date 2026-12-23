import AsIf.Float.CbrtNear

/-! Parts 2 to 3 of the significands for exponent residue 2. See `CbrtCases`. -/

namespace AsIf.CbrtUnit

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gaps2_2 : gaps 2 2 132320205370876623578596471 near2 = true := by
  decide +kernel
theorem errors2_2 : errors 2 2 = true := by decide +kernel
theorem points2_2 : points 2 2 near2 = true := by decide +kernel

theorem gaps2_3 : gaps 2 3 136589900639328171064040324 near2 = true := by
  decide +kernel
theorem errors2_3 : errors 2 3 = true := by decide +kernel
theorem points2_3 : points 2 3 near2 = true := by decide +kernel

end AsIf.CbrtUnit
