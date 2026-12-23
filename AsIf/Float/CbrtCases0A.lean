import AsIf.Float.CbrtNear

/-! Parts 0 to 1 of the significands for exponent residue 0. See `CbrtCases`. -/

namespace AsIf.CbrtUnit

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gaps0_0 : gaps 0 0 77383843383541508185470244 near0 = true := by
  decide +kernel
theorem errors0_0 : errors 0 0 = true := by decide +kernel
theorem points0_0 : points 0 0 near0 = true := by decide +kernel

theorem gaps0_1 : gaps 0 1 80480985593937197291328582 near0 = true := by
  decide +kernel
theorem errors0_1 : errors 0 1 = true := by decide +kernel
theorem points0_1 : points 0 1 near0 = true := by decide +kernel

end AsIf.CbrtUnit
