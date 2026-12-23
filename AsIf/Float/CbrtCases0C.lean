import AsIf.Float.CbrtNear

/-! Parts 4 to 5 of the significands for exponent residue 0. See `CbrtCases`. -/

namespace AsIf.CbrtUnit

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gaps0_4 : gaps 0 4 88577583847528487068440831 near0 = true := by
  decide +kernel
theorem errors0_4 : errors 0 4 = true := by decide +kernel
theorem points0_4 : points 0 4 near0 = true := by decide +kernel

theorem gaps0_5 : gaps 0 5 90971964815789058863181619 near0 = true := by
  decide +kernel
theorem errors0_5 : errors 0 5 = true := by decide +kernel
theorem points0_5 : points 0 5 near0 = true := by decide +kernel

end AsIf.CbrtUnit
