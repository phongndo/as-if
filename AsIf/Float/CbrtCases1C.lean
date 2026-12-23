import AsIf.Float.CbrtNear

/-! Parts 4 to 5 of the significands for exponent residue 1. See `CbrtCases`. -/

namespace AsIf.CbrtUnit

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gaps1_4 : gaps 1 4 111600762438329250269723680 near1 = true := by
  decide +kernel
theorem errors1_4 : errors 1 4 = true := by decide +kernel
theorem points1_4 : points 1 4 near1 = true := by decide +kernel

theorem gaps1_5 : gaps 1 5 114617493421708412865419022 near1 = true := by
  decide +kernel
theorem errors1_5 : errors 1 5 = true := by decide +kernel
theorem points1_5 : points 1 5 near1 = true := by decide +kernel

end AsIf.CbrtUnit
