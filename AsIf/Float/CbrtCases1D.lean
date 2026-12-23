import AsIf.Float.CbrtNear

/-! Parts 6 to 7 of the significands for exponent residue 1. See `CbrtCases`. -/

namespace AsIf.CbrtUnit

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gaps1_6 : gaps 1 6 117483270584465690481516413 near1 = true := by
  decide +kernel
theorem errors1_6 : errors 1 6 = true := by decide +kernel
theorem points1_6 : points 1 6 near1 = true := by decide +kernel

theorem gaps1_7 : gaps 1 7 120215668904384891203223121 near1 = true := by
  decide +kernel
theorem errors1_7 : errors 1 7 = true := by decide +kernel
theorem points1_7 : points 1 7 near1 = true := by decide +kernel

end AsIf.CbrtUnit
