import AsIf.Float.CbrtNear

/-! Parts 2 to 3 of the significands for exponent residue 1. See `CbrtCases`. -/

namespace AsIf.CbrtUnit

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gaps1_2 : gaps 1 2 105022616601188875199557993 near1 = true := by
  decide +kernel
theorem errors1_2 : errors 1 2 = true := by decide +kernel
theorem points1_2 : points 1 2 near1 = true := by decide +kernel

theorem gaps1_3 : gaps 1 3 108411475981550690368175298 near1 = true := by
  decide +kernel
theorem errors1_3 : errors 1 3 = true := by decide +kernel
theorem points1_3 : points 1 3 near1 = true := by decide +kernel

end AsIf.CbrtUnit
