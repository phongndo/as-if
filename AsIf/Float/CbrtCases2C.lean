import AsIf.Float.CbrtNear

/-! Parts 4 to 5 of the significands for exponent residue 2. See `CbrtCases`. -/

namespace AsIf.CbrtUnit

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gaps2_4 : gaps 2 4 140608149780368114280835132 near2 = true := by
  decide +kernel
theorem errors2_4 : errors 2 4 = true := by decide +kernel
theorem points2_4 : points 2 4 near2 = true := by decide +kernel

theorem gaps2_5 : gaps 2 5 144408992648197581985492981 near2 = true := by
  decide +kernel
theorem errors2_5 : errors 2 5 = true := by decide +kernel
theorem points2_5 : points 2 5 near2 = true := by decide +kernel

end AsIf.CbrtUnit
