import AsIf.MathCore.I0eRuns

namespace AsIf.I0e
open BesselI
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem wide_slice386_0 : cellLanes 138 5 14 79 (wideSlice 0 386 ((widePieces 386).take 2)) = true := by decide +kernel
theorem wide_slice387_0 : cellLanes 146 5 15 83 (wideSlice 0 387 ((widePieces 387).take 1)) = true := by decide +kernel
theorem wide_slice388_0 : cellLanes 146 5 15 83 (wideSlice 0 388 ((widePieces 388).take 1)) = true := by decide +kernel
theorem wide_slice389_0 : cellLanes 146 5 15 83 (wideSlice 0 389 ((widePieces 389).take 1)) = true := by decide +kernel
theorem wide_slice390_0 : cellLanes 146 5 15 83 (wideSlice 0 390 ((widePieces 390).take 1)) = true := by decide +kernel
theorem wide_slice391_0 : cellLanes 146 5 15 83 (wideSlice 0 391 ((widePieces 391).take 1)) = true := by decide +kernel

end AsIf.I0e
