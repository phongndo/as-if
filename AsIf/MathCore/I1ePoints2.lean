import AsIf.MathCore.I1eRuns

namespace AsIf.I1e
open BesselI
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem small_part104_1 : smallRuns 1 104 (((smallPieces 104).drop 5).take 4) hardWords (nearF (binS 104)) = true := by decide +kernel
theorem small_part105_0 : smallRuns 1 105 ((smallPieces 105).take 6) hardWords (nearF (binS 105)) = true := by decide +kernel
theorem small_part105_1 : smallRuns 1 105 (((smallPieces 105).drop 6).take 3) hardWords (nearF (binS 105)) = true := by decide +kernel
theorem small_part106_0 : smallRuns 1 106 ((smallPieces 106).take 6) hardWords (nearF (binS 106)) = true := by decide +kernel
theorem small_part106_1 : smallRuns 1 106 (((smallPieces 106).drop 6).take 3) hardWords (nearF (binS 106)) = true := by decide +kernel
theorem small_part107_0 : smallRuns 1 107 ((smallPieces 107).take 6) hardWords (nearF (binS 107)) = true := by decide +kernel
theorem small_part107_1 : smallRuns 1 107 (((smallPieces 107).drop 6).take 3) hardWords (nearF (binS 107)) = true := by decide +kernel

end AsIf.I1e
