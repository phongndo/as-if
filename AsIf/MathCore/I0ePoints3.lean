import AsIf.MathCore.I0eRuns

namespace AsIf.I0e
open BesselI
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem small_part105_0 : smallRuns 0 105 ((smallPieces 105).take 3) hardWords (nearF (binS 105)) = true := by decide +kernel
theorem small_part105_1 : smallRuns 0 105 (((smallPieces 105).drop 3).take 3) hardWords (nearF (binS 105)) = true := by decide +kernel
theorem small_part105_2 : smallRuns 0 105 (((smallPieces 105).drop 6).take 2) hardWords (nearF (binS 105)) = true := by decide +kernel
theorem small_part106_0 : smallRuns 0 106 ((smallPieces 106).take 3) hardWords (nearF (binS 106)) = true := by decide +kernel
theorem small_part106_1 : smallRuns 0 106 (((smallPieces 106).drop 3).take 3) hardWords (nearF (binS 106)) = true := by decide +kernel
theorem small_part106_2 : smallRuns 0 106 (((smallPieces 106).drop 6).take 2) hardWords (nearF (binS 106)) = true := by decide +kernel
theorem small_part107_0 : smallRuns 0 107 ((smallPieces 107).take 3) hardWords (nearF (binS 107)) = true := by decide +kernel

end AsIf.I0e
