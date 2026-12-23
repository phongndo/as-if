import AsIf.MathCore.I0eRuns

namespace AsIf.I0e
open BesselI
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem small_part102_1 : smallRuns 0 102 (((smallPieces 102).drop 1).take 1) hardWords (nearF (binS 102)) = true := by decide +kernel
theorem small_part102_2 : smallRuns 0 102 (((smallPieces 102).drop 2).take 8) hardWords (nearF (binS 102)) = true := by decide +kernel
theorem small_part103_0 : smallRuns 0 103 ((smallPieces 103).take 4) hardWords (nearF (binS 103)) = true := by decide +kernel
theorem small_part103_1 : smallRuns 0 103 (((smallPieces 103).drop 4).take 1) hardWords (nearF (binS 103)) = true := by decide +kernel
theorem small_part103_2 : smallRuns 0 103 (((smallPieces 103).drop 5).take 1) hardWords (nearF (binS 103)) = true := by decide +kernel
theorem small_part103_3 : smallRuns 0 103 (((smallPieces 103).drop 6).take 4) hardWords (nearF (binS 103)) = true := by decide +kernel
theorem small_part104_0 : smallRuns 0 104 ((smallPieces 104).take 2) hardWords (nearF (binS 104)) = true := by decide +kernel
theorem small_part104_1 : smallRuns 0 104 (((smallPieces 104).drop 2).take 3) hardWords (nearF (binS 104)) = true := by decide +kernel
theorem small_part104_2 : smallRuns 0 104 (((smallPieces 104).drop 5).take 1) hardWords (nearF (binS 104)) = true := by decide +kernel
theorem small_part104_3 : smallRuns 0 104 (((smallPieces 104).drop 6).take 2) hardWords (nearF (binS 104)) = true := by decide +kernel

end AsIf.I0e
