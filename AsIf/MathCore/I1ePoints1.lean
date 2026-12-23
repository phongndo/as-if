import AsIf.MathCore.I1eRuns

namespace AsIf.I1e
open BesselI
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem small_part100_0 : smallRuns 1 100 ((smallPieces 100).take 9) hardWords (nearF (binS 100)) = true := by decide +kernel
theorem small_part101_0 : smallRuns 1 101 ((smallPieces 101).take 9) hardWords (nearF (binS 101)) = true := by decide +kernel
theorem small_part101_1 : smallRuns 1 101 (((smallPieces 101).drop 9).take 1) hardWords (nearF (binS 101)) = true := by decide +kernel
theorem small_part102_0 : smallRuns 1 102 ((smallPieces 102).take 5) hardWords (nearF (binS 102)) = true := by decide +kernel
theorem small_part102_1 : smallRuns 1 102 (((smallPieces 102).drop 5).take 1) hardWords (nearF (binS 102)) = true := by decide +kernel
theorem small_part102_2 : smallRuns 1 102 (((smallPieces 102).drop 6).take 1) hardWords (nearF (binS 102)) = true := by decide +kernel
theorem small_part102_3 : smallRuns 1 102 (((smallPieces 102).drop 7).take 5) hardWords (nearF (binS 102)) = true := by decide +kernel
theorem small_part103_0 : smallRuns 1 103 ((smallPieces 103).take 6) hardWords (nearF (binS 103)) = true := by decide +kernel
theorem small_part103_1 : smallRuns 1 103 (((smallPieces 103).drop 6).take 3) hardWords (nearF (binS 103)) = true := by decide +kernel
theorem small_part104_0 : smallRuns 1 104 ((smallPieces 104).take 5) hardWords (nearF (binS 104)) = true := by decide +kernel

end AsIf.I1e
