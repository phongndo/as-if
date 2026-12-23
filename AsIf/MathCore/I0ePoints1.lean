import AsIf.MathCore.I0eRuns

namespace AsIf.I0e
open BesselI
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem small_part101_0 : smallRuns 0 101 ((smallPieces 101).take 8) hardWords (nearF (binS 101)) = true := by decide +kernel
theorem small_part101_1 : smallRuns 0 101 (((smallPieces 101).drop 8).take 1) hardWords (nearF (binS 101)) = true := by decide +kernel
theorem small_part101_2 : smallRuns 0 101 (((smallPieces 101).drop 9).take 1) hardWords (nearF (binS 101)) = true := by decide +kernel
theorem small_part101_3 : smallRuns 0 101 (((smallPieces 101).drop 10).take 1) hardWords (nearF (binS 101)) = true := by decide +kernel
theorem small_part101_4 : smallRuns 0 101 (((smallPieces 101).drop 11).take 1) hardWords (nearF (binS 101)) = true := by decide +kernel
theorem small_part102_0 : smallRuns 0 102 ((smallPieces 102).take 1) hardWords (nearF (binS 102)) = true := by decide +kernel

end AsIf.I0e
