import AsIf.MathCore.I0eRuns

namespace AsIf.I0e
open BesselI
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem small_part130_0 : smallRuns 0 130 ((smallPieces 130).take 2) hardWords (nearF (binS 130)) = true := by decide +kernel
theorem small_part130_1 : smallRuns 0 130 (((smallPieces 130).drop 2).take 1) hardWords (nearF (binS 130)) = true := by decide +kernel
theorem small_part130_2 : smallRuns 0 130 (((smallPieces 130).drop 3).take 1) hardWords (nearF (binS 130)) = true := by decide +kernel
theorem wide_part0 : wideRuns 0 0 (widePieces 0) hardWords = true := by decide +kernel
theorem wide_part1 : wideRuns 0 1 (widePieces 1) hardWords = true := by decide +kernel
theorem wide_part2 : wideRuns 0 2 (widePieces 2) hardWords = true := by decide +kernel
theorem wide_part3 : wideRuns 0 3 (widePieces 3) hardWords = true := by decide +kernel
theorem wide_part4 : wideRuns 0 4 (widePieces 4) hardWords = true := by decide +kernel
theorem wide_part5 : wideRuns 0 5 (widePieces 5) hardWords = true := by decide +kernel
theorem wide_part6 : wideRuns 0 6 (widePieces 6) hardWords = true := by decide +kernel
theorem wide_part7 : wideRuns 0 7 (widePieces 7) hardWords = true := by decide +kernel
theorem wide_part8 : wideRuns 0 8 (widePieces 8) hardWords = true := by decide +kernel
theorem wide_part9 : wideRuns 0 9 (widePieces 9) hardWords = true := by decide +kernel
theorem wide_part10 : wideRuns 0 10 (widePieces 10) hardWords = true := by decide +kernel
theorem wide_part11 : wideRuns 0 11 (widePieces 11) hardWords = true := by decide +kernel
theorem wide_part12 : wideRuns 0 12 (widePieces 12) hardWords = true := by decide +kernel
theorem wide_part13 : wideRuns 0 13 (widePieces 13) hardWords = true := by decide +kernel
theorem wide_part14 : wideRuns 0 14 (widePieces 14) hardWords = true := by decide +kernel
theorem wide_part15 : wideRuns 0 15 (widePieces 15) hardWords = true := by decide +kernel
theorem wide_part16 : wideRuns 0 16 (widePieces 16) hardWords = true := by decide +kernel
theorem wide_part17 : wideRuns 0 17 (widePieces 17) hardWords = true := by decide +kernel
theorem wide_part18 : wideRuns 0 18 (widePieces 18) hardWords = true := by decide +kernel
theorem wide_part19 : wideRuns 0 19 (widePieces 19) hardWords = true := by decide +kernel
theorem wide_part20 : wideRuns 0 20 (widePieces 20) hardWords = true := by decide +kernel

end AsIf.I0e
