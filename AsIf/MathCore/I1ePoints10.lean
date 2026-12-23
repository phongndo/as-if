import AsIf.MathCore.I1eRuns

namespace AsIf.I1e
open BesselI
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem small_part130_0 : smallRuns 1 130 ((smallPieces 130).take 1) hardWords (nearF (binS 130)) = true := by decide +kernel
theorem small_part130_1 : smallRuns 1 130 (((smallPieces 130).drop 1).take 1) hardWords (nearF (binS 130)) = true := by decide +kernel
theorem small_part130_2 : smallRuns 1 130 (((smallPieces 130).drop 2).take 1) hardWords (nearF (binS 130)) = true := by decide +kernel
theorem small_part130_3 : smallRuns 1 130 (((smallPieces 130).drop 3).take 1) hardWords (nearF (binS 130)) = true := by decide +kernel
theorem wide_part0 : wideRuns 1 0 (widePieces 0) hardWords = true := by decide +kernel
theorem wide_part1 : wideRuns 1 1 (widePieces 1) hardWords = true := by decide +kernel
theorem wide_part2 : wideRuns 1 2 (widePieces 2) hardWords = true := by decide +kernel
theorem wide_part3 : wideRuns 1 3 (widePieces 3) hardWords = true := by decide +kernel
theorem wide_part4 : wideRuns 1 4 (widePieces 4) hardWords = true := by decide +kernel
theorem wide_part5 : wideRuns 1 5 (widePieces 5) hardWords = true := by decide +kernel
theorem wide_part6 : wideRuns 1 6 (widePieces 6) hardWords = true := by decide +kernel
theorem wide_part7 : wideRuns 1 7 (widePieces 7) hardWords = true := by decide +kernel
theorem wide_part8 : wideRuns 1 8 (widePieces 8) hardWords = true := by decide +kernel
theorem wide_part9 : wideRuns 1 9 (widePieces 9) hardWords = true := by decide +kernel
theorem wide_part10 : wideRuns 1 10 (widePieces 10) hardWords = true := by decide +kernel
theorem wide_part11 : wideRuns 1 11 (widePieces 11) hardWords = true := by decide +kernel
theorem wide_part12 : wideRuns 1 12 (widePieces 12) hardWords = true := by decide +kernel
theorem wide_part13 : wideRuns 1 13 (widePieces 13) hardWords = true := by decide +kernel
theorem wide_part14 : wideRuns 1 14 (widePieces 14) hardWords = true := by decide +kernel
theorem wide_part15 : wideRuns 1 15 (widePieces 15) hardWords = true := by decide +kernel
theorem wide_part16 : wideRuns 1 16 (widePieces 16) hardWords = true := by decide +kernel
theorem wide_part17 : wideRuns 1 17 (widePieces 17) hardWords = true := by decide +kernel
theorem wide_part18 : wideRuns 1 18 (widePieces 18) hardWords = true := by decide +kernel
theorem wide_part19 : wideRuns 1 19 (widePieces 19) hardWords = true := by decide +kernel
theorem wide_part20 : wideRuns 1 20 (widePieces 20) hardWords = true := by decide +kernel
theorem wide_part21 : wideRuns 1 21 (widePieces 21) hardWords = true := by decide +kernel
theorem wide_part22 : wideRuns 1 22 (widePieces 22) hardWords = true := by decide +kernel
theorem wide_part23 : wideRuns 1 23 (widePieces 23) hardWords = true := by decide +kernel
theorem wide_part24 : wideRuns 1 24 (widePieces 24) hardWords = true := by decide +kernel
theorem wide_part25 : wideRuns 1 25 (widePieces 25) hardWords = true := by decide +kernel
theorem wide_part26 : wideRuns 1 26 (widePieces 26) hardWords = true := by decide +kernel
theorem wide_part27 : wideRuns 1 27 (widePieces 27) hardWords = true := by decide +kernel
theorem wide_part28 : wideRuns 1 28 (widePieces 28) hardWords = true := by decide +kernel

end AsIf.I1e
