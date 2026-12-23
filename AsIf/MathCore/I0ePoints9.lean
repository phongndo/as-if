import AsIf.MathCore.I0eRuns

namespace AsIf.I0e
open BesselI
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem small_part120_0 : smallRuns 0 120 ((smallPieces 120).take 3) hardWords (nearF (binS 120)) = true := by decide +kernel
theorem small_part120_1 : smallRuns 0 120 (((smallPieces 120).drop 3).take 3) hardWords (nearF (binS 120)) = true := by decide +kernel
theorem small_part120_2 : smallRuns 0 120 (((smallPieces 120).drop 6).take 2) hardWords (nearF (binS 120)) = true := by decide +kernel
theorem small_part121_0 : smallRuns 0 121 ((smallPieces 121).take 2) hardWords (nearF (binS 121)) = true := by decide +kernel
theorem small_part121_1 : smallRuns 0 121 (((smallPieces 121).drop 2).take 3) hardWords (nearF (binS 121)) = true := by decide +kernel
theorem small_part121_2 : smallRuns 0 121 (((smallPieces 121).drop 5).take 3) hardWords (nearF (binS 121)) = true := by decide +kernel
theorem small_part122_0 : smallRuns 0 122 ((smallPieces 122).take 4) hardWords (nearF (binS 122)) = true := by decide +kernel

end AsIf.I0e
