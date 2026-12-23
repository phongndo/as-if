import AsIf.MathCore.I1eRuns

namespace AsIf.I1e
open BesselI
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem small_part120_0 : smallRuns 1 120 ((smallPieces 120).take 6) hardWords (nearF (binS 120)) = true := by decide +kernel
theorem small_part120_1 : smallRuns 1 120 (((smallPieces 120).drop 6).take 3) hardWords (nearF (binS 120)) = true := by decide +kernel
theorem small_part121_0 : smallRuns 1 121 ((smallPieces 121).take 6) hardWords (nearF (binS 121)) = true := by decide +kernel
theorem small_part121_1 : smallRuns 1 121 (((smallPieces 121).drop 6).take 3) hardWords (nearF (binS 121)) = true := by decide +kernel
theorem small_part122_0 : smallRuns 1 122 ((smallPieces 122).take 6) hardWords (nearF (binS 122)) = true := by decide +kernel
theorem small_part122_1 : smallRuns 1 122 (((smallPieces 122).drop 6).take 3) hardWords (nearF (binS 122)) = true := by decide +kernel
theorem small_part123_0 : smallRuns 1 123 ((smallPieces 123).take 5) hardWords (nearF (binS 123)) = true := by decide +kernel

end AsIf.I1e
