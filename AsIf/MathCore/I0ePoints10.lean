import AsIf.MathCore.I0eRuns

namespace AsIf.I0e
open BesselI
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem small_part122_1 : smallRuns 0 122 (((smallPieces 122).drop 4).take 3) hardWords (nearF (binS 122)) = true := by decide +kernel
theorem small_part122_2 : smallRuns 0 122 (((smallPieces 122).drop 7).take 1) hardWords (nearF (binS 122)) = true := by decide +kernel
theorem small_part123_0 : smallRuns 0 123 ((smallPieces 123).take 3) hardWords (nearF (binS 123)) = true := by decide +kernel
theorem small_part123_1 : smallRuns 0 123 (((smallPieces 123).drop 3).take 2) hardWords (nearF (binS 123)) = true := by decide +kernel
theorem small_part123_2 : smallRuns 0 123 (((smallPieces 123).drop 5).take 3) hardWords (nearF (binS 123)) = true := by decide +kernel
theorem small_part124_0 : smallRuns 0 124 ((smallPieces 124).take 4) hardWords (nearF (binS 124)) = true := by decide +kernel
theorem small_part124_1 : smallRuns 0 124 (((smallPieces 124).drop 4).take 4) hardWords (nearF (binS 124)) = true := by decide +kernel

end AsIf.I0e
