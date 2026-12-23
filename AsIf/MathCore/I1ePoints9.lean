import AsIf.MathCore.I1eRuns

namespace AsIf.I1e
open BesselI
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem small_part128_2 : smallRuns 1 128 (((smallPieces 128).drop 3).take 1) hardWords (nearF (binS 128)) = true := by decide +kernel
theorem small_part128_3 : smallRuns 1 128 (((smallPieces 128).drop 4).take 1) hardWords (nearF (binS 128)) = true := by decide +kernel
theorem small_part128_4 : smallRuns 1 128 (((smallPieces 128).drop 5).take 1) hardWords (nearF (binS 128)) = true := by decide +kernel
theorem small_part128_5 : smallRuns 1 128 (((smallPieces 128).drop 6).take 1) hardWords (nearF (binS 128)) = true := by decide +kernel
theorem small_part128_6 : smallRuns 1 128 (((smallPieces 128).drop 7).take 1) hardWords (nearF (binS 128)) = true := by decide +kernel
theorem small_part129_0 : smallRuns 1 129 ((smallPieces 129).take 1) hardWords (nearF (binS 129)) = true := by decide +kernel
theorem small_part129_1 : smallRuns 1 129 (((smallPieces 129).drop 1).take 2) hardWords (nearF (binS 129)) = true := by decide +kernel
theorem small_part129_2 : smallRuns 1 129 (((smallPieces 129).drop 3).take 1) hardWords (nearF (binS 129)) = true := by decide +kernel

end AsIf.I1e
