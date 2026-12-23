import AsIf.MathCore.I0eRuns

namespace AsIf.I0e
open BesselI
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem small_part127_1 : smallRuns 0 127 (((smallPieces 127).drop 3).take 4) hardWords (nearF (binS 127)) = true := by decide +kernel
theorem small_part127_2 : smallRuns 0 127 (((smallPieces 127).drop 7).take 1) hardWords (nearF (binS 127)) = true := by decide +kernel
theorem small_part128_0 : smallRuns 0 128 ((smallPieces 128).take 4) hardWords (nearF (binS 128)) = true := by decide +kernel
theorem small_part128_1 : smallRuns 0 128 (((smallPieces 128).drop 4).take 1) hardWords (nearF (binS 128)) = true := by decide +kernel
theorem small_part128_2 : smallRuns 0 128 (((smallPieces 128).drop 5).take 1) hardWords (nearF (binS 128)) = true := by decide +kernel
theorem small_part128_3 : smallRuns 0 128 (((smallPieces 128).drop 6).take 1) hardWords (nearF (binS 128)) = true := by decide +kernel
theorem small_part128_4 : smallRuns 0 128 (((smallPieces 128).drop 7).take 1) hardWords (nearF (binS 128)) = true := by decide +kernel
theorem small_part128_5 : smallRuns 0 128 (((smallPieces 128).drop 8).take 1) hardWords (nearF (binS 128)) = true := by decide +kernel
theorem small_part129_0 : smallRuns 0 129 ((smallPieces 129).take 1) hardWords (nearF (binS 129)) = true := by decide +kernel
theorem small_part129_1 : smallRuns 0 129 (((smallPieces 129).drop 1).take 1) hardWords (nearF (binS 129)) = true := by decide +kernel
theorem small_part129_2 : smallRuns 0 129 (((smallPieces 129).drop 2).take 1) hardWords (nearF (binS 129)) = true := by decide +kernel
theorem small_part129_3 : smallRuns 0 129 (((smallPieces 129).drop 3).take 1) hardWords (nearF (binS 129)) = true := by decide +kernel

end AsIf.I0e
