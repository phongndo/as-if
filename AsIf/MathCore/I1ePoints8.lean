import AsIf.MathCore.I1eRuns

namespace AsIf.I1e
open BesselI
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem small_part126_1 : smallRuns 1 126 (((smallPieces 126).drop 4).take 3) hardWords (nearF (binS 126)) = true := by decide +kernel
theorem small_part126_2 : smallRuns 1 126 (((smallPieces 126).drop 7).take 1) hardWords (nearF (binS 126)) = true := by decide +kernel
theorem small_part127_0 : smallRuns 1 127 ((smallPieces 127).take 2) hardWords (nearF (binS 127)) = true := by decide +kernel
theorem small_part127_1 : smallRuns 1 127 (((smallPieces 127).drop 2).take 2) hardWords (nearF (binS 127)) = true := by decide +kernel
theorem small_part127_2 : smallRuns 1 127 (((smallPieces 127).drop 4).take 2) hardWords (nearF (binS 127)) = true := by decide +kernel
theorem small_part127_3 : smallRuns 1 127 (((smallPieces 127).drop 6).take 2) hardWords (nearF (binS 127)) = true := by decide +kernel
theorem small_part128_0 : smallRuns 1 128 ((smallPieces 128).take 2) hardWords (nearF (binS 128)) = true := by decide +kernel
theorem small_part128_1 : smallRuns 1 128 (((smallPieces 128).drop 2).take 1) hardWords (nearF (binS 128)) = true := by decide +kernel

end AsIf.I1e
