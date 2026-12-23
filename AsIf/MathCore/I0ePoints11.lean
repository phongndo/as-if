import AsIf.MathCore.I0eRuns

namespace AsIf.I0e
open BesselI
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem small_part125_0 : smallRuns 0 125 ((smallPieces 125).take 3) hardWords (nearF (binS 125)) = true := by decide +kernel
theorem small_part125_1 : smallRuns 0 125 (((smallPieces 125).drop 3).take 3) hardWords (nearF (binS 125)) = true := by decide +kernel
theorem small_part125_2 : smallRuns 0 125 (((smallPieces 125).drop 6).take 2) hardWords (nearF (binS 125)) = true := by decide +kernel
theorem small_part126_0 : smallRuns 0 126 ((smallPieces 126).take 4) hardWords (nearF (binS 126)) = true := by decide +kernel
theorem small_part126_1 : smallRuns 0 126 (((smallPieces 126).drop 4).take 4) hardWords (nearF (binS 126)) = true := by decide +kernel
theorem small_part126_2 : smallRuns 0 126 (((smallPieces 126).drop 8).take 1) hardWords (nearF (binS 126)) = true := by decide +kernel
theorem small_part127_0 : smallRuns 0 127 ((smallPieces 127).take 3) hardWords (nearF (binS 127)) = true := by decide +kernel

end AsIf.I0e
