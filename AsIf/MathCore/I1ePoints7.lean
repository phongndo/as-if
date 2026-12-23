import AsIf.MathCore.I1eRuns

namespace AsIf.I1e
open BesselI
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem small_part123_1 : smallRuns 1 123 (((smallPieces 123).drop 5).take 4) hardWords (nearF (binS 123)) = true := by decide +kernel
theorem small_part124_0 : smallRuns 1 124 ((smallPieces 124).take 4) hardWords (nearF (binS 124)) = true := by decide +kernel
theorem small_part124_1 : smallRuns 1 124 (((smallPieces 124).drop 4).take 4) hardWords (nearF (binS 124)) = true := by decide +kernel
theorem small_part124_2 : smallRuns 1 124 (((smallPieces 124).drop 8).take 1) hardWords (nearF (binS 124)) = true := by decide +kernel
theorem small_part125_0 : smallRuns 1 125 ((smallPieces 125).take 2) hardWords (nearF (binS 125)) = true := by decide +kernel
theorem small_part125_1 : smallRuns 1 125 (((smallPieces 125).drop 2).take 5) hardWords (nearF (binS 125)) = true := by decide +kernel
theorem small_part125_2 : smallRuns 1 125 (((smallPieces 125).drop 7).take 2) hardWords (nearF (binS 125)) = true := by decide +kernel
theorem small_part126_0 : smallRuns 1 126 ((smallPieces 126).take 4) hardWords (nearF (binS 126)) = true := by decide +kernel

end AsIf.I1e
