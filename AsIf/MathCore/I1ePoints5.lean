import AsIf.MathCore.I1eRuns

namespace AsIf.I1e
open BesselI
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem small_part116_0 : smallRuns 1 116 ((smallPieces 116).take 6) hardWords (nearF (binS 116)) = true := by decide +kernel
theorem small_part116_1 : smallRuns 1 116 (((smallPieces 116).drop 6).take 3) hardWords (nearF (binS 116)) = true := by decide +kernel
theorem small_part117_0 : smallRuns 1 117 ((smallPieces 117).take 7) hardWords (nearF (binS 117)) = true := by decide +kernel
theorem small_part117_1 : smallRuns 1 117 (((smallPieces 117).drop 7).take 2) hardWords (nearF (binS 117)) = true := by decide +kernel
theorem small_part118_0 : smallRuns 1 118 ((smallPieces 118).take 6) hardWords (nearF (binS 118)) = true := by decide +kernel
theorem small_part118_1 : smallRuns 1 118 (((smallPieces 118).drop 6).take 3) hardWords (nearF (binS 118)) = true := by decide +kernel
theorem small_part119_0 : smallRuns 1 119 ((smallPieces 119).take 6) hardWords (nearF (binS 119)) = true := by decide +kernel
theorem small_part119_1 : smallRuns 1 119 (((smallPieces 119).drop 6).take 3) hardWords (nearF (binS 119)) = true := by decide +kernel

end AsIf.I1e
