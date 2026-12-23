import AsIf.MathCore.I0eRuns

namespace AsIf.I0e
open BesselI
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem small_part117_1 : smallRuns 0 117 (((smallPieces 117).drop 5).take 3) hardWords (nearF (binS 117)) = true := by decide +kernel
theorem small_part118_0 : smallRuns 0 118 ((smallPieces 118).take 2) hardWords (nearF (binS 118)) = true := by decide +kernel
theorem small_part118_1 : smallRuns 0 118 (((smallPieces 118).drop 2).take 3) hardWords (nearF (binS 118)) = true := by decide +kernel
theorem small_part118_2 : smallRuns 0 118 (((smallPieces 118).drop 5).take 3) hardWords (nearF (binS 118)) = true := by decide +kernel
theorem small_part119_0 : smallRuns 0 119 ((smallPieces 119).take 3) hardWords (nearF (binS 119)) = true := by decide +kernel
theorem small_part119_1 : smallRuns 0 119 (((smallPieces 119).drop 3).take 3) hardWords (nearF (binS 119)) = true := by decide +kernel
theorem small_part119_2 : smallRuns 0 119 (((smallPieces 119).drop 6).take 2) hardWords (nearF (binS 119)) = true := by decide +kernel

end AsIf.I0e
