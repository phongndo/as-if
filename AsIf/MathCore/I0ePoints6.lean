import AsIf.MathCore.I0eRuns

namespace AsIf.I0e
open BesselI
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem small_part112_1 : smallRuns 0 112 (((smallPieces 112).drop 4).take 3) hardWords (nearF (binS 112)) = true := by decide +kernel
theorem small_part112_2 : smallRuns 0 112 (((smallPieces 112).drop 7).take 1) hardWords (nearF (binS 112)) = true := by decide +kernel
theorem small_part113_0 : smallRuns 0 113 ((smallPieces 113).take 3) hardWords (nearF (binS 113)) = true := by decide +kernel
theorem small_part113_1 : smallRuns 0 113 (((smallPieces 113).drop 3).take 3) hardWords (nearF (binS 113)) = true := by decide +kernel
theorem small_part113_2 : smallRuns 0 113 (((smallPieces 113).drop 6).take 2) hardWords (nearF (binS 113)) = true := by decide +kernel
theorem small_part114_0 : smallRuns 0 114 ((smallPieces 114).take 4) hardWords (nearF (binS 114)) = true := by decide +kernel
theorem small_part114_1 : smallRuns 0 114 (((smallPieces 114).drop 4).take 3) hardWords (nearF (binS 114)) = true := by decide +kernel
theorem small_part114_2 : smallRuns 0 114 (((smallPieces 114).drop 7).take 1) hardWords (nearF (binS 114)) = true := by decide +kernel

end AsIf.I0e
