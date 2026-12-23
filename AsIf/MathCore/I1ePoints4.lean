import AsIf.MathCore.I1eRuns

namespace AsIf.I1e
open BesselI
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem small_part112_0 : smallRuns 1 112 ((smallPieces 112).take 6) hardWords (nearF (binS 112)) = true := by decide +kernel
theorem small_part112_1 : smallRuns 1 112 (((smallPieces 112).drop 6).take 3) hardWords (nearF (binS 112)) = true := by decide +kernel
theorem small_part113_0 : smallRuns 1 113 ((smallPieces 113).take 6) hardWords (nearF (binS 113)) = true := by decide +kernel
theorem small_part113_1 : smallRuns 1 113 (((smallPieces 113).drop 6).take 3) hardWords (nearF (binS 113)) = true := by decide +kernel
theorem small_part114_0 : smallRuns 1 114 ((smallPieces 114).take 7) hardWords (nearF (binS 114)) = true := by decide +kernel
theorem small_part114_1 : smallRuns 1 114 (((smallPieces 114).drop 7).take 2) hardWords (nearF (binS 114)) = true := by decide +kernel
theorem small_part115_0 : smallRuns 1 115 ((smallPieces 115).take 6) hardWords (nearF (binS 115)) = true := by decide +kernel
theorem small_part115_1 : smallRuns 1 115 (((smallPieces 115).drop 6).take 3) hardWords (nearF (binS 115)) = true := by decide +kernel

end AsIf.I1e
