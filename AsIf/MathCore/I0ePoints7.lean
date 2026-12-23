import AsIf.MathCore.I0eRuns

namespace AsIf.I0e
open BesselI
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem small_part115_0 : smallRuns 0 115 ((smallPieces 115).take 2) hardWords (nearF (binS 115)) = true := by decide +kernel
theorem small_part115_1 : smallRuns 0 115 (((smallPieces 115).drop 2).take 3) hardWords (nearF (binS 115)) = true := by decide +kernel
theorem small_part115_2 : smallRuns 0 115 (((smallPieces 115).drop 5).take 3) hardWords (nearF (binS 115)) = true := by decide +kernel
theorem small_part116_0 : smallRuns 0 116 ((smallPieces 116).take 4) hardWords (nearF (binS 116)) = true := by decide +kernel
theorem small_part116_1 : smallRuns 0 116 (((smallPieces 116).drop 4).take 2) hardWords (nearF (binS 116)) = true := by decide +kernel
theorem small_part116_2 : smallRuns 0 116 (((smallPieces 116).drop 6).take 2) hardWords (nearF (binS 116)) = true := by decide +kernel
theorem small_part117_0 : smallRuns 0 117 ((smallPieces 117).take 5) hardWords (nearF (binS 117)) = true := by decide +kernel

end AsIf.I0e
