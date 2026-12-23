import AsIf.MathCore.I0eRuns

namespace AsIf.I0e
open BesselI
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem small_part110_0 : smallRuns 0 110 ((smallPieces 110).take 3) hardWords (nearF (binS 110)) = true := by decide +kernel
theorem small_part110_1 : smallRuns 0 110 (((smallPieces 110).drop 3).take 3) hardWords (nearF (binS 110)) = true := by decide +kernel
theorem small_part110_2 : smallRuns 0 110 (((smallPieces 110).drop 6).take 2) hardWords (nearF (binS 110)) = true := by decide +kernel
theorem small_part111_0 : smallRuns 0 111 ((smallPieces 111).take 2) hardWords (nearF (binS 111)) = true := by decide +kernel
theorem small_part111_1 : smallRuns 0 111 (((smallPieces 111).drop 2).take 2) hardWords (nearF (binS 111)) = true := by decide +kernel
theorem small_part111_2 : smallRuns 0 111 (((smallPieces 111).drop 4).take 3) hardWords (nearF (binS 111)) = true := by decide +kernel
theorem small_part111_3 : smallRuns 0 111 (((smallPieces 111).drop 7).take 1) hardWords (nearF (binS 111)) = true := by decide +kernel
theorem small_part112_0 : smallRuns 0 112 ((smallPieces 112).take 4) hardWords (nearF (binS 112)) = true := by decide +kernel

end AsIf.I0e
