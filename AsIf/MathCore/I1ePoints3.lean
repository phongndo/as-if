import AsIf.MathCore.I1eRuns

namespace AsIf.I1e
open BesselI
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem small_part108_0 : smallRuns 1 108 ((smallPieces 108).take 6) hardWords (nearF (binS 108)) = true := by decide +kernel
theorem small_part108_1 : smallRuns 1 108 (((smallPieces 108).drop 6).take 3) hardWords (nearF (binS 108)) = true := by decide +kernel
theorem small_part109_0 : smallRuns 1 109 ((smallPieces 109).take 6) hardWords (nearF (binS 109)) = true := by decide +kernel
theorem small_part109_1 : smallRuns 1 109 (((smallPieces 109).drop 6).take 3) hardWords (nearF (binS 109)) = true := by decide +kernel
theorem small_part110_0 : smallRuns 1 110 ((smallPieces 110).take 6) hardWords (nearF (binS 110)) = true := by decide +kernel
theorem small_part110_1 : smallRuns 1 110 (((smallPieces 110).drop 6).take 3) hardWords (nearF (binS 110)) = true := by decide +kernel
theorem small_part111_0 : smallRuns 1 111 ((smallPieces 111).take 7) hardWords (nearF (binS 111)) = true := by decide +kernel
theorem small_part111_1 : smallRuns 1 111 (((smallPieces 111).drop 7).take 2) hardWords (nearF (binS 111)) = true := by decide +kernel

end AsIf.I1e
