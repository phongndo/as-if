import AsIf.MathCore.I0eRuns

namespace AsIf.I0e
open BesselI
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem small_part107_1 : smallRuns 0 107 (((smallPieces 107).drop 3).take 3) hardWords (nearF (binS 107)) = true := by decide +kernel
theorem small_part107_2 : smallRuns 0 107 (((smallPieces 107).drop 6).take 2) hardWords (nearF (binS 107)) = true := by decide +kernel
theorem small_part108_0 : smallRuns 0 108 ((smallPieces 108).take 3) hardWords (nearF (binS 108)) = true := by decide +kernel
theorem small_part108_1 : smallRuns 0 108 (((smallPieces 108).drop 3).take 3) hardWords (nearF (binS 108)) = true := by decide +kernel
theorem small_part108_2 : smallRuns 0 108 (((smallPieces 108).drop 6).take 2) hardWords (nearF (binS 108)) = true := by decide +kernel
theorem small_part109_0 : smallRuns 0 109 ((smallPieces 109).take 3) hardWords (nearF (binS 109)) = true := by decide +kernel
theorem small_part109_1 : smallRuns 0 109 (((smallPieces 109).drop 3).take 3) hardWords (nearF (binS 109)) = true := by decide +kernel
theorem small_part109_2 : smallRuns 0 109 (((smallPieces 109).drop 6).take 2) hardWords (nearF (binS 109)) = true := by decide +kernel

end AsIf.I0e
