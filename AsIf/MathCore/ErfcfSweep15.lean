import AsIf.MathCore.ErfcfRuns

namespace AsIf.Erfc
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem seg_part_m0_0 : segPart true 0 0 = true := by decide +kernel
theorem seg_part_m0_1 : segPart true 0 1 = true := by decide +kernel
theorem seg_part_m0_2 : segPart true 0 2 = true := by decide +kernel
theorem seg_part_m0_3 : segPart true 0 3 = true := by decide +kernel

end AsIf.Erfc
