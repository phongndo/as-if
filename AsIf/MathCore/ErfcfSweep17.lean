import AsIf.MathCore.ErfcfRuns

namespace AsIf.Erfc
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem seg_part_m1_0 : segPart true 1 0 = true := by decide +kernel
theorem seg_part_m1_1 : segPart true 1 1 = true := by decide +kernel
theorem seg_part_m1_2 : segPart true 1 2 = true := by decide +kernel
theorem seg_part_m1_3 : segPart true 1 3 = true := by decide +kernel

end AsIf.Erfc
