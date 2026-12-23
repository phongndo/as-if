import AsIf.MathCore.ErfcfRuns

namespace AsIf.Erfc
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem seg_part_m2_0 : segPart true 2 0 = true := by decide +kernel
theorem seg_part_m2_1 : segPart true 2 1 = true := by decide +kernel
theorem seg_part_m2_2 : segPart true 2 2 = true := by decide +kernel
theorem seg_part_m2_3 : segPart true 2 3 = true := by decide +kernel

end AsIf.Erfc
