import AsIf.MathCore.ErfcfRuns

namespace AsIf.Erfc
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem seg_part_m5_0 : segPart true 5 0 = true := by decide +kernel
theorem seg_part_m5_1 : segPart true 5 1 = true := by decide +kernel
theorem seg_part_m6_0 : segPart true 6 0 = true := by decide +kernel
theorem seg_part_m6_1 : segPart true 6 1 = true := by decide +kernel

end AsIf.Erfc
