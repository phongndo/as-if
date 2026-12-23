import AsIf.MathCore.ErfcfRuns

namespace AsIf.Erfc
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem seg_part_m3_0 : segPart true 3 0 = true := by decide +kernel
theorem seg_part_m3_1 : segPart true 3 1 = true := by decide +kernel
theorem seg_part_m4_0 : segPart true 4 0 = true := by decide +kernel
theorem seg_part_m4_1 : segPart true 4 1 = true := by decide +kernel

end AsIf.Erfc
