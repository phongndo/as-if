import AsIf.MathCore.ErfcfRuns

namespace AsIf.Erfc
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem seg_part_m0_4 : segPart true 0 4 = true := by decide +kernel
theorem seg_part_m0_5 : segPart true 0 5 = true := by decide +kernel
theorem seg_part_m0_6 : segPart true 0 6 = true := by decide +kernel
theorem seg_part_m0_7 : segPart true 0 7 = true := by decide +kernel

end AsIf.Erfc
