import AsIf.MathCore.ErfcfRuns

namespace AsIf.Erfc
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem seg_part_p0_4 : segPart false 0 4 = true := by decide +kernel
theorem seg_part_p0_5 : segPart false 0 5 = true := by decide +kernel
theorem seg_part_p0_6 : segPart false 0 6 = true := by decide +kernel
theorem seg_part_p0_7 : segPart false 0 7 = true := by decide +kernel

end AsIf.Erfc
