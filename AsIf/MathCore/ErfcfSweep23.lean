import AsIf.MathCore.ErfcfRuns

namespace AsIf.Erfc
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem seg_part_p0_8 : segPart false 0 8 = true := by decide +kernel
theorem seg_part_p1_0 : segPart false 1 0 = true := by decide +kernel
theorem seg_part_p1_1 : segPart false 1 1 = true := by decide +kernel
theorem seg_part_p1_2 : segPart false 1 2 = true := by decide +kernel

end AsIf.Erfc
