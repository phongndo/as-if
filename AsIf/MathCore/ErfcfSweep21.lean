import AsIf.MathCore.ErfcfRuns

namespace AsIf.Erfc
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem seg_part_p0_0 : segPart false 0 0 = true := by decide +kernel
theorem seg_part_p0_1 : segPart false 0 1 = true := by decide +kernel
theorem seg_part_p0_2 : segPart false 0 2 = true := by decide +kernel
theorem seg_part_p0_3 : segPart false 0 3 = true := by decide +kernel

end AsIf.Erfc
