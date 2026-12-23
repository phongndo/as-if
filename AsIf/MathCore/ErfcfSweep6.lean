import AsIf.MathCore.ErfcfRuns

namespace AsIf.Erfc
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem head_part_m123_0 : headPart true 123 0 = true := by decide +kernel
theorem head_part_m123_1 : headPart true 123 1 = true := by decide +kernel
theorem head_part_m124_0 : headPart true 124 0 = true := by decide +kernel
theorem head_part_m124_1 : headPart true 124 1 = true := by decide +kernel
theorem head_part_m124_2 : headPart true 124 2 = true := by decide +kernel

end AsIf.Erfc
