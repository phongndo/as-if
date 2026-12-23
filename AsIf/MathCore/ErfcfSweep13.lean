import AsIf.MathCore.ErfcfRuns

namespace AsIf.Erfc
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem head_part_p123_0 : headPart false 123 0 = true := by decide +kernel
theorem head_part_p123_1 : headPart false 123 1 = true := by decide +kernel
theorem head_part_p124_0 : headPart false 124 0 = true := by decide +kernel
theorem head_part_p124_1 : headPart false 124 1 = true := by decide +kernel
theorem head_part_p124_2 : headPart false 124 2 = true := by decide +kernel

end AsIf.Erfc
