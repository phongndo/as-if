import AsIf.MathCore.ErfcfRuns

namespace AsIf.Erfc
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem head_part_p125_0 : headPart false 125 0 = true := by decide +kernel
theorem head_part_p125_1 : headPart false 125 1 = true := by decide +kernel
theorem head_part_p125_2 : headPart false 125 2 = true := by decide +kernel
theorem head_part_p125_3 : headPart false 125 3 = true := by decide +kernel
theorem head_part_p125_4 : headPart false 125 4 = true := by decide +kernel
theorem head_part_p125_5 : headPart false 125 5 = true := by decide +kernel

end AsIf.Erfc
