import AsIf.MathCore.ErfcfRuns

namespace AsIf.Erfc
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem head_part_p101_0 : headPart false 101 0 = true := by decide +kernel
theorem head_part_p102_0 : headPart false 102 0 = true := by decide +kernel
theorem head_part_p103_0 : headPart false 103 0 = true := by decide +kernel
theorem head_part_p104_0 : headPart false 104 0 = true := by decide +kernel
theorem head_part_p105_0 : headPart false 105 0 = true := by decide +kernel
theorem head_part_p106_0 : headPart false 106 0 = true := by decide +kernel

end AsIf.Erfc
