import AsIf.MathCore.ErfcfRuns

namespace AsIf.Erfc
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem head_part_m101_0 : headPart true 101 0 = true := by decide +kernel
theorem head_part_m102_0 : headPart true 102 0 = true := by decide +kernel
theorem head_part_m103_0 : headPart true 103 0 = true := by decide +kernel
theorem head_part_m104_0 : headPart true 104 0 = true := by decide +kernel
theorem head_part_m105_0 : headPart true 105 0 = true := by decide +kernel
theorem head_part_m106_0 : headPart true 106 0 = true := by decide +kernel

end AsIf.Erfc
