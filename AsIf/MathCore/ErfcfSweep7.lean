import AsIf.MathCore.ErfcfRuns

namespace AsIf.Erfc
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem head_part_m125_0 : headPart true 125 0 = true := by decide +kernel
theorem head_part_m125_1 : headPart true 125 1 = true := by decide +kernel
theorem head_part_m125_2 : headPart true 125 2 = true := by decide +kernel

end AsIf.Erfc
