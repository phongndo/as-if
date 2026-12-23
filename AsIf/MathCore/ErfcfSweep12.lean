import AsIf.MathCore.ErfcfRuns

namespace AsIf.Erfc
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem head_part_p121_0 : headPart false 121 0 = true := by decide +kernel
theorem head_part_p121_1 : headPart false 121 1 = true := by decide +kernel
theorem head_part_p122_0 : headPart false 122 0 = true := by decide +kernel
theorem head_part_p122_1 : headPart false 122 1 = true := by decide +kernel

end AsIf.Erfc
