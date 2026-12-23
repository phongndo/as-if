import AsIf.MathCore.ErfcfRuns

namespace AsIf.Erfc
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem head_part_p107_0 : headPart false 107 0 = true := by decide +kernel
theorem head_part_p108_0 : headPart false 108 0 = true := by decide +kernel
theorem head_part_p109_0 : headPart false 109 0 = true := by decide +kernel
theorem head_part_p110_0 : headPart false 110 0 = true := by decide +kernel
theorem head_part_p111_0 : headPart false 111 0 = true := by decide +kernel
theorem head_part_p112_0 : headPart false 112 0 = true := by decide +kernel

end AsIf.Erfc
