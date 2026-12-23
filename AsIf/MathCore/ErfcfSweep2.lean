import AsIf.MathCore.ErfcfRuns

namespace AsIf.Erfc
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem head_part_m107_0 : headPart true 107 0 = true := by decide +kernel
theorem head_part_m108_0 : headPart true 108 0 = true := by decide +kernel
theorem head_part_m109_0 : headPart true 109 0 = true := by decide +kernel
theorem head_part_m110_0 : headPart true 110 0 = true := by decide +kernel
theorem head_part_m111_0 : headPart true 111 0 = true := by decide +kernel
theorem head_part_m112_0 : headPart true 112 0 = true := by decide +kernel

end AsIf.Erfc
