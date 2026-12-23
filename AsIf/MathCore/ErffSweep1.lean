import AsIf.MathCore.ErffRuns

namespace AsIf.Erf
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem head_clear102 : headClear 102 = true := by decide +kernel
theorem head_clear103 : headClear 103 = true := by decide +kernel
theorem head_clear104 : headClear 104 = true := by decide +kernel
theorem head_clear105 : headClear 105 = true := by decide +kernel
theorem head_clear106 : headClear 106 = true := by decide +kernel
theorem head_clear107 : headClear 107 = true := by decide +kernel

end AsIf.Erf
