import AsIf.MathCore.ErffRuns

namespace AsIf.Erf
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem head_clear120 : headClear 120 = true := by decide +kernel
theorem head_clear121 : headClear 121 = true := by decide +kernel
theorem head_clear122 : headClear 122 = true := by decide +kernel
theorem head_clear123 : headClear 123 = true := by decide +kernel
theorem head_clear124 : headClear 124 = true := by decide +kernel
theorem head_clear125 : headClear 125 = true := by decide +kernel

end AsIf.Erf
