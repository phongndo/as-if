import AsIf.MathCore.ErffRuns

namespace AsIf.Erf
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem head_runs102 : headRuns 102 = true := by decide +kernel
theorem head_runs103 : headRuns 103 = true := by decide +kernel
theorem head_runs104 : headRuns 104 = true := by decide +kernel
theorem head_runs105 : headRuns 105 = true := by decide +kernel
theorem head_runs106 : headRuns 106 = true := by decide +kernel
theorem head_runs107 : headRuns 107 = true := by decide +kernel
theorem head_runs108 : headRuns 108 = true := by decide +kernel
theorem head_runs109 : headRuns 109 = true := by decide +kernel
theorem head_runs110 : headRuns 110 = true := by decide +kernel
theorem head_runs111 : headRuns 111 = true := by decide +kernel
theorem head_runs112 : headRuns 112 = true := by decide +kernel
theorem head_runs113 : headRuns 113 = true := by decide +kernel

end AsIf.Erf
