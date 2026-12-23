import AsIf.MathCore.ErffRuns

namespace AsIf.Erf
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem head_runs114 : headRuns 114 = true := by decide +kernel
theorem head_runs115 : headRuns 115 = true := by decide +kernel
theorem head_runs116 : headRuns 116 = true := by decide +kernel
theorem head_runs117 : headRuns 117 = true := by decide +kernel
theorem head_runs118 : headRuns 118 = true := by decide +kernel
theorem head_runs119 : headRuns 119 = true := by decide +kernel
theorem head_runs120 : headRuns 120 = true := by decide +kernel
theorem head_runs121 : headRuns 121 = true := by decide +kernel
theorem head_runs122 : headRuns 122 = true := by decide +kernel
theorem head_runs123 : headRuns 123 = true := by decide +kernel
theorem head_runs124 : headRuns 124 = true := by decide +kernel
theorem head_runs125 : headRuns 125 = true := by decide +kernel
theorem seg_runs0 : segRuns 0 = true := by decide +kernel
theorem seg_runs1 : segRuns 1 = true := by decide +kernel
theorem seg_runs2 : segRuns 2 = true := by decide +kernel
theorem seg_runs3 : segRuns 3 = true := by decide +kernel
theorem seg_runs4 : segRuns 4 = true := by decide +kernel
theorem seg_runs5 : segRuns 5 = true := by decide +kernel
theorem seg_runs6 : segRuns 6 = true := by decide +kernel

end AsIf.Erf
