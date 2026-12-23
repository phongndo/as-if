import AsIf.MathCore.ErfcfRuns

namespace AsIf.Erfc
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem head_runs_p101 : headRuns false 101 = true := by decide +kernel
theorem head_runs_p102 : headRuns false 102 = true := by decide +kernel
theorem head_runs_p103 : headRuns false 103 = true := by decide +kernel
theorem head_runs_p104 : headRuns false 104 = true := by decide +kernel
theorem head_runs_p105 : headRuns false 105 = true := by decide +kernel
theorem head_runs_p106 : headRuns false 106 = true := by decide +kernel
theorem head_runs_p107 : headRuns false 107 = true := by decide +kernel
theorem head_runs_p108 : headRuns false 108 = true := by decide +kernel
theorem head_runs_p109 : headRuns false 109 = true := by decide +kernel
theorem head_runs_p110 : headRuns false 110 = true := by decide +kernel
theorem head_runs_p111 : headRuns false 111 = true := by decide +kernel
theorem head_runs_p112 : headRuns false 112 = true := by decide +kernel
theorem head_runs_p113 : headRuns false 113 = true := by decide +kernel
theorem head_runs_p114 : headRuns false 114 = true := by decide +kernel
theorem head_runs_p115 : headRuns false 115 = true := by decide +kernel
theorem head_runs_p116 : headRuns false 116 = true := by decide +kernel
theorem head_runs_p117 : headRuns false 117 = true := by decide +kernel
theorem head_runs_p118 : headRuns false 118 = true := by decide +kernel
theorem head_runs_p119 : headRuns false 119 = true := by decide +kernel
theorem head_runs_p120 : headRuns false 120 = true := by decide +kernel
theorem head_runs_p121 : headRuns false 121 = true := by decide +kernel
theorem head_runs_p122 : headRuns false 122 = true := by decide +kernel
theorem head_runs_p123 : headRuns false 123 = true := by decide +kernel
theorem head_runs_p124 : headRuns false 124 = true := by decide +kernel
theorem head_runs_p125 : headRuns false 125 = true := by decide +kernel
theorem seg_runs_m0 : segRuns true 0 = true := by decide +kernel
theorem seg_runs_m1 : segRuns true 1 = true := by decide +kernel
theorem seg_runs_m2 : segRuns true 2 = true := by decide +kernel
theorem seg_runs_m3 : segRuns true 3 = true := by decide +kernel
theorem seg_runs_m4 : segRuns true 4 = true := by decide +kernel
theorem seg_runs_m5 : segRuns true 5 = true := by decide +kernel
theorem seg_runs_m6 : segRuns true 6 = true := by decide +kernel
theorem seg_runs_p0 : segRuns false 0 = true := by decide +kernel
theorem seg_runs_p1 : segRuns false 1 = true := by decide +kernel

end AsIf.Erfc
