import AsIf.MathCore.ErfcfRuns

namespace AsIf.Erfc
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem tail_runs0 : tailRuns 0 = true := by decide +kernel
theorem tail_runs1 : tailRuns 1 = true := by decide +kernel
theorem tail_runs2 : tailRuns 2 = true := by decide +kernel
theorem tail_runs3 : tailRuns 3 = true := by decide +kernel
theorem tail_runs4 : tailRuns 4 = true := by decide +kernel
theorem tail_runs5 : tailRuns 5 = true := by decide +kernel
theorem tail_runs6 : tailRuns 6 = true := by decide +kernel
theorem tail_runs7 : tailRuns 7 = true := by decide +kernel
theorem tail_runs8 : tailRuns 8 = true := by decide +kernel
theorem tail_runs9 : tailRuns 9 = true := by decide +kernel
theorem tail_runs10 : tailRuns 10 = true := by decide +kernel
theorem tail_runs11 : tailRuns 11 = true := by decide +kernel
theorem tail_runs12 : tailRuns 12 = true := by decide +kernel
theorem tail_runs13 : tailRuns 13 = true := by decide +kernel
theorem tail_runs14 : tailRuns 14 = true := by decide +kernel
theorem tail_runs15 : tailRuns 15 = true := by decide +kernel

end AsIf.Erfc
