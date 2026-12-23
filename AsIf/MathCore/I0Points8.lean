import AsIf.MathCore.I0Runs

namespace AsIf.I0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem cell_run83_0 : cellRun 83 ((cellPieces 83).take 16) = true := by decide +kernel
theorem cell_run84_0 : cellRun 84 ((cellPieces 84).take 13) = true := by decide +kernel
theorem cell_run85_0 : cellRun 85 ((cellPieces 85).take 12) = true := by decide +kernel
theorem cell_run86_0 : cellRun 86 ((cellPieces 86).take 12) = true := by decide +kernel
theorem cell_run87_0 : cellRun 87 ((cellPieces 87).take 13) = true := by decide +kernel
theorem cell_run88_0 : cellRun 88 ((cellPieces 88).take 16) = true := by decide +kernel
theorem cell_run89_0 : cellRun 89 ((cellPieces 89).take 12) = true := by decide +kernel
theorem cell_run90_0 : cellRun 90 ((cellPieces 90).take 16) = true := by decide +kernel
theorem cell_run91_0 : cellRun 91 ((cellPieces 91).take 10) = true := by decide +kernel

end AsIf.I0
