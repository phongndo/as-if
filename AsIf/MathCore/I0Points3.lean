import AsIf.MathCore.I0Runs

namespace AsIf.I0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem near_run127_0 : nearRun 127 ((nearPieces 127).take 2) = true := by decide +kernel
theorem near_run127_1 : nearRun 127 (((nearPieces 127).drop 2).take 3) = true := by decide +kernel
theorem near_run128_0 : nearRun 128 ((nearPieces 128).take 10) = true := by decide +kernel
theorem near_run129_0 : nearRun 129 ((nearPieces 129).take 11) = true := by decide +kernel
theorem near_run130_0 : nearRun 130 ((nearPieces 130).take 12) = true := by decide +kernel
theorem cell_run8_0 : cellRun 8 ((cellPieces 8).take 21) = true := by decide +kernel
theorem cell_run9_0 : cellRun 9 ((cellPieces 9).take 24) = true := by decide +kernel
theorem cell_run10_0 : cellRun 10 ((cellPieces 10).take 24) = true := by decide +kernel
theorem cell_run11_0 : cellRun 11 ((cellPieces 11).take 20) = true := by decide +kernel
theorem cell_run12_0 : cellRun 12 ((cellPieces 12).take 16) = true := by decide +kernel
theorem cell_run13_0 : cellRun 13 ((cellPieces 13).take 24) = true := by decide +kernel
theorem cell_run14_0 : cellRun 14 ((cellPieces 14).take 21) = true := by decide +kernel
theorem cell_run15_0 : cellRun 15 ((cellPieces 15).take 16) = true := by decide +kernel
theorem cell_run16_0 : cellRun 16 ((cellPieces 16).take 22) = true := by decide +kernel
theorem cell_run17_0 : cellRun 17 ((cellPieces 17).take 16) = true := by decide +kernel

end AsIf.I0
