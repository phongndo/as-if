import AsIf.MathCore.I1Runs

namespace AsIf.I1
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem near_run122_1 : nearRun 122 (((nearPieces 122).drop 3).take 2) = true := by decide +kernel
theorem near_run123_0 : nearRun 123 ((nearPieces 123).take 3) = true := by decide +kernel
theorem near_run123_1 : nearRun 123 (((nearPieces 123).drop 3).take 2) = true := by decide +kernel
theorem near_run124_0 : nearRun 124 ((nearPieces 124).take 3) = true := by decide +kernel
theorem near_run124_1 : nearRun 124 (((nearPieces 124).drop 3).take 2) = true := by decide +kernel
theorem near_run125_0 : nearRun 125 ((nearPieces 125).take 3) = true := by decide +kernel
theorem near_run125_1 : nearRun 125 (((nearPieces 125).drop 3).take 2) = true := by decide +kernel
theorem near_run126_0 : nearRun 126 ((nearPieces 126).take 3) = true := by decide +kernel
theorem near_run126_1 : nearRun 126 (((nearPieces 126).drop 3).take 2) = true := by decide +kernel
theorem near_run127_0 : nearRun 127 ((nearPieces 127).take 5) = true := by decide +kernel
theorem near_run127_1 : nearRun 127 (((nearPieces 127).drop 5).take 1) = true := by decide +kernel
theorem near_run128_0 : nearRun 128 ((nearPieces 128).take 12) = true := by decide +kernel
theorem near_run129_0 : nearRun 129 ((nearPieces 129).take 12) = true := by decide +kernel
theorem near_run130_0 : nearRun 130 ((nearPieces 130).take 13) = true := by decide +kernel
theorem cell_run8_0 : cellRun 8 ((cellPieces 8).take 21) = true := by decide +kernel
theorem cell_run9_0 : cellRun 9 ((cellPieces 9).take 20) = true := by decide +kernel

end AsIf.I1
