import AsIf.MathCore.I0Runs

namespace AsIf.I0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem near_run121_0 : nearRun 121 ((nearPieces 121).take 2) = true := by decide +kernel
theorem near_run121_1 : nearRun 121 (((nearPieces 121).drop 2).take 2) = true := by decide +kernel
theorem near_run122_0 : nearRun 122 ((nearPieces 122).take 2) = true := by decide +kernel
theorem near_run122_1 : nearRun 122 (((nearPieces 122).drop 2).take 2) = true := by decide +kernel
theorem near_run123_0 : nearRun 123 ((nearPieces 123).take 2) = true := by decide +kernel
theorem near_run123_1 : nearRun 123 (((nearPieces 123).drop 2).take 2) = true := by decide +kernel
theorem near_run124_0 : nearRun 124 ((nearPieces 124).take 2) = true := by decide +kernel
theorem near_run124_1 : nearRun 124 (((nearPieces 124).drop 2).take 2) = true := by decide +kernel
theorem near_run125_0 : nearRun 125 ((nearPieces 125).take 2) = true := by decide +kernel
theorem near_run125_1 : nearRun 125 (((nearPieces 125).drop 2).take 2) = true := by decide +kernel
theorem near_run126_0 : nearRun 126 ((nearPieces 126).take 2) = true := by decide +kernel
theorem near_run126_1 : nearRun 126 (((nearPieces 126).drop 2).take 2) = true := by decide +kernel

end AsIf.I0
