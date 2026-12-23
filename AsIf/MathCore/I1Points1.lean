import AsIf.MathCore.I1Runs

namespace AsIf.I1
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem near_run115_0 : nearRun 115 ((nearPieces 115).take 4) = true := by decide +kernel
theorem near_run116_0 : nearRun 116 ((nearPieces 116).take 4) = true := by decide +kernel
theorem near_run116_1 : nearRun 116 (((nearPieces 116).drop 4).take 1) = true := by decide +kernel
theorem near_run116_2 : nearRun 116 (((nearPieces 116).drop 5).take 8) = true := by decide +kernel
theorem near_run117_0 : nearRun 117 ((nearPieces 117).take 3) = true := by decide +kernel
theorem near_run117_1 : nearRun 117 (((nearPieces 117).drop 3).take 2) = true := by decide +kernel
theorem near_run118_0 : nearRun 118 ((nearPieces 118).take 3) = true := by decide +kernel
theorem near_run118_1 : nearRun 118 (((nearPieces 118).drop 3).take 2) = true := by decide +kernel
theorem near_run119_0 : nearRun 119 ((nearPieces 119).take 3) = true := by decide +kernel
theorem near_run119_1 : nearRun 119 (((nearPieces 119).drop 3).take 2) = true := by decide +kernel
theorem near_run120_0 : nearRun 120 ((nearPieces 120).take 3) = true := by decide +kernel
theorem near_run120_1 : nearRun 120 (((nearPieces 120).drop 3).take 2) = true := by decide +kernel
theorem near_run121_0 : nearRun 121 ((nearPieces 121).take 3) = true := by decide +kernel
theorem near_run121_1 : nearRun 121 (((nearPieces 121).drop 3).take 2) = true := by decide +kernel
theorem near_run122_0 : nearRun 122 ((nearPieces 122).take 3) = true := by decide +kernel

end AsIf.I1
