import AsIf.MathCore.I1Runs

namespace AsIf.I1
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem cell_run10_0 : cellRun 10 ((cellPieces 10).take 16) = true := by decide +kernel
theorem cell_run11_0 : cellRun 11 ((cellPieces 11).take 22) = true := by decide +kernel
theorem cell_run12_0 : cellRun 12 ((cellPieces 12).take 24) = true := by decide +kernel
theorem cell_run13_0 : cellRun 13 ((cellPieces 13).take 24) = true := by decide +kernel
theorem cell_run14_0 : cellRun 14 ((cellPieces 14).take 21) = true := by decide +kernel
theorem cell_run15_0 : cellRun 15 ((cellPieces 15).take 16) = true := by decide +kernel
theorem cell_run16_0 : cellRun 16 ((cellPieces 16).take 21) = true := by decide +kernel
theorem cell_run17_0 : cellRun 17 ((cellPieces 17).take 24) = true := by decide +kernel
theorem cell_run18_0 : cellRun 18 ((cellPieces 18).take 24) = true := by decide +kernel
theorem cell_run19_0 : cellRun 19 ((cellPieces 19).take 21) = true := by decide +kernel
theorem cell_run20_0 : cellRun 20 ((cellPieces 20).take 16) = true := by decide +kernel
theorem cell_run21_0 : cellRun 21 ((cellPieces 21).take 22) = true := by decide +kernel
theorem cell_run22_0 : cellRun 22 ((cellPieces 22).take 16) = true := by decide +kernel
theorem cell_run23_0 : cellRun 23 ((cellPieces 23).take 24) = true := by decide +kernel
theorem cell_run24_0 : cellRun 24 ((cellPieces 24).take 21) = true := by decide +kernel

end AsIf.I1
