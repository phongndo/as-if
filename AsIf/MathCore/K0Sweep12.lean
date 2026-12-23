import AsIf.MathCore.K0Runs

namespace AsIf.K0
open MathCore EFT.Lane BesselK
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem cell_clear441_s_2 : slice false (kapFar false 441) 0 441 (((cellPieces 441).drop 11).take 1) = true := by decide +kernel
theorem cell_clear442_s_0 : slice false (kapFar false 442) 0 442 ((cellPieces 442).take 6) = true := by decide +kernel
theorem cell_clear442_s_1 : slice false (kapFar false 442) 0 442 (((cellPieces 442).drop 6).take 5) = true := by decide +kernel
theorem cell_clear442_s_2 : slice false (kapFar false 442) 0 442 (((cellPieces 442).drop 11).take 2) = true := by decide +kernel
theorem cell_clear443_s_0 : slice false (kapFar false 443) 0 443 ((cellPieces 443).take 5) = true := by decide +kernel
theorem cell_clear443_s_1 : slice false (kapFar false 443) 0 443 (((cellPieces 443).drop 5).take 5) = true := by decide +kernel
theorem cell_clear443_s_2 : slice false (kapFar false 443) 0 443 (((cellPieces 443).drop 10).take 2) = true := by decide +kernel
theorem cell_clear444_s_0 : slice false (kapFar false 444) 0 444 ((cellPieces 444).take 5) = true := by decide +kernel
theorem cell_clear444_s_1 : slice false (kapFar false 444) 0 444 (((cellPieces 444).drop 5).take 6) = true := by decide +kernel
theorem cell_clear444_s_2 : slice false (kapFar false 444) 0 444 (((cellPieces 444).drop 11).take 1) = true := by decide +kernel
theorem cell_clear445_s_0 : slice false (kapFar false 445) 0 445 ((cellPieces 445).take 6) = true := by decide +kernel
theorem cell_clear445_s_1 : slice false (kapFar false 445) 0 445 (((cellPieces 445).drop 6).take 6) = true := by decide +kernel
theorem cell_clear445_s_2 : slice false (kapFar false 445) 0 445 (((cellPieces 445).drop 12).take 1) = true := by decide +kernel
theorem cell_clear446_s_0 : slice false (kapFar false 446) 0 446 ((cellPieces 446).take 9) = true := by decide +kernel
theorem cell_clear446_s_1 : slice false (kapFar false 446) 0 446 (((cellPieces 446).drop 9).take 6) = true := by decide +kernel
theorem cell_clear446_s_2 : slice false (kapFar false 446) 0 446 (((cellPieces 446).drop 15).take 1) = true := by decide +kernel
theorem cell_clear447_s_0 : slice false (kapFar false 447) 0 447 ((cellPieces 447).take 5) = true := by decide +kernel
theorem cell_clear447_s_1 : slice false (kapFar false 447) 0 447 (((cellPieces 447).drop 5).take 6) = true := by decide +kernel
theorem cell_clear447_s_2 : slice false (kapFar false 447) 0 447 (((cellPieces 447).drop 11).take 2) = true := by decide +kernel
theorem cell_clear448_s_0 : slice false (kapFar false 448) 0 448 ((cellPieces 448).take 12) = true := by decide +kernel
theorem cell_clear448_s_1 : slice false (kapFar false 448) 0 448 (((cellPieces 448).drop 12).take 4) = true := by decide +kernel
theorem cell_clear449_s_0 : slice false (kapFar false 449) 0 449 ((cellPieces 449).take 9) = true := by decide +kernel
theorem cell_clear449_s_1 : slice false (kapFar false 449) 0 449 (((cellPieces 449).drop 9).take 3) = true := by decide +kernel
theorem cell_clear450_s_0 : slice false (kapFar false 450) 0 450 ((cellPieces 450).take 12) = true := by decide +kernel
theorem cell_clear450_s_1 : slice false (kapFar false 450) 0 450 (((cellPieces 450).drop 12).take 4) = true := by decide +kernel
theorem cell_clear451_s_0 : slice false (kapFar false 451) 0 451 ((cellPieces 451).take 9) = true := by decide +kernel
theorem cell_clear451_s_1 : slice false (kapFar false 451) 0 451 (((cellPieces 451).drop 9).take 3) = true := by decide +kernel
theorem cell_clear452_s_0 : slice false (kapFar false 452) 0 452 ((cellPieces 452).take 11) = true := by decide +kernel
theorem cell_clear452_s_1 : slice false (kapFar false 452) 0 452 (((cellPieces 452).drop 11).take 5) = true := by decide +kernel
theorem cell_clear453_s_0 : slice false (kapFar false 453) 0 453 ((cellPieces 453).take 10) = true := by decide +kernel
theorem cell_clear453_s_1 : slice false (kapFar false 453) 0 453 (((cellPieces 453).drop 10).take 4) = true := by decide +kernel
theorem cell_clear454_s_0 : slice false (kapFar false 454) 0 454 ((cellPieces 454).take 10) = true := by decide +kernel

end AsIf.K0
