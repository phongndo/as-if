import AsIf.MathCore.K1Runs

namespace AsIf.K1
open MathCore EFT.Lane BesselK
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem cell_clear445_s_0 : slice false (kapFar false 445) 1 445 ((cellPieces 445).take 11) = true := by decide +kernel
theorem cell_clear445_s_1 : slice false (kapFar false 445) 1 445 (((cellPieces 445).drop 11).take 9) = true := by decide +kernel
theorem cell_clear445_s_2 : slice false (kapFar false 445) 1 445 (((cellPieces 445).drop 20).take 1) = true := by decide +kernel
theorem cell_clear446_s_0 : slice false (kapFar false 446) 1 446 ((cellPieces 446).take 8) = true := by decide +kernel
theorem cell_clear446_s_1 : slice false (kapFar false 446) 1 446 (((cellPieces 446).drop 8).take 6) = true := by decide +kernel
theorem cell_clear446_s_2 : slice false (kapFar false 446) 1 446 (((cellPieces 446).drop 14).take 2) = true := by decide +kernel
theorem cell_clear447_s_0 : slice false (kapFar false 447) 1 447 ((cellPieces 447).take 11) = true := by decide +kernel
theorem cell_clear447_s_1 : slice false (kapFar false 447) 1 447 (((cellPieces 447).drop 11).take 10) = true := by decide +kernel
theorem cell_clear447_s_2 : slice false (kapFar false 447) 1 447 (((cellPieces 447).drop 21).take 1) = true := by decide +kernel
theorem cell_clear448_s_0 : slice false (kapFar false 448) 1 448 ((cellPieces 448).take 12) = true := by decide +kernel
theorem cell_clear448_s_1 : slice false (kapFar false 448) 1 448 (((cellPieces 448).drop 12).take 4) = true := by decide +kernel
theorem cell_clear449_s_0 : slice false (kapFar false 449) 1 449 ((cellPieces 449).take 9) = true := by decide +kernel
theorem cell_clear449_s_1 : slice false (kapFar false 449) 1 449 (((cellPieces 449).drop 9).take 3) = true := by decide +kernel
theorem cell_clear450_s_0 : slice false (kapFar false 450) 1 450 ((cellPieces 450).take 12) = true := by decide +kernel
theorem cell_clear450_s_1 : slice false (kapFar false 450) 1 450 (((cellPieces 450).drop 12).take 4) = true := by decide +kernel
theorem cell_clear451_s_0 : slice false (kapFar false 451) 1 451 ((cellPieces 451).take 9) = true := by decide +kernel
theorem cell_clear451_s_1 : slice false (kapFar false 451) 1 451 (((cellPieces 451).drop 9).take 3) = true := by decide +kernel
theorem cell_clear452_s_0 : slice false (kapFar false 452) 1 452 ((cellPieces 452).take 11) = true := by decide +kernel
theorem cell_clear452_s_1 : slice false (kapFar false 452) 1 452 (((cellPieces 452).drop 11).take 5) = true := by decide +kernel
theorem cell_clear453_s_0 : slice false (kapFar false 453) 1 453 ((cellPieces 453).take 10) = true := by decide +kernel
theorem cell_clear453_s_1 : slice false (kapFar false 453) 1 453 (((cellPieces 453).drop 10).take 3) = true := by decide +kernel
theorem cell_clear454_s_0 : slice false (kapFar false 454) 1 454 ((cellPieces 454).take 10) = true := by decide +kernel
theorem cell_clear454_s_1 : slice false (kapFar false 454) 1 454 (((cellPieces 454).drop 10).take 6) = true := by decide +kernel
theorem cell_clear455_s_0 : slice false (kapFar false 455) 1 455 ((cellPieces 455).take 9) = true := by decide +kernel
theorem cell_clear455_s_1 : slice false (kapFar false 455) 1 455 (((cellPieces 455).drop 9).take 4) = true := by decide +kernel
theorem cell_clear456_s_0 : slice false (kapFar false 456) 1 456 ((cellPieces 456).take 8) = true := by decide +kernel
theorem cell_clear456_s_1 : slice false (kapFar false 456) 1 456 (((cellPieces 456).drop 8).take 4) = true := by decide +kernel
theorem cell_clear457_s_0 : slice false (kapFar false 457) 1 457 ((cellPieces 457).take 9) = true := by decide +kernel

end AsIf.K1
