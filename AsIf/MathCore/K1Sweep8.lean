import AsIf.MathCore.K1Runs

namespace AsIf.K1
open MathCore EFT.Lane BesselK
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem cell_clear434_s_1 : slice false (kapFar false 434) 1 434 (((cellPieces 434).drop 7).take 6) = true := by decide +kernel
theorem cell_clear434_s_2 : slice false (kapFar false 434) 1 434 (((cellPieces 434).drop 13).take 1) = true := by decide +kernel
theorem cell_clear435_s_0 : slice false (kapFar false 435) 1 435 ((cellPieces 435).take 7) = true := by decide +kernel
theorem cell_clear435_s_1 : slice false (kapFar false 435) 1 435 (((cellPieces 435).drop 7).take 8) = true := by decide +kernel
theorem cell_clear435_s_2 : slice false (kapFar false 435) 1 435 (((cellPieces 435).drop 15).take 1) = true := by decide +kernel
theorem cell_clear436_s_0 : slice false (kapFar false 436) 1 436 ((cellPieces 436).take 7) = true := by decide +kernel
theorem cell_clear436_s_1 : slice false (kapFar false 436) 1 436 (((cellPieces 436).drop 7).take 6) = true := by decide +kernel
theorem cell_clear436_s_2 : slice false (kapFar false 436) 1 436 (((cellPieces 436).drop 13).take 1) = true := by decide +kernel
theorem cell_clear437_s_0 : slice false (kapFar false 437) 1 437 ((cellPieces 437).take 6) = true := by decide +kernel
theorem cell_clear437_s_1 : slice false (kapFar false 437) 1 437 (((cellPieces 437).drop 6).take 8) = true := by decide +kernel
theorem cell_clear437_s_2 : slice false (kapFar false 437) 1 437 (((cellPieces 437).drop 14).take 2) = true := by decide +kernel
theorem cell_clear438_s_0 : slice false (kapFar false 438) 1 438 ((cellPieces 438).take 6) = true := by decide +kernel
theorem cell_clear438_s_1 : slice false (kapFar false 438) 1 438 (((cellPieces 438).drop 6).take 5) = true := by decide +kernel
theorem cell_clear438_s_2 : slice false (kapFar false 438) 1 438 (((cellPieces 438).drop 11).take 2) = true := by decide +kernel
theorem cell_clear439_s_0 : slice false (kapFar false 439) 1 439 ((cellPieces 439).take 6) = true := by decide +kernel
theorem cell_clear439_s_1 : slice false (kapFar false 439) 1 439 (((cellPieces 439).drop 6).take 8) = true := by decide +kernel
theorem cell_clear439_s_2 : slice false (kapFar false 439) 1 439 (((cellPieces 439).drop 14).take 2) = true := by decide +kernel
theorem cell_clear440_s_0 : slice false (kapFar false 440) 1 440 ((cellPieces 440).take 6) = true := by decide +kernel
theorem cell_clear440_s_1 : slice false (kapFar false 440) 1 440 (((cellPieces 440).drop 6).take 5) = true := by decide +kernel
theorem cell_clear440_s_2 : slice false (kapFar false 440) 1 440 (((cellPieces 440).drop 11).take 2) = true := by decide +kernel
theorem cell_clear441_s_0 : slice false (kapFar false 441) 1 441 ((cellPieces 441).take 5) = true := by decide +kernel
theorem cell_clear441_s_1 : slice false (kapFar false 441) 1 441 (((cellPieces 441).drop 5).take 8) = true := by decide +kernel
theorem cell_clear441_s_2 : slice false (kapFar false 441) 1 441 (((cellPieces 441).drop 13).take 3) = true := by decide +kernel
theorem cell_clear442_s_0 : slice false (kapFar false 442) 1 442 ((cellPieces 442).take 7) = true := by decide +kernel
theorem cell_clear442_s_1 : slice false (kapFar false 442) 1 442 (((cellPieces 442).drop 7).take 11) = true := by decide +kernel
theorem cell_clear442_s_2 : slice false (kapFar false 442) 1 442 (((cellPieces 442).drop 18).take 2) = true := by decide +kernel
theorem cell_clear443_s_0 : slice false (kapFar false 443) 1 443 ((cellPieces 443).take 12) = true := by decide +kernel
theorem cell_clear443_s_1 : slice false (kapFar false 443) 1 443 (((cellPieces 443).drop 12).take 8) = true := by decide +kernel
theorem cell_clear443_s_2 : slice false (kapFar false 443) 1 443 (((cellPieces 443).drop 20).take 1) = true := by decide +kernel
theorem cell_clear444_s_0 : slice false (kapFar false 444) 1 444 ((cellPieces 444).take 9) = true := by decide +kernel
theorem cell_clear444_s_1 : slice false (kapFar false 444) 1 444 (((cellPieces 444).drop 9).take 6) = true := by decide +kernel
theorem cell_clear444_s_2 : slice false (kapFar false 444) 1 444 (((cellPieces 444).drop 15).take 1) = true := by decide +kernel

end AsIf.K1
