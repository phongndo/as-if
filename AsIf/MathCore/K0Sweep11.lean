import AsIf.MathCore.K0Runs

namespace AsIf.K0
open MathCore EFT.Lane BesselK
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem cell_clear430_s_0 : slice false (kapFar false 430) 0 430 ((cellPieces 430).take 10) = true := by decide +kernel
theorem cell_clear430_s_1 : slice false (kapFar false 430) 0 430 (((cellPieces 430).drop 10).take 11) = true := by decide +kernel
theorem cell_clear430_s_2 : slice false (kapFar false 430) 0 430 (((cellPieces 430).drop 21).take 1) = true := by decide +kernel
theorem cell_clear431_s_0 : slice false (kapFar false 431) 0 431 ((cellPieces 431).take 8) = true := by decide +kernel
theorem cell_clear431_s_1 : slice false (kapFar false 431) 0 431 (((cellPieces 431).drop 8).take 7) = true := by decide +kernel
theorem cell_clear431_s_2 : slice false (kapFar false 431) 0 431 (((cellPieces 431).drop 15).take 1) = true := by decide +kernel
theorem cell_clear432_s_0 : slice false (kapFar false 432) 0 432 ((cellPieces 432).take 5) = true := by decide +kernel
theorem cell_clear432_s_1 : slice false (kapFar false 432) 0 432 (((cellPieces 432).drop 5).take 6) = true := by decide +kernel
theorem cell_clear432_s_2 : slice false (kapFar false 432) 0 432 (((cellPieces 432).drop 11).take 3) = true := by decide +kernel
theorem cell_clear433_s_0 : slice false (kapFar false 433) 0 433 ((cellPieces 433).take 7) = true := by decide +kernel
theorem cell_clear433_s_1 : slice false (kapFar false 433) 0 433 (((cellPieces 433).drop 7).take 7) = true := by decide +kernel
theorem cell_clear433_s_2 : slice false (kapFar false 433) 0 433 (((cellPieces 433).drop 14).take 2) = true := by decide +kernel
theorem cell_clear434_s_0 : slice false (kapFar false 434) 0 434 ((cellPieces 434).take 5) = true := by decide +kernel
theorem cell_clear434_s_1 : slice false (kapFar false 434) 0 434 (((cellPieces 434).drop 5).take 5) = true := by decide +kernel
theorem cell_clear434_s_2 : slice false (kapFar false 434) 0 434 (((cellPieces 434).drop 10).take 2) = true := by decide +kernel
theorem cell_clear435_s_0 : slice false (kapFar false 435) 0 435 ((cellPieces 435).take 7) = true := by decide +kernel
theorem cell_clear435_s_1 : slice false (kapFar false 435) 0 435 (((cellPieces 435).drop 7).take 8) = true := by decide +kernel
theorem cell_clear435_s_2 : slice false (kapFar false 435) 0 435 (((cellPieces 435).drop 15).take 1) = true := by decide +kernel
theorem cell_clear436_s_0 : slice false (kapFar false 436) 0 436 ((cellPieces 436).take 7) = true := by decide +kernel
theorem cell_clear436_s_1 : slice false (kapFar false 436) 0 436 (((cellPieces 436).drop 7).take 6) = true := by decide +kernel
theorem cell_clear436_s_2 : slice false (kapFar false 436) 0 436 (((cellPieces 436).drop 13).take 1) = true := by decide +kernel
theorem cell_clear437_s_0 : slice false (kapFar false 437) 0 437 ((cellPieces 437).take 6) = true := by decide +kernel
theorem cell_clear437_s_1 : slice false (kapFar false 437) 0 437 (((cellPieces 437).drop 6).take 8) = true := by decide +kernel
theorem cell_clear437_s_2 : slice false (kapFar false 437) 0 437 (((cellPieces 437).drop 14).take 2) = true := by decide +kernel
theorem cell_clear438_s_0 : slice false (kapFar false 438) 0 438 ((cellPieces 438).take 6) = true := by decide +kernel
theorem cell_clear438_s_1 : slice false (kapFar false 438) 0 438 (((cellPieces 438).drop 6).take 5) = true := by decide +kernel
theorem cell_clear438_s_2 : slice false (kapFar false 438) 0 438 (((cellPieces 438).drop 11).take 3) = true := by decide +kernel
theorem cell_clear439_s_0 : slice false (kapFar false 439) 0 439 ((cellPieces 439).take 6) = true := by decide +kernel
theorem cell_clear439_s_1 : slice false (kapFar false 439) 0 439 (((cellPieces 439).drop 6).take 8) = true := by decide +kernel
theorem cell_clear439_s_2 : slice false (kapFar false 439) 0 439 (((cellPieces 439).drop 14).take 2) = true := by decide +kernel
theorem cell_clear440_s_0 : slice false (kapFar false 440) 0 440 ((cellPieces 440).take 6) = true := by decide +kernel
theorem cell_clear440_s_1 : slice false (kapFar false 440) 0 440 (((cellPieces 440).drop 6).take 5) = true := by decide +kernel
theorem cell_clear440_s_2 : slice false (kapFar false 440) 0 440 (((cellPieces 440).drop 11).take 2) = true := by decide +kernel
theorem cell_clear441_s_0 : slice false (kapFar false 441) 0 441 ((cellPieces 441).take 6) = true := by decide +kernel
theorem cell_clear441_s_1 : slice false (kapFar false 441) 0 441 (((cellPieces 441).drop 6).take 5) = true := by decide +kernel

end AsIf.K0
