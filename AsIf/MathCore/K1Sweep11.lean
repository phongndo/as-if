import AsIf.MathCore.K1Runs

namespace AsIf.K1
open MathCore EFT.Lane BesselK
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem cell_clear472_s_0 : slice false (kapFar false 472) 1 472 ((cellPieces 472).take 13) = true := by decide +kernel
theorem cell_clear472_s_1 : slice false (kapFar false 472) 1 472 (((cellPieces 472).drop 13).take 3) = true := by decide +kernel
theorem cell_clear473_s_0 : slice false (kapFar false 473) 1 473 ((cellPieces 473).take 9) = true := by decide +kernel
theorem cell_clear473_s_1 : slice false (kapFar false 473) 1 473 (((cellPieces 473).drop 9).take 5) = true := by decide +kernel
theorem cell_clear474_s_0 : slice false (kapFar false 474) 1 474 ((cellPieces 474).take 12) = true := by decide +kernel
theorem cell_clear474_s_1 : slice false (kapFar false 474) 1 474 (((cellPieces 474).drop 12).take 4) = true := by decide +kernel
theorem cell_clear475_s_0 : slice false (kapFar false 475) 1 475 ((cellPieces 475).take 9) = true := by decide +kernel
theorem cell_clear475_s_1 : slice false (kapFar false 475) 1 475 (((cellPieces 475).drop 9).take 3) = true := by decide +kernel
theorem cell_clear476_s_0 : slice false (kapFar false 476) 1 476 ((cellPieces 476).take 11) = true := by decide +kernel
theorem cell_clear476_s_1 : slice false (kapFar false 476) 1 476 (((cellPieces 476).drop 11).take 5) = true := by decide +kernel
theorem cell_clear477_s_0 : slice false (kapFar false 477) 1 477 ((cellPieces 477).take 10) = true := by decide +kernel
theorem cell_clear477_s_1 : slice false (kapFar false 477) 1 477 (((cellPieces 477).drop 10).take 3) = true := by decide +kernel
theorem cell_clear478_s_0 : slice false (kapFar false 478) 1 478 ((cellPieces 478).take 9) = true := by decide +kernel
theorem cell_clear478_s_1 : slice false (kapFar false 478) 1 478 (((cellPieces 478).drop 9).take 7) = true := by decide +kernel
theorem cell_clear479_s_0 : slice false (kapFar false 479) 1 479 ((cellPieces 479).take 9) = true := by decide +kernel
theorem cell_clear479_s_1 : slice false (kapFar false 479) 1 479 (((cellPieces 479).drop 9).take 3) = true := by decide +kernel
theorem cell_clear480_s_0 : slice false (kapFar false 480) 1 480 ((cellPieces 480).take 12) = true := by decide +kernel
theorem cell_clear480_s_1 : slice false (kapFar false 480) 1 480 (((cellPieces 480).drop 12).take 1) = true := by decide +kernel
theorem cell_clear481_s_0 : slice false (kapFar false 481) 1 481 ((cellPieces 481).take 11) = true := by decide +kernel
theorem cell_clear481_s_1 : slice false (kapFar false 481) 1 481 (((cellPieces 481).drop 11).take 1) = true := by decide +kernel
theorem cell_clear482_s_0 : slice false (kapFar false 482) 1 482 ((cellPieces 482).take 12) = true := by decide +kernel
theorem cell_clear482_s_1 : slice false (kapFar false 482) 1 482 (((cellPieces 482).drop 12).take 1) = true := by decide +kernel
theorem cell_clear483_s_0 : slice false (kapFar false 483) 1 483 ((cellPieces 483).take 11) = true := by decide +kernel
theorem cell_clear483_s_1 : slice false (kapFar false 483) 1 483 (((cellPieces 483).drop 11).take 1) = true := by decide +kernel
theorem cell_clear484_s_0 : slice false (kapFar false 484) 1 484 ((cellPieces 484).take 11) = true := by decide +kernel
theorem cell_clear484_s_1 : slice false (kapFar false 484) 1 484 (((cellPieces 484).drop 11).take 1) = true := by decide +kernel
theorem cell_clear485_s_0 : slice false (kapFar false 485) 1 485 ((cellPieces 485).take 15) = true := by decide +kernel
theorem cell_clear485_s_1 : slice false (kapFar false 485) 1 485 (((cellPieces 485).drop 15).take 1) = true := by decide +kernel

end AsIf.K1
