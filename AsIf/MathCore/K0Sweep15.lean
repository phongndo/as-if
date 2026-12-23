import AsIf.MathCore.K0Runs

namespace AsIf.K0
open MathCore EFT.Lane BesselK
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem cell_clear485_s_0 : slice false (kapFar false 485) 0 485 ((cellPieces 485).take 15) = true := by decide +kernel
theorem cell_clear485_s_1 : slice false (kapFar false 485) 0 485 (((cellPieces 485).drop 15).take 1) = true := by decide +kernel
theorem cell_clear486_s_0 : slice false (kapFar false 486) 0 486 ((cellPieces 486).take 11) = true := by decide +kernel
theorem cell_clear486_s_1 : slice false (kapFar false 486) 0 486 (((cellPieces 486).drop 11).take 1) = true := by decide +kernel
theorem cell_clear487_s_0 : slice false (kapFar false 487) 0 487 ((cellPieces 487).take 11) = true := by decide +kernel
theorem cell_clear487_s_1 : slice false (kapFar false 487) 0 487 (((cellPieces 487).drop 11).take 1) = true := by decide +kernel
theorem cell_clear488_s_0 : slice false (kapFar false 488) 0 488 ((cellPieces 488).take 10) = true := by decide +kernel
theorem cell_clear488_s_1 : slice false (kapFar false 488) 0 488 (((cellPieces 488).drop 10).take 1) = true := by decide +kernel
theorem cell_clear489_s_0 : slice false (kapFar false 489) 0 489 ((cellPieces 489).take 11) = true := by decide +kernel
theorem cell_clear489_s_1 : slice false (kapFar false 489) 0 489 (((cellPieces 489).drop 11).take 1) = true := by decide +kernel
theorem cell_clear490_s_0 : slice false (kapFar false 490) 0 490 ((cellPieces 490).take 11) = true := by decide +kernel
theorem cell_clear490_s_1 : slice false (kapFar false 490) 0 490 (((cellPieces 490).drop 11).take 1) = true := by decide +kernel
theorem cell_clear491_s_0 : slice false (kapFar false 491) 0 491 ((cellPieces 491).take 12) = true := by decide +kernel
theorem cell_clear491_s_1 : slice false (kapFar false 491) 0 491 (((cellPieces 491).drop 12).take 1) = true := by decide +kernel
theorem cell_clear492_s_0 : slice false (kapFar false 492) 0 492 ((cellPieces 492).take 11) = true := by decide +kernel
theorem cell_clear492_s_1 : slice false (kapFar false 492) 0 492 (((cellPieces 492).drop 11).take 1) = true := by decide +kernel
theorem cell_clear493_s_0 : slice false (kapFar false 493) 0 493 ((cellPieces 493).take 12) = true := by decide +kernel
theorem cell_clear493_s_1 : slice false (kapFar false 493) 0 493 (((cellPieces 493).drop 12).take 1) = true := by decide +kernel
theorem cell_clear494_s_0 : slice false (kapFar false 494) 0 494 ((cellPieces 494).take 11) = true := by decide +kernel
theorem cell_clear494_s_1 : slice false (kapFar false 494) 0 494 (((cellPieces 494).drop 11).take 1) = true := by decide +kernel
theorem cell_clear495_s_0 : slice false (kapFar false 495) 0 495 ((cellPieces 495).take 11) = true := by decide +kernel
theorem cell_clear495_s_1 : slice false (kapFar false 495) 0 495 (((cellPieces 495).drop 11).take 1) = true := by decide +kernel
theorem cell_clear496_s_0 : slice false (kapFar false 496) 0 496 ((cellPieces 496).take 15) = true := by decide +kernel
theorem cell_clear496_s_1 : slice false (kapFar false 496) 0 496 (((cellPieces 496).drop 15).take 1) = true := by decide +kernel
theorem cell_clear497_s_0 : slice false (kapFar false 497) 0 497 ((cellPieces 497).take 11) = true := by decide +kernel
theorem cell_clear497_s_1 : slice false (kapFar false 497) 0 497 (((cellPieces 497).drop 11).take 1) = true := by decide +kernel
theorem cell_clear498_s_0 : slice false (kapFar false 498) 0 498 ((cellPieces 498).take 11) = true := by decide +kernel
theorem cell_clear498_s_1 : slice false (kapFar false 498) 0 498 (((cellPieces 498).drop 11).take 1) = true := by decide +kernel
theorem cell_clear499_s_0 : slice false (kapFar false 499) 0 499 ((cellPieces 499).take 12) = true := by decide +kernel
theorem cell_clear499_s_1 : slice false (kapFar false 499) 0 499 (((cellPieces 499).drop 12).take 1) = true := by decide +kernel
theorem cell_clear500_s_0 : slice false (kapFar false 500) 0 500 ((cellPieces 500).take 11) = true := by decide +kernel
theorem cell_clear500_s_1 : slice false (kapFar false 500) 0 500 (((cellPieces 500).drop 11).take 1) = true := by decide +kernel

end AsIf.K0
