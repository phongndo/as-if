import AsIf.MathCore.K1Runs

namespace AsIf.K1
open MathCore EFT.Lane BesselK
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem cell_run426_s_0 : runs false 1 426 hardWords.contains (farF 1) ((cellPieces 426).take 10) = true := by decide +kernel
theorem cell_run426_s_1 : runs false 1 426 hardWords.contains (farF 1) (((cellPieces 426).drop 10).take 4) = true := by decide +kernel
theorem cell_run427_s_0 : runs false 1 427 hardWords.contains (farF 1) ((cellPieces 427).take 16) = true := by decide +kernel
theorem cell_run428_s_0 : runs false 1 428 hardWords.contains (farF 1) ((cellPieces 428).take 24) = true := by decide +kernel
theorem cell_run429_s_0 : runs false 1 429 hardWords.contains (farF 1) ((cellPieces 429).take 16) = true := by decide +kernel
theorem cell_run430_s_0 : runs false 1 430 hardWords.contains (farF 1) ((cellPieces 430).take 22) = true := by decide +kernel
theorem cell_run430_s_1 : runs false 1 430 hardWords.contains (farF 1) (((cellPieces 430).drop 22).take 2) = true := by decide +kernel
theorem cell_run431_s_0 : runs false 1 431 hardWords.contains (farF 1) ((cellPieces 431).take 16) = true := by decide +kernel
theorem cell_run432_s_0 : runs false 1 432 hardWords.contains (farF 1) ((cellPieces 432).take 12) = true := by decide +kernel
theorem cell_run433_s_0 : runs false 1 433 hardWords.contains (farF 1) ((cellPieces 433).take 16) = true := by decide +kernel
theorem cell_run434_s_0 : runs false 1 434 hardWords.contains (farF 1) ((cellPieces 434).take 14) = true := by decide +kernel
theorem cell_run435_s_0 : runs false 1 435 hardWords.contains (farF 1) ((cellPieces 435).take 16) = true := by decide +kernel
theorem cell_run436_s_0 : runs false 1 436 hardWords.contains (farF 1) ((cellPieces 436).take 14) = true := by decide +kernel
theorem cell_run437_s_0 : runs false 1 437 hardWords.contains (farF 1) ((cellPieces 437).take 16) = true := by decide +kernel
theorem cell_run438_s_0 : runs false 1 438 hardWords.contains (farF 1) ((cellPieces 438).take 13) = true := by decide +kernel
theorem cell_run439_s_0 : runs false 1 439 hardWords.contains (farF 1) ((cellPieces 439).take 16) = true := by decide +kernel
theorem cell_run440_s_0 : runs false 1 440 hardWords.contains (farF 1) ((cellPieces 440).take 13) = true := by decide +kernel
theorem cell_run441_s_0 : runs false 1 441 hardWords.contains (farF 1) ((cellPieces 441).take 16) = true := by decide +kernel
theorem cell_run442_s_0 : runs false 1 442 hardWords.contains (farF 1) ((cellPieces 442).take 20) = true := by decide +kernel
theorem cell_run443_s_0 : runs false 1 443 hardWords.contains (farF 1) ((cellPieces 443).take 21) = true := by decide +kernel
theorem cell_run444_s_0 : runs false 1 444 hardWords.contains (farF 1) ((cellPieces 444).take 16) = true := by decide +kernel
theorem cell_run445_s_0 : runs false 1 445 hardWords.contains (farF 1) ((cellPieces 445).take 21) = true := by decide +kernel

end AsIf.K1
