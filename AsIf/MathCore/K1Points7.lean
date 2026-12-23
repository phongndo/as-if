import AsIf.MathCore.K1Runs

namespace AsIf.K1
open MathCore EFT.Lane BesselK
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem cell_run466_s_0 : runs false 1 466 hardWords.contains (farF 1) ((cellPieces 466).take 13) = true := by decide +kernel
theorem cell_run467_s_0 : runs false 1 467 hardWords.contains (farF 1) ((cellPieces 467).take 12) = true := by decide +kernel
theorem cell_run468_s_0 : runs false 1 468 hardWords.contains (farF 1) ((cellPieces 468).take 12) = true := by decide +kernel
theorem cell_run469_s_0 : runs false 1 469 hardWords.contains (farF 1) ((cellPieces 469).take 13) = true := by decide +kernel
theorem cell_run470_s_0 : runs false 1 470 hardWords.contains (farF 1) ((cellPieces 470).take 12) = true := by decide +kernel
theorem cell_run471_s_0 : runs false 1 471 hardWords.contains (farF 1) ((cellPieces 471).take 9) = true := by decide +kernel
theorem cell_run471_s_1 : runs false 1 471 hardWords.contains (farF 1) (((cellPieces 471).drop 9).take 4) = true := by decide +kernel
theorem cell_run472_s_0 : runs false 1 472 hardWords.contains (farF 1) ((cellPieces 472).take 16) = true := by decide +kernel
theorem cell_run473_s_0 : runs false 1 473 hardWords.contains (farF 1) ((cellPieces 473).take 14) = true := by decide +kernel
theorem cell_run474_s_0 : runs false 1 474 hardWords.contains (farF 1) ((cellPieces 474).take 16) = true := by decide +kernel
theorem cell_run475_s_0 : runs false 1 475 hardWords.contains (farF 1) ((cellPieces 475).take 12) = true := by decide +kernel
theorem cell_run476_s_0 : runs false 1 476 hardWords.contains (farF 1) ((cellPieces 476).take 16) = true := by decide +kernel
theorem cell_run477_s_0 : runs false 1 477 hardWords.contains (farF 1) ((cellPieces 477).take 13) = true := by decide +kernel
theorem cell_run478_s_0 : runs false 1 478 hardWords.contains (farF 1) ((cellPieces 478).take 16) = true := by decide +kernel
theorem cell_run479_s_0 : runs false 1 479 hardWords.contains (farF 1) ((cellPieces 479).take 12) = true := by decide +kernel
theorem cell_run480_s_0 : runs false 1 480 hardWords.contains (farF 1) ((cellPieces 480).take 13) = true := by decide +kernel
theorem cell_run481_s_0 : runs false 1 481 hardWords.contains (farF 1) ((cellPieces 481).take 12) = true := by decide +kernel
theorem cell_run482_s_0 : runs false 1 482 hardWords.contains (farF 1) ((cellPieces 482).take 13) = true := by decide +kernel
theorem cell_run483_s_0 : runs false 1 483 hardWords.contains (farF 1) ((cellPieces 483).take 10) = true := by decide +kernel
theorem cell_run483_s_1 : runs false 1 483 hardWords.contains (farF 1) (((cellPieces 483).drop 10).take 2) = true := by decide +kernel
theorem cell_run484_s_0 : runs false 1 484 hardWords.contains (farF 1) ((cellPieces 484).take 11) = true := by decide +kernel
theorem cell_run484_s_1 : runs false 1 484 hardWords.contains (farF 1) (((cellPieces 484).drop 11).take 1) = true := by decide +kernel
theorem cell_run485_s_0 : runs false 1 485 hardWords.contains (farF 1) ((cellPieces 485).take 16) = true := by decide +kernel
theorem cell_run486_s_0 : runs false 1 486 hardWords.contains (farF 1) ((cellPieces 486).take 12) = true := by decide +kernel

end AsIf.K1
