import AsIf.MathCore.K0Runs

namespace AsIf.K0
open MathCore EFT.Lane BesselK
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem cell_run457_s_0 : runs false 0 457 hardWords.contains (farF 0) ((cellPieces 457).take 12) = true := by decide +kernel
theorem cell_run458_s_0 : runs false 0 458 hardWords.contains (farF 0) ((cellPieces 458).take 13) = true := by decide +kernel
theorem cell_run459_s_0 : runs false 0 459 hardWords.contains (farF 0) ((cellPieces 459).take 12) = true := by decide +kernel
theorem cell_run460_s_0 : runs false 0 460 hardWords.contains (farF 0) ((cellPieces 460).take 7) = true := by decide +kernel
theorem cell_run460_s_1 : runs false 0 460 hardWords.contains (farF 0) (((cellPieces 460).drop 7).take 6) = true := by decide +kernel
theorem cell_run461_s_0 : runs false 0 461 hardWords.contains (farF 0) ((cellPieces 461).take 16) = true := by decide +kernel
theorem cell_run462_s_0 : runs false 0 462 hardWords.contains (farF 0) ((cellPieces 462).take 12) = true := by decide +kernel
theorem cell_run463_s_0 : runs false 0 463 hardWords.contains (farF 0) ((cellPieces 463).take 16) = true := by decide +kernel
theorem cell_run464_s_0 : runs false 0 464 hardWords.contains (farF 0) ((cellPieces 464).take 12) = true := by decide +kernel
theorem cell_run465_s_0 : runs false 0 465 hardWords.contains (farF 0) ((cellPieces 465).take 14) = true := by decide +kernel
theorem cell_run465_s_1 : runs false 0 465 hardWords.contains (farF 0) (((cellPieces 465).drop 14).take 2) = true := by decide +kernel
theorem cell_run466_s_0 : runs false 0 466 hardWords.contains (farF 0) ((cellPieces 466).take 13) = true := by decide +kernel
theorem cell_run467_s_0 : runs false 0 467 hardWords.contains (farF 0) ((cellPieces 467).take 12) = true := by decide +kernel
theorem cell_run468_s_0 : runs false 0 468 hardWords.contains (farF 0) ((cellPieces 468).take 13) = true := by decide +kernel
theorem cell_run469_s_0 : runs false 0 469 hardWords.contains (farF 0) ((cellPieces 469).take 12) = true := by decide +kernel
theorem cell_run470_s_0 : runs false 0 470 hardWords.contains (farF 0) ((cellPieces 470).take 12) = true := by decide +kernel
theorem cell_run471_s_0 : runs false 0 471 hardWords.contains (farF 0) ((cellPieces 471).take 13) = true := by decide +kernel
theorem cell_run472_s_0 : runs false 0 472 hardWords.contains (farF 0) ((cellPieces 472).take 16) = true := by decide +kernel
theorem cell_run473_s_0 : runs false 0 473 hardWords.contains (farF 0) ((cellPieces 473).take 10) = true := by decide +kernel
theorem cell_run473_s_1 : runs false 0 473 hardWords.contains (farF 0) (((cellPieces 473).drop 10).take 4) = true := by decide +kernel
theorem cell_run474_s_0 : runs false 0 474 hardWords.contains (farF 0) ((cellPieces 474).take 16) = true := by decide +kernel
theorem cell_run475_s_0 : runs false 0 475 hardWords.contains (farF 0) ((cellPieces 475).take 12) = true := by decide +kernel

end AsIf.K0
