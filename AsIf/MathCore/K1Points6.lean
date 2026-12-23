import AsIf.MathCore.K1Runs

namespace AsIf.K1
open MathCore EFT.Lane BesselK
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem cell_run446_s_0 : runs false 1 446 hardWords.contains (farF 1) ((cellPieces 446).take 16) = true := by decide +kernel
theorem cell_run447_s_0 : runs false 1 447 hardWords.contains (farF 1) ((cellPieces 447).take 22) = true := by decide +kernel
theorem cell_run448_s_0 : runs false 1 448 hardWords.contains (farF 1) ((cellPieces 448).take 16) = true := by decide +kernel
theorem cell_run449_s_0 : runs false 1 449 hardWords.contains (farF 1) ((cellPieces 449).take 12) = true := by decide +kernel
theorem cell_run450_s_0 : runs false 1 450 hardWords.contains (farF 1) ((cellPieces 450).take 16) = true := by decide +kernel
theorem cell_run451_s_0 : runs false 1 451 hardWords.contains (farF 1) ((cellPieces 451).take 12) = true := by decide +kernel
theorem cell_run452_s_0 : runs false 1 452 hardWords.contains (farF 1) ((cellPieces 452).take 11) = true := by decide +kernel
theorem cell_run452_s_1 : runs false 1 452 hardWords.contains (farF 1) (((cellPieces 452).drop 11).take 5) = true := by decide +kernel
theorem cell_run453_s_0 : runs false 1 453 hardWords.contains (farF 1) ((cellPieces 453).take 13) = true := by decide +kernel
theorem cell_run454_s_0 : runs false 1 454 hardWords.contains (farF 1) ((cellPieces 454).take 16) = true := by decide +kernel
theorem cell_run455_s_0 : runs false 1 455 hardWords.contains (farF 1) ((cellPieces 455).take 13) = true := by decide +kernel
theorem cell_run456_s_0 : runs false 1 456 hardWords.contains (farF 1) ((cellPieces 456).take 12) = true := by decide +kernel
theorem cell_run457_s_0 : runs false 1 457 hardWords.contains (farF 1) ((cellPieces 457).take 12) = true := by decide +kernel
theorem cell_run458_s_0 : runs false 1 458 hardWords.contains (farF 1) ((cellPieces 458).take 13) = true := by decide +kernel
theorem cell_run459_s_0 : runs false 1 459 hardWords.contains (farF 1) ((cellPieces 459).take 12) = true := by decide +kernel
theorem cell_run460_s_0 : runs false 1 460 hardWords.contains (farF 1) ((cellPieces 460).take 13) = true := by decide +kernel
theorem cell_run461_s_0 : runs false 1 461 hardWords.contains (farF 1) ((cellPieces 461).take 16) = true := by decide +kernel
theorem cell_run462_s_0 : runs false 1 462 hardWords.contains (farF 1) ((cellPieces 462).take 12) = true := by decide +kernel
theorem cell_run463_s_0 : runs false 1 463 hardWords.contains (farF 1) ((cellPieces 463).take 16) = true := by decide +kernel
theorem cell_run464_s_0 : runs false 1 464 hardWords.contains (farF 1) ((cellPieces 464).take 12) = true := by decide +kernel
theorem cell_run465_s_0 : runs false 1 465 hardWords.contains (farF 1) ((cellPieces 465).take 16) = true := by decide +kernel

end AsIf.K1
