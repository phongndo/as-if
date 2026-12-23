import AsIf.MathCore.K0Runs

namespace AsIf.K0
open MathCore EFT.Lane BesselK
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem cell_run382_s_1 : runs false 0 382 hardWords.contains nearF (((cellPieces 382).drop 2).take 2) = true := by decide +kernel
theorem cell_run383_s_0 : runs false 0 383 hardWords.contains nearF ((cellPieces 383).take 4) = true := by decide +kernel
theorem cell_run384_s_0 : runs false 0 384 hardWords.contains nearF ((cellPieces 384).take 4) = true := by decide +kernel
theorem cell_run385_s_0 : runs false 0 385 hardWords.contains nearF ((cellPieces 385).take 4) = true := by decide +kernel
theorem cell_run386_s_0 : runs false 0 386 hardWords.contains nearF ((cellPieces 386).take 7) = true := by decide +kernel
theorem cell_run386_s_1 : runs false 0 386 hardWords.contains nearF (((cellPieces 386).drop 7).take 1) = true := by decide +kernel
theorem cell_run387_s_0 : runs false 0 387 hardWords.contains nearF ((cellPieces 387).take 3) = true := by decide +kernel
theorem cell_run387_s_1 : runs false 0 387 hardWords.contains nearF (((cellPieces 387).drop 3).take 1) = true := by decide +kernel
theorem cell_run388_s_0 : runs false 0 388 hardWords.contains nearF ((cellPieces 388).take 4) = true := by decide +kernel
theorem cell_run389_s_0 : runs false 0 389 hardWords.contains nearF ((cellPieces 389).take 4) = true := by decide +kernel
theorem cell_run390_s_0 : runs false 0 390 hardWords.contains nearF ((cellPieces 390).take 3) = true := by decide +kernel
theorem cell_run391_s_0 : runs false 0 391 hardWords.contains nearF ((cellPieces 391).take 1) = true := by decide +kernel
theorem cell_run391_s_1 : runs false 0 391 hardWords.contains nearF (((cellPieces 391).drop 1).take 1) = true := by decide +kernel
theorem cell_run391_s_2 : runs false 0 391 hardWords.contains nearF (((cellPieces 391).drop 2).take 1) = true := by decide +kernel
theorem cell_run391_s_3 : runs false 0 391 hardWords.contains nearF (((cellPieces 391).drop 3).take 1) = true := by decide +kernel
theorem cell_run392_s_0 : runs false 0 392 hardWords.contains nearF ((cellPieces 392).take 4) = true := by decide +kernel
theorem cell_run392_s_1 : runs false 0 392 hardWords.contains nearF (((cellPieces 392).drop 4).take 4) = true := by decide +kernel
theorem cell_run393_s_0 : runs false 0 393 hardWords.contains nearF ((cellPieces 393).take 4) = true := by decide +kernel
theorem cell_run393_s_1 : runs false 0 393 hardWords.contains nearF (((cellPieces 393).drop 4).take 4) = true := by decide +kernel
theorem cell_run394_s_0 : runs false 0 394 hardWords.contains nearF ((cellPieces 394).take 1) = true := by decide +kernel
theorem cell_run394_s_1 : runs false 0 394 hardWords.contains nearF (((cellPieces 394).drop 1).take 3) = true := by decide +kernel
theorem cell_run395_s_0 : runs false 0 395 hardWords.contains nearF ((cellPieces 395).take 5) = true := by decide +kernel
theorem cell_run395_s_1 : runs false 0 395 hardWords.contains nearF (((cellPieces 395).drop 5).take 3) = true := by decide +kernel
theorem cell_run396_s_0 : runs false 0 396 hardWords.contains nearF ((cellPieces 396).take 2) = true := by decide +kernel
theorem cell_run396_s_1 : runs false 0 396 hardWords.contains nearF (((cellPieces 396).drop 2).take 2) = true := by decide +kernel
theorem cell_run397_s_0 : runs false 0 397 hardWords.contains nearF ((cellPieces 397).take 4) = true := by decide +kernel
theorem cell_run398_s_0 : runs false 0 398 hardWords.contains nearF ((cellPieces 398).take 3) = true := by decide +kernel
theorem cell_run398_s_1 : runs false 0 398 hardWords.contains nearF (((cellPieces 398).drop 3).take 1) = true := by decide +kernel
theorem cell_run398_s_2 : runs false 0 398 hardWords.contains nearF (((cellPieces 398).drop 4).take 1) = true := by decide +kernel

end AsIf.K0
