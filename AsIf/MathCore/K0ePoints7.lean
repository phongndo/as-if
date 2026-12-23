import AsIf.MathCore.K0eRuns

namespace AsIf.K0e
open MathCore EFT.Lane BesselK
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem cell_run390_s_0 : runs true 0 390 hardWords.contains nearF ((cellPieces 390).take 2) = true := by decide +kernel
theorem cell_run390_s_1 : runs true 0 390 hardWords.contains nearF (((cellPieces 390).drop 2).take 2) = true := by decide +kernel
theorem cell_run391_s_0 : runs true 0 391 hardWords.contains nearF ((cellPieces 391).take 2) = true := by decide +kernel
theorem cell_run391_s_1 : runs true 0 391 hardWords.contains nearF (((cellPieces 391).drop 2).take 1) = true := by decide +kernel
theorem cell_run391_s_2 : runs true 0 391 hardWords.contains nearF (((cellPieces 391).drop 3).take 1) = true := by decide +kernel
theorem cell_run392_s_0 : runs true 0 392 hardWords.contains nearF ((cellPieces 392).take 2) = true := by decide +kernel
theorem cell_run392_s_1 : runs true 0 392 hardWords.contains nearF (((cellPieces 392).drop 2).take 2) = true := by decide +kernel
theorem cell_run393_s_0 : runs true 0 393 hardWords.contains nearF ((cellPieces 393).take 3) = true := by decide +kernel
theorem cell_run393_s_1 : runs true 0 393 hardWords.contains nearF (((cellPieces 393).drop 3).take 1) = true := by decide +kernel
theorem cell_run394_s_0 : runs true 0 394 hardWords.contains nearF ((cellPieces 394).take 2) = true := by decide +kernel
theorem cell_run394_s_1 : runs true 0 394 hardWords.contains nearF (((cellPieces 394).drop 2).take 2) = true := by decide +kernel
theorem cell_run395_s_0 : runs true 0 395 hardWords.contains nearF ((cellPieces 395).take 2) = true := by decide +kernel
theorem cell_run395_s_1 : runs true 0 395 hardWords.contains nearF (((cellPieces 395).drop 2).take 2) = true := by decide +kernel
theorem cell_run396_s_0 : runs true 0 396 hardWords.contains nearF ((cellPieces 396).take 2) = true := by decide +kernel
theorem cell_run396_s_1 : runs true 0 396 hardWords.contains nearF (((cellPieces 396).drop 2).take 2) = true := by decide +kernel
theorem cell_run397_s_0 : runs true 0 397 hardWords.contains nearF ((cellPieces 397).take 2) = true := by decide +kernel
theorem cell_run397_s_1 : runs true 0 397 hardWords.contains nearF (((cellPieces 397).drop 2).take 1) = true := by decide +kernel
theorem cell_run397_s_2 : runs true 0 397 hardWords.contains nearF (((cellPieces 397).drop 3).take 1) = true := by decide +kernel
theorem cell_run398_s_0 : runs true 0 398 hardWords.contains nearF ((cellPieces 398).take 3) = true := by decide +kernel
theorem cell_run398_s_1 : runs true 0 398 hardWords.contains nearF (((cellPieces 398).drop 3).take 1) = true := by decide +kernel
theorem cell_run399_s_0 : runs true 0 399 hardWords.contains nearF ((cellPieces 399).take 1) = true := by decide +kernel
theorem cell_run399_s_1 : runs true 0 399 hardWords.contains nearF (((cellPieces 399).drop 1).take 3) = true := by decide +kernel
theorem cell_run400_s_0 : runs true 0 400 hardWords.contains nearF ((cellPieces 400).take 2) = true := by decide +kernel
theorem cell_run400_s_1 : runs true 0 400 hardWords.contains nearF (((cellPieces 400).drop 2).take 2) = true := by decide +kernel
theorem cell_run401_s_0 : runs true 0 401 hardWords.contains nearF ((cellPieces 401).take 1) = true := by decide +kernel
theorem cell_run401_s_1 : runs true 0 401 hardWords.contains nearF (((cellPieces 401).drop 1).take 2) = true := by decide +kernel
theorem cell_run401_s_2 : runs true 0 401 hardWords.contains nearF (((cellPieces 401).drop 3).take 1) = true := by decide +kernel
theorem cell_run402_s_0 : runs true 0 402 hardWords.contains nearF ((cellPieces 402).take 3) = true := by decide +kernel
theorem cell_run402_s_1 : runs true 0 402 hardWords.contains nearF (((cellPieces 402).drop 3).take 2) = true := by decide +kernel
theorem cell_run403_s_0 : runs true 0 403 hardWords.contains nearF ((cellPieces 403).take 1) = true := by decide +kernel
theorem cell_run403_s_1 : runs true 0 403 hardWords.contains nearF (((cellPieces 403).drop 1).take 2) = true := by decide +kernel
theorem cell_run403_s_2 : runs true 0 403 hardWords.contains nearF (((cellPieces 403).drop 3).take 2) = true := by decide +kernel
theorem cell_run403_s_3 : runs true 0 403 hardWords.contains nearF (((cellPieces 403).drop 5).take 1) = true := by decide +kernel
theorem cell_run403_s_4 : runs true 0 403 hardWords.contains nearF (((cellPieces 403).drop 6).take 2) = true := by decide +kernel
theorem cell_run404_s_0 : runs true 0 404 hardWords.contains nearF ((cellPieces 404).take 1) = true := by decide +kernel
theorem cell_run404_s_1 : runs true 0 404 hardWords.contains nearF (((cellPieces 404).drop 1).take 1) = true := by decide +kernel
theorem cell_run404_s_2 : runs true 0 404 hardWords.contains nearF (((cellPieces 404).drop 2).take 1) = true := by decide +kernel
theorem cell_run404_s_3 : runs true 0 404 hardWords.contains nearF (((cellPieces 404).drop 3).take 1) = true := by decide +kernel
theorem cell_run405_s_0 : runs true 0 405 hardWords.contains nearF ((cellPieces 405).take 1) = true := by decide +kernel
theorem cell_run405_s_1 : runs true 0 405 hardWords.contains nearF (((cellPieces 405).drop 1).take 1) = true := by decide +kernel
theorem cell_run405_s_2 : runs true 0 405 hardWords.contains nearF (((cellPieces 405).drop 2).take 1) = true := by decide +kernel
theorem cell_run405_s_3 : runs true 0 405 hardWords.contains nearF (((cellPieces 405).drop 3).take 1) = true := by decide +kernel
theorem cell_run406_s_0 : runs true 0 406 hardWords.contains nearF ((cellPieces 406).take 1) = true := by decide +kernel
theorem cell_run406_s_1 : runs true 0 406 hardWords.contains nearF (((cellPieces 406).drop 1).take 1) = true := by decide +kernel
theorem cell_run406_s_2 : runs true 0 406 hardWords.contains nearF (((cellPieces 406).drop 2).take 1) = true := by decide +kernel
theorem cell_run406_s_3 : runs true 0 406 hardWords.contains nearF (((cellPieces 406).drop 3).take 1) = true := by decide +kernel
theorem cell_run407_s_0 : runs true 0 407 hardWords.contains nearF ((cellPieces 407).take 1) = true := by decide +kernel
theorem cell_run407_s_1 : runs true 0 407 hardWords.contains nearF (((cellPieces 407).drop 1).take 1) = true := by decide +kernel
theorem cell_run407_s_2 : runs true 0 407 hardWords.contains nearF (((cellPieces 407).drop 2).take 1) = true := by decide +kernel

end AsIf.K0e
