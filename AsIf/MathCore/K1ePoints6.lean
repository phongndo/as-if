import AsIf.MathCore.K1eRuns

namespace AsIf.K1e
open MathCore EFT.Lane BesselK
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem cell_run396_s_0 : runs true 1 396 hardWords.contains riseOutF ((cellPieces 396).take 5) = true := by decide +kernel
theorem cell_run397_s_0 : runs true 1 397 hardWords.contains riseOutF ((cellPieces 397).take 4) = true := by decide +kernel
theorem cell_run398_s_0 : runs true 1 398 hardWords.contains riseOutF ((cellPieces 398).take 4) = true := by decide +kernel
theorem cell_run399_s_0 : runs true 1 399 hardWords.contains riseOutF ((cellPieces 399).take 4) = true := by decide +kernel
theorem cell_run400_s_0 : runs true 1 400 hardWords.contains riseOutF ((cellPieces 400).take 8) = true := by decide +kernel
theorem cell_run401_s_0 : runs true 1 401 hardWords.contains riseOutF ((cellPieces 401).take 8) = true := by decide +kernel
theorem cell_run402_s_0 : runs true 1 402 hardWords.contains riseOutF ((cellPieces 402).take 4) = true := by decide +kernel
theorem cell_run403_s_0 : runs true 1 403 hardWords.contains riseOutF ((cellPieces 403).take 3) = true := by decide +kernel
theorem cell_run403_s_1 : runs true 1 403 hardWords.contains riseOutF (((cellPieces 403).drop 3).take 1) = true := by decide +kernel
theorem cell_run404_s_0 : runs true 1 404 hardWords.contains riseOutF ((cellPieces 404).take 3) = true := by decide +kernel
theorem cell_run404_s_1 : runs true 1 404 hardWords.contains riseOutF (((cellPieces 404).drop 3).take 1) = true := by decide +kernel
theorem cell_run405_s_0 : runs true 1 405 hardWords.contains riseOutF ((cellPieces 405).take 2) = true := by decide +kernel
theorem cell_run405_s_1 : runs true 1 405 hardWords.contains riseOutF (((cellPieces 405).drop 2).take 1) = true := by decide +kernel
theorem cell_run405_s_2 : runs true 1 405 hardWords.contains riseOutF (((cellPieces 405).drop 3).take 1) = true := by decide +kernel
theorem cell_run406_s_0 : runs true 1 406 hardWords.contains riseOutF ((cellPieces 406).take 1) = true := by decide +kernel
theorem cell_run406_s_1 : runs true 1 406 hardWords.contains riseOutF (((cellPieces 406).drop 1).take 1) = true := by decide +kernel
theorem cell_run406_s_2 : runs true 1 406 hardWords.contains riseOutF (((cellPieces 406).drop 2).take 1) = true := by decide +kernel
theorem cell_run406_s_3 : runs true 1 406 hardWords.contains riseOutF (((cellPieces 406).drop 3).take 1) = true := by decide +kernel
theorem cell_run407_s_0 : runs true 1 407 hardWords.contains riseOutF ((cellPieces 407).take 1) = true := by decide +kernel
theorem cell_run407_s_1 : runs true 1 407 hardWords.contains riseOutF (((cellPieces 407).drop 1).take 1) = true := by decide +kernel
theorem cell_run407_s_2 : runs true 1 407 hardWords.contains riseOutF (((cellPieces 407).drop 2).take 1) = true := by decide +kernel
theorem cell_run407_s_3 : runs true 1 407 hardWords.contains riseOutF (((cellPieces 407).drop 3).take 1) = true := by decide +kernel
theorem cell_run408_s_0 : runs true 1 408 (fun a => hardWords.contains a || isPattern a) (wideF 1) ((cellPieces 408).take 6) = true := by decide +kernel
theorem cell_run409_s_0 : runs true 1 409 (fun a => hardWords.contains a || isPattern a) (wideF 1) ((cellPieces 409).take 4) = true := by decide +kernel
theorem cell_run410_s_0 : runs true 1 410 (fun a => hardWords.contains a || isPattern a) (wideF 1) ((cellPieces 410).take 4) = true := by decide +kernel
theorem cell_run411_s_0 : runs true 1 411 (fun a => hardWords.contains a || isPattern a) (wideF 1) ((cellPieces 411).take 4) = true := by decide +kernel
theorem cell_run412_s_0 : runs true 1 412 (fun a => hardWords.contains a || isPattern a) (wideF 1) ((cellPieces 412).take 4) = true := by decide +kernel
theorem cell_run413_s_0 : runs true 1 413 (fun a => hardWords.contains a || isPattern a) (wideF 1) ((cellPieces 413).take 4) = true := by decide +kernel
theorem cell_run414_s_0 : runs true 1 414 (fun a => hardWords.contains a || isPattern a) (wideF 1) ((cellPieces 414).take 4) = true := by decide +kernel
theorem cell_run415_s_0 : runs true 1 415 (fun a => hardWords.contains a || isPattern a) (wideF 1) ((cellPieces 415).take 4) = true := by decide +kernel
theorem cell_run416_s_0 : runs true 1 416 (fun a => hardWords.contains a || isPattern a) (wideF 1) ((cellPieces 416).take 8) = true := by decide +kernel

end AsIf.K1e
