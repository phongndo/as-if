import AsIf.MathCore.K0Runs

namespace AsIf.K0
open MathCore EFT.Lane BesselK
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem cell_run399_s_0 : runs false 0 399 hardWords.contains nearF ((cellPieces 399).take 2) = true := by decide +kernel
theorem cell_run399_s_1 : runs false 0 399 hardWords.contains nearF (((cellPieces 399).drop 2).take 2) = true := by decide +kernel
theorem cell_run400_s_0 : runs false 0 400 hardWords.contains nearF ((cellPieces 400).take 4) = true := by decide +kernel
theorem cell_run400_s_1 : runs false 0 400 hardWords.contains nearF (((cellPieces 400).drop 4).take 4) = true := by decide +kernel
theorem cell_run401_s_0 : runs false 0 401 hardWords.contains nearF ((cellPieces 401).take 4) = true := by decide +kernel
theorem cell_run401_s_1 : runs false 0 401 hardWords.contains nearF (((cellPieces 401).drop 4).take 3) = true := by decide +kernel
theorem cell_run401_s_2 : runs false 0 401 hardWords.contains nearF (((cellPieces 401).drop 7).take 1) = true := by decide +kernel
theorem cell_run402_s_0 : runs false 0 402 hardWords.contains nearF ((cellPieces 402).take 5) = true := by decide +kernel
theorem cell_run402_s_1 : runs false 0 402 hardWords.contains nearF (((cellPieces 402).drop 5).take 3) = true := by decide +kernel
theorem cell_run403_s_0 : runs false 0 403 hardWords.contains nearF ((cellPieces 403).take 4) = true := by decide +kernel
theorem cell_run403_s_1 : runs false 0 403 hardWords.contains nearF (((cellPieces 403).drop 4).take 3) = true := by decide +kernel
theorem cell_run403_s_2 : runs false 0 403 hardWords.contains nearF (((cellPieces 403).drop 7).take 2) = true := by decide +kernel
theorem cell_run404_s_0 : runs false 0 404 hardWords.contains nearF ((cellPieces 404).take 4) = true := by decide +kernel
theorem cell_run404_s_1 : runs false 0 404 hardWords.contains nearF (((cellPieces 404).drop 4).take 4) = true := by decide +kernel
theorem cell_run405_s_0 : runs false 0 405 hardWords.contains nearF ((cellPieces 405).take 4) = true := by decide +kernel
theorem cell_run405_s_1 : runs false 0 405 hardWords.contains nearF (((cellPieces 405).drop 4).take 3) = true := by decide +kernel
theorem cell_run405_s_2 : runs false 0 405 hardWords.contains nearF (((cellPieces 405).drop 7).take 1) = true := by decide +kernel
theorem cell_run406_s_0 : runs false 0 406 hardWords.contains nearF ((cellPieces 406).take 4) = true := by decide +kernel
theorem cell_run406_s_1 : runs false 0 406 hardWords.contains nearF (((cellPieces 406).drop 4).take 3) = true := by decide +kernel
theorem cell_run406_s_2 : runs false 0 406 hardWords.contains nearF (((cellPieces 406).drop 7).take 1) = true := by decide +kernel
theorem cell_run407_s_0 : runs false 0 407 hardWords.contains nearF ((cellPieces 407).take 1) = true := by decide +kernel
theorem cell_run407_s_1 : runs false 0 407 hardWords.contains nearF (((cellPieces 407).drop 1).take 1) = true := by decide +kernel
theorem cell_run407_s_2 : runs false 0 407 hardWords.contains nearF (((cellPieces 407).drop 2).take 2) = true := by decide +kernel
theorem cell_run407_s_3 : runs false 0 407 hardWords.contains nearF (((cellPieces 407).drop 4).take 2) = true := by decide +kernel
theorem cell_run408_s_0 : runs false 0 408 hardWords.contains (farF 0) ((cellPieces 408).take 8) = true := by decide +kernel
theorem cell_run409_s_0 : runs false 0 409 hardWords.contains (farF 0) ((cellPieces 409).take 9) = true := by decide +kernel
theorem cell_run410_s_0 : runs false 0 410 hardWords.contains (farF 0) ((cellPieces 410).take 8) = true := by decide +kernel
theorem cell_run411_s_0 : runs false 0 411 hardWords.contains (farF 0) ((cellPieces 411).take 8) = true := by decide +kernel
theorem cell_run412_s_0 : runs false 0 412 hardWords.contains (farF 0) ((cellPieces 412).take 6) = true := by decide +kernel
theorem cell_run413_s_0 : runs false 0 413 hardWords.contains (farF 0) ((cellPieces 413).take 8) = true := by decide +kernel

end AsIf.K0
