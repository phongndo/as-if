import AsIf.MathCore.K1Runs

namespace AsIf.K1
open MathCore EFT.Lane BesselK
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem cell_run406_s_2 : runs false 1 406 hardWords.contains riseF (((cellPieces 406).drop 4).take 2) = true := by decide +kernel
theorem cell_run406_s_3 : runs false 1 406 hardWords.contains riseF (((cellPieces 406).drop 6).take 2) = true := by decide +kernel
theorem cell_run407_s_0 : runs false 1 407 hardWords.contains riseF ((cellPieces 407).take 2) = true := by decide +kernel
theorem cell_run407_s_1 : runs false 1 407 hardWords.contains riseF (((cellPieces 407).drop 2).take 2) = true := by decide +kernel
theorem cell_run407_s_2 : runs false 1 407 hardWords.contains riseF (((cellPieces 407).drop 4).take 2) = true := by decide +kernel
theorem cell_run407_s_3 : runs false 1 407 hardWords.contains riseF (((cellPieces 407).drop 6).take 2) = true := by decide +kernel
theorem cell_run408_s_0 : runs false 1 408 hardWords.contains (farF 1) ((cellPieces 408).take 10) = true := by decide +kernel
theorem cell_run409_s_0 : runs false 1 409 hardWords.contains (farF 1) ((cellPieces 409).take 8) = true := by decide +kernel
theorem cell_run410_s_0 : runs false 1 410 hardWords.contains (farF 1) ((cellPieces 410).take 8) = true := by decide +kernel
theorem cell_run411_s_0 : runs false 1 411 hardWords.contains (farF 1) ((cellPieces 411).take 8) = true := by decide +kernel
theorem cell_run412_s_0 : runs false 1 412 hardWords.contains (farF 1) ((cellPieces 412).take 9) = true := by decide +kernel
theorem cell_run413_s_0 : runs false 1 413 hardWords.contains (farF 1) ((cellPieces 413).take 8) = true := by decide +kernel
theorem cell_run414_s_0 : runs false 1 414 hardWords.contains (farF 1) ((cellPieces 414).take 8) = true := by decide +kernel
theorem cell_run415_s_0 : runs false 1 415 hardWords.contains (farF 1) ((cellPieces 415).take 9) = true := by decide +kernel
theorem cell_run416_s_0 : runs false 1 416 hardWords.contains (farF 1) ((cellPieces 416).take 10) = true := by decide +kernel
theorem cell_run417_s_0 : runs false 1 417 hardWords.contains (farF 1) ((cellPieces 417).take 8) = true := by decide +kernel
theorem cell_run418_s_0 : runs false 1 418 hardWords.contains (farF 1) ((cellPieces 418).take 9) = true := by decide +kernel
theorem cell_run419_s_0 : runs false 1 419 hardWords.contains (farF 1) ((cellPieces 419).take 12) = true := by decide +kernel
theorem cell_run420_s_0 : runs false 1 420 hardWords.contains (farF 1) ((cellPieces 420).take 8) = true := by decide +kernel
theorem cell_run421_s_0 : runs false 1 421 hardWords.contains (farF 1) ((cellPieces 421).take 9) = true := by decide +kernel
theorem cell_run422_s_0 : runs false 1 422 hardWords.contains (farF 1) ((cellPieces 422).take 8) = true := by decide +kernel
theorem cell_run423_s_0 : runs false 1 423 hardWords.contains (farF 1) ((cellPieces 423).take 10) = true := by decide +kernel
theorem cell_run424_s_0 : runs false 1 424 hardWords.contains (farF 1) ((cellPieces 424).take 22) = true := by decide +kernel
theorem cell_run425_s_0 : runs false 1 425 hardWords.contains (farF 1) ((cellPieces 425).take 16) = true := by decide +kernel

end AsIf.K1
