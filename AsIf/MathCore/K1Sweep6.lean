import AsIf.MathCore.K1Runs

namespace AsIf.K1
open MathCore EFT.Lane BesselK
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem cell_clear403_s_0 : slice false (kapRise false 403) 1 403 ((cellPieces 403).take 8) = true := by decide +kernel
theorem cell_clear404_s_0 : slice false (kapRise false 404) 1 404 ((cellPieces 404).take 8) = true := by decide +kernel
theorem cell_clear405_s_0 : slice false (kapRise false 405) 1 405 ((cellPieces 405).take 8) = true := by decide +kernel
theorem cell_clear406_s_0 : slice false (kapRise false 406) 1 406 ((cellPieces 406).take 8) = true := by decide +kernel
theorem cell_clear407_s_0 : slice false (kapRise false 407) 1 407 ((cellPieces 407).take 8) = true := by decide +kernel
theorem cell_clear408_s_0 : slice false (kapFar false 408) 1 408 ((cellPieces 408).take 9) = true := by decide +kernel
theorem cell_clear408_s_1 : slice false (kapFar false 408) 1 408 (((cellPieces 408).drop 9).take 1) = true := by decide +kernel
theorem cell_clear409_s_0 : slice false (kapFar false 409) 1 409 ((cellPieces 409).take 7) = true := by decide +kernel
theorem cell_clear409_s_1 : slice false (kapFar false 409) 1 409 (((cellPieces 409).drop 7).take 1) = true := by decide +kernel
theorem cell_clear410_s_0 : slice false (kapFar false 410) 1 410 ((cellPieces 410).take 7) = true := by decide +kernel
theorem cell_clear410_s_1 : slice false (kapFar false 410) 1 410 (((cellPieces 410).drop 7).take 1) = true := by decide +kernel
theorem cell_clear411_s_0 : slice false (kapFar false 411) 1 411 ((cellPieces 411).take 7) = true := by decide +kernel
theorem cell_clear411_s_1 : slice false (kapFar false 411) 1 411 (((cellPieces 411).drop 7).take 1) = true := by decide +kernel
theorem cell_clear412_s_0 : slice false (kapFar false 412) 1 412 ((cellPieces 412).take 9) = true := by decide +kernel
theorem cell_clear413_s_0 : slice false (kapFar false 413) 1 413 ((cellPieces 413).take 7) = true := by decide +kernel
theorem cell_clear413_s_1 : slice false (kapFar false 413) 1 413 (((cellPieces 413).drop 7).take 1) = true := by decide +kernel
theorem cell_clear414_s_0 : slice false (kapFar false 414) 1 414 ((cellPieces 414).take 8) = true := by decide +kernel
theorem cell_clear415_s_0 : slice false (kapFar false 415) 1 415 ((cellPieces 415).take 9) = true := by decide +kernel
theorem cell_clear416_s_0 : slice false (kapFar false 416) 1 416 ((cellPieces 416).take 9) = true := by decide +kernel
theorem cell_clear416_s_1 : slice false (kapFar false 416) 1 416 (((cellPieces 416).drop 9).take 1) = true := by decide +kernel
theorem cell_clear417_s_0 : slice false (kapFar false 417) 1 417 ((cellPieces 417).take 7) = true := by decide +kernel
theorem cell_clear417_s_1 : slice false (kapFar false 417) 1 417 (((cellPieces 417).drop 7).take 1) = true := by decide +kernel
theorem cell_clear418_s_0 : slice false (kapFar false 418) 1 418 ((cellPieces 418).take 8) = true := by decide +kernel
theorem cell_clear418_s_1 : slice false (kapFar false 418) 1 418 (((cellPieces 418).drop 8).take 1) = true := by decide +kernel
theorem cell_clear419_s_0 : slice false (kapFar false 419) 1 419 ((cellPieces 419).take 11) = true := by decide +kernel
theorem cell_clear419_s_1 : slice false (kapFar false 419) 1 419 (((cellPieces 419).drop 11).take 1) = true := by decide +kernel
theorem cell_clear420_s_0 : slice false (kapFar false 420) 1 420 ((cellPieces 420).take 7) = true := by decide +kernel
theorem cell_clear420_s_1 : slice false (kapFar false 420) 1 420 (((cellPieces 420).drop 7).take 1) = true := by decide +kernel
theorem cell_clear421_s_0 : slice false (kapFar false 421) 1 421 ((cellPieces 421).take 8) = true := by decide +kernel
theorem cell_clear421_s_1 : slice false (kapFar false 421) 1 421 (((cellPieces 421).drop 8).take 1) = true := by decide +kernel
theorem cell_clear422_s_0 : slice false (kapFar false 422) 1 422 ((cellPieces 422).take 7) = true := by decide +kernel
theorem cell_clear422_s_1 : slice false (kapFar false 422) 1 422 (((cellPieces 422).drop 7).take 1) = true := by decide +kernel
theorem cell_clear423_s_0 : slice false (kapFar false 423) 1 423 ((cellPieces 423).take 9) = true := by decide +kernel

end AsIf.K1
