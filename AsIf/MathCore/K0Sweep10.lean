import AsIf.MathCore.K0Runs

namespace AsIf.K0
open MathCore EFT.Lane BesselK
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem cell_clear416_s_0 : slice false (kapFar false 416) 0 416 ((cellPieces 416).take 11) = true := by decide +kernel
theorem cell_clear416_s_1 : slice false (kapFar false 416) 0 416 (((cellPieces 416).drop 11).take 1) = true := by decide +kernel
theorem cell_clear417_s_0 : slice false (kapFar false 417) 0 417 ((cellPieces 417).take 8) = true := by decide +kernel
theorem cell_clear417_s_1 : slice false (kapFar false 417) 0 417 (((cellPieces 417).drop 8).take 1) = true := by decide +kernel
theorem cell_clear418_s_0 : slice false (kapFar false 418) 0 418 ((cellPieces 418).take 7) = true := by decide +kernel
theorem cell_clear418_s_1 : slice false (kapFar false 418) 0 418 (((cellPieces 418).drop 7).take 1) = true := by decide +kernel
theorem cell_clear419_s_0 : slice false (kapFar false 419) 0 419 ((cellPieces 419).take 9) = true := by decide +kernel
theorem cell_clear419_s_1 : slice false (kapFar false 419) 0 419 (((cellPieces 419).drop 9).take 1) = true := by decide +kernel
theorem cell_clear420_s_0 : slice false (kapFar false 420) 0 420 ((cellPieces 420).take 7) = true := by decide +kernel
theorem cell_clear420_s_1 : slice false (kapFar false 420) 0 420 (((cellPieces 420).drop 7).take 1) = true := by decide +kernel
theorem cell_clear421_s_0 : slice false (kapFar false 421) 0 421 ((cellPieces 421).take 9) = true := by decide +kernel
theorem cell_clear421_s_1 : slice false (kapFar false 421) 0 421 (((cellPieces 421).drop 9).take 1) = true := by decide +kernel
theorem cell_clear422_s_0 : slice false (kapFar false 422) 0 422 ((cellPieces 422).take 7) = true := by decide +kernel
theorem cell_clear422_s_1 : slice false (kapFar false 422) 0 422 (((cellPieces 422).drop 7).take 1) = true := by decide +kernel
theorem cell_clear423_s_0 : slice false (kapFar false 423) 0 423 ((cellPieces 423).take 8) = true := by decide +kernel
theorem cell_clear423_s_1 : slice false (kapFar false 423) 0 423 (((cellPieces 423).drop 8).take 1) = true := by decide +kernel
theorem cell_clear424_s_0 : slice false (kapFar false 424) 0 424 ((cellPieces 424).take 5) = true := by decide +kernel
theorem cell_clear424_s_1 : slice false (kapFar false 424) 0 424 (((cellPieces 424).drop 5).take 6) = true := by decide +kernel
theorem cell_clear424_s_2 : slice false (kapFar false 424) 0 424 (((cellPieces 424).drop 11).take 3) = true := by decide +kernel
theorem cell_clear425_s_0 : slice false (kapFar false 425) 0 425 ((cellPieces 425).take 7) = true := by decide +kernel
theorem cell_clear425_s_1 : slice false (kapFar false 425) 0 425 (((cellPieces 425).drop 7).take 7) = true := by decide +kernel
theorem cell_clear425_s_2 : slice false (kapFar false 425) 0 425 (((cellPieces 425).drop 14).take 2) = true := by decide +kernel
theorem cell_clear426_s_0 : slice false (kapFar false 426) 0 426 ((cellPieces 426).take 6) = true := by decide +kernel
theorem cell_clear426_s_1 : slice false (kapFar false 426) 0 426 (((cellPieces 426).drop 6).take 7) = true := by decide +kernel
theorem cell_clear426_s_2 : slice false (kapFar false 426) 0 426 (((cellPieces 426).drop 13).take 1) = true := by decide +kernel
theorem cell_clear427_s_0 : slice false (kapFar false 427) 0 427 ((cellPieces 427).take 8) = true := by decide +kernel
theorem cell_clear427_s_1 : slice false (kapFar false 427) 0 427 (((cellPieces 427).drop 8).take 7) = true := by decide +kernel
theorem cell_clear427_s_2 : slice false (kapFar false 427) 0 427 (((cellPieces 427).drop 15).take 1) = true := by decide +kernel
theorem cell_clear428_s_0 : slice false (kapFar false 428) 0 428 ((cellPieces 428).take 10) = true := by decide +kernel
theorem cell_clear428_s_1 : slice false (kapFar false 428) 0 428 (((cellPieces 428).drop 10).take 11) = true := by decide +kernel
theorem cell_clear428_s_2 : slice false (kapFar false 428) 0 428 (((cellPieces 428).drop 21).take 1) = true := by decide +kernel
theorem cell_clear429_s_0 : slice false (kapFar false 429) 0 429 ((cellPieces 429).take 8) = true := by decide +kernel
theorem cell_clear429_s_1 : slice false (kapFar false 429) 0 429 (((cellPieces 429).drop 8).take 7) = true := by decide +kernel
theorem cell_clear429_s_2 : slice false (kapFar false 429) 0 429 (((cellPieces 429).drop 15).take 1) = true := by decide +kernel

end AsIf.K0
