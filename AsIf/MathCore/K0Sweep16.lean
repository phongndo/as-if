import AsIf.MathCore.K0Runs

namespace AsIf.K0
open MathCore EFT.Lane BesselK
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem cell_clear501_s_0 : slice false (kapFar false 501) 0 501 ((cellPieces 501).take 11) = true := by decide +kernel
theorem cell_clear501_s_1 : slice false (kapFar false 501) 0 501 (((cellPieces 501).drop 11).take 1) = true := by decide +kernel
theorem cell_clear502_s_0 : slice false (kapFar false 502) 0 502 ((cellPieces 502).take 10) = true := by decide +kernel
theorem cell_clear502_s_1 : slice false (kapFar false 502) 0 502 (((cellPieces 502).drop 10).take 1) = true := by decide +kernel
theorem cell_clear503_s_0 : slice false (kapFar false 503) 0 503 ((cellPieces 503).take 8) = true := by decide +kernel
theorem cell_clear504_s_0 : slice false (kapFar false 504) 0 504 ((cellPieces 504).take 7) = true := by decide +kernel
theorem cell_clear505_s_0 : slice false (kapFar false 505) 0 505 ((cellPieces 505).take 8) = true := by decide +kernel
theorem cell_clear506_s_0 : slice false (kapFar false 506) 0 506 ((cellPieces 506).take 6) = true := by decide +kernel
theorem cell_clear507_s_0 : slice false (kapFar false 507) 0 507 ((cellPieces 507).take 6) = true := by decide +kernel
theorem cell_clear508_s_0 : slice false (kapFar false 508) 0 508 ((cellPieces 508).take 4) = true := by decide +kernel
theorem cell_clear509_s_0 : slice false (kapFar false 509) 0 509 ((cellPieces 509).take 3) = true := by decide +kernel
theorem cell_clear510_s_0 : slice false (kapFar false 510) 0 510 ((cellPieces 510).take 4) = true := by decide +kernel
theorem cell_clear511_s_0 : slice false (kapFar false 511) 0 511 ((cellPieces 511).take 3) = true := by decide +kernel
theorem cell_clear512_s_0 : slice false (kapFar false 512) 0 512 ((cellPieces 512).take 3) = true := by decide +kernel
theorem cell_clear513_s_0 : slice false (kapFar false 513) 0 513 ((cellPieces 513).take 4) = true := by decide +kernel
theorem cell_clear514_s_0 : slice false (kapFar false 514) 0 514 ((cellPieces 514).take 2) = true := by decide +kernel
theorem cell_clear515_s_0 : slice false (kapFar false 515) 0 515 ((cellPieces 515).take 3) = true := by decide +kernel
theorem cell_clear516_s_0 : slice false (kapFar false 516) 0 516 ((cellPieces 516).take 2) = true := by decide +kernel
theorem cell_clear517_s_0 : slice false (kapFar false 517) 0 517 ((cellPieces 517).take 3) = true := by decide +kernel

end AsIf.K0
