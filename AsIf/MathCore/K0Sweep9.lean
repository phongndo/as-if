import AsIf.MathCore.K0Runs

namespace AsIf.K0
open MathCore EFT.Lane BesselK
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem cell_clear398_s_0 : slice false (kapNear false 398) 0 398 ((cellPieces 398).take 5) = true := by decide +kernel
theorem cell_clear399_s_0 : slice false (kapNear false 399) 0 399 ((cellPieces 399).take 4) = true := by decide +kernel
theorem cell_clear400_s_0 : slice false (kapNear false 400) 0 400 ((cellPieces 400).take 8) = true := by decide +kernel
theorem cell_clear401_s_0 : slice false (kapNear false 401) 0 401 ((cellPieces 401).take 8) = true := by decide +kernel
theorem cell_clear402_s_0 : slice false (kapNear false 402) 0 402 ((cellPieces 402).take 8) = true := by decide +kernel
theorem cell_clear403_s_0 : slice false (kapNear false 403) 0 403 ((cellPieces 403).take 9) = true := by decide +kernel
theorem cell_clear404_s_0 : slice false (kapNear false 404) 0 404 ((cellPieces 404).take 8) = true := by decide +kernel
theorem cell_clear405_s_0 : slice false (kapNear false 405) 0 405 ((cellPieces 405).take 8) = true := by decide +kernel
theorem cell_clear406_s_0 : slice false (kapNear false 406) 0 406 ((cellPieces 406).take 8) = true := by decide +kernel
theorem cell_clear407_s_0 : slice false (kapNear false 407) 0 407 ((cellPieces 407).take 6) = true := by decide +kernel
theorem cell_clear408_s_0 : slice false (kapFar false 408) 0 408 ((cellPieces 408).take 7) = true := by decide +kernel
theorem cell_clear408_s_1 : slice false (kapFar false 408) 0 408 (((cellPieces 408).drop 7).take 1) = true := by decide +kernel
theorem cell_clear409_s_0 : slice false (kapFar false 409) 0 409 ((cellPieces 409).take 9) = true := by decide +kernel
theorem cell_clear410_s_0 : slice false (kapFar false 410) 0 410 ((cellPieces 410).take 7) = true := by decide +kernel
theorem cell_clear410_s_1 : slice false (kapFar false 410) 0 410 (((cellPieces 410).drop 7).take 1) = true := by decide +kernel
theorem cell_clear411_s_0 : slice false (kapFar false 411) 0 411 ((cellPieces 411).take 8) = true := by decide +kernel
theorem cell_clear412_s_0 : slice false (kapFar false 412) 0 412 ((cellPieces 412).take 6) = true := by decide +kernel
theorem cell_clear413_s_0 : slice false (kapFar false 413) 0 413 ((cellPieces 413).take 8) = true := by decide +kernel
theorem cell_clear414_s_0 : slice false (kapFar false 414) 0 414 ((cellPieces 414).take 6) = true := by decide +kernel
theorem cell_clear415_s_0 : slice false (kapFar false 415) 0 415 ((cellPieces 415).take 8) = true := by decide +kernel

end AsIf.K0
