import AsIf.MathCore.K0Runs

namespace AsIf.K0
open MathCore EFT.Lane BesselK
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem cell_run313_s_0 : runs false 0 313 hardWords.contains nearF ((cellPieces 313).take 4) = true := by decide +kernel
theorem cell_run314_s_0 : runs false 0 314 hardWords.contains nearF ((cellPieces 314).take 3) = true := by decide +kernel
theorem cell_run314_s_1 : runs false 0 314 hardWords.contains nearF (((cellPieces 314).drop 3).take 1) = true := by decide +kernel
theorem cell_run315_s_0 : runs false 0 315 hardWords.contains nearF ((cellPieces 315).take 4) = true := by decide +kernel
theorem cell_run316_s_0 : runs false 0 316 hardWords.contains nearF ((cellPieces 316).take 4) = true := by decide +kernel
theorem cell_run317_s_0 : runs false 0 317 hardWords.contains nearF ((cellPieces 317).take 2) = true := by decide +kernel
theorem cell_run317_s_1 : runs false 0 317 hardWords.contains nearF (((cellPieces 317).drop 2).take 2) = true := by decide +kernel
theorem cell_run318_s_0 : runs false 0 318 hardWords.contains nearF ((cellPieces 318).take 2) = true := by decide +kernel
theorem cell_run319_s_0 : runs false 0 319 hardWords.contains nearF ((cellPieces 319).take 1) = true := by decide +kernel
theorem cell_run319_s_1 : runs false 0 319 hardWords.contains nearF (((cellPieces 319).drop 1).take 1) = true := by decide +kernel
theorem cell_run320_s_0 : runs false 0 320 hardWords.contains nearF ((cellPieces 320).take 3) = true := by decide +kernel
theorem cell_run320_s_1 : runs false 0 320 hardWords.contains nearF (((cellPieces 320).drop 3).take 1) = true := by decide +kernel
theorem cell_run321_s_0 : runs false 0 321 hardWords.contains nearF ((cellPieces 321).take 3) = true := by decide +kernel
theorem cell_run321_s_1 : runs false 0 321 hardWords.contains nearF (((cellPieces 321).drop 3).take 1) = true := by decide +kernel
theorem cell_run322_s_0 : runs false 0 322 hardWords.contains nearF ((cellPieces 322).take 4) = true := by decide +kernel
theorem cell_run323_s_0 : runs false 0 323 hardWords.contains nearF ((cellPieces 323).take 2) = true := by decide +kernel
theorem cell_run323_s_1 : runs false 0 323 hardWords.contains nearF (((cellPieces 323).drop 2).take 2) = true := by decide +kernel
theorem cell_run324_s_0 : runs false 0 324 hardWords.contains nearF ((cellPieces 324).take 4) = true := by decide +kernel
theorem cell_run325_s_0 : runs false 0 325 hardWords.contains nearF ((cellPieces 325).take 3) = true := by decide +kernel
theorem cell_run325_s_1 : runs false 0 325 hardWords.contains nearF (((cellPieces 325).drop 3).take 1) = true := by decide +kernel
theorem cell_run326_s_0 : runs false 0 326 hardWords.contains nearF ((cellPieces 326).take 1) = true := by decide +kernel
theorem cell_run326_s_1 : runs false 0 326 hardWords.contains nearF (((cellPieces 326).drop 1).take 1) = true := by decide +kernel
theorem cell_run327_s_0 : runs false 0 327 hardWords.contains nearF ((cellPieces 327).take 2) = true := by decide +kernel
theorem cell_run328_s_0 : runs false 0 328 hardWords.contains nearF ((cellPieces 328).take 3) = true := by decide +kernel
theorem cell_run328_s_1 : runs false 0 328 hardWords.contains nearF (((cellPieces 328).drop 3).take 1) = true := by decide +kernel
theorem cell_run329_s_0 : runs false 0 329 hardWords.contains nearF ((cellPieces 329).take 4) = true := by decide +kernel
theorem cell_run330_s_0 : runs false 0 330 hardWords.contains nearF ((cellPieces 330).take 4) = true := by decide +kernel
theorem cell_run331_s_0 : runs false 0 331 hardWords.contains nearF ((cellPieces 331).take 4) = true := by decide +kernel
theorem cell_run332_s_0 : runs false 0 332 hardWords.contains nearF ((cellPieces 332).take 3) = true := by decide +kernel
theorem cell_run332_s_1 : runs false 0 332 hardWords.contains nearF (((cellPieces 332).drop 3).take 1) = true := by decide +kernel
theorem cell_run333_s_0 : runs false 0 333 hardWords.contains nearF ((cellPieces 333).take 4) = true := by decide +kernel
theorem cell_run334_s_0 : runs false 0 334 hardWords.contains nearF ((cellPieces 334).take 2) = true := by decide +kernel

end AsIf.K0
