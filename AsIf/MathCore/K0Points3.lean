import AsIf.MathCore.K0Runs

namespace AsIf.K0
open MathCore EFT.Lane BesselK
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem cell_run234_s_0 : runs false 0 234 hardWords.contains nearF ((cellPieces 234).take 4) = true := by decide +kernel
theorem cell_run235_s_0 : runs false 0 235 hardWords.contains nearF ((cellPieces 235).take 3) = true := by decide +kernel
theorem cell_run235_s_1 : runs false 0 235 hardWords.contains nearF (((cellPieces 235).drop 3).take 1) = true := by decide +kernel
theorem cell_run236_s_0 : runs false 0 236 hardWords.contains nearF ((cellPieces 236).take 3) = true := by decide +kernel
theorem cell_run236_s_1 : runs false 0 236 hardWords.contains nearF (((cellPieces 236).drop 3).take 1) = true := by decide +kernel
theorem cell_run237_s_0 : runs false 0 237 hardWords.contains nearF ((cellPieces 237).take 1) = true := by decide +kernel
theorem cell_run237_s_1 : runs false 0 237 hardWords.contains nearF (((cellPieces 237).drop 1).take 1) = true := by decide +kernel
theorem cell_run238_s_0 : runs false 0 238 hardWords.contains nearF ((cellPieces 238).take 2) = true := by decide +kernel
theorem cell_run239_s_0 : runs false 0 239 hardWords.contains nearF ((cellPieces 239).take 2) = true := by decide +kernel
theorem cell_run240_s_0 : runs false 0 240 hardWords.contains nearF ((cellPieces 240).take 3) = true := by decide +kernel
theorem cell_run240_s_1 : runs false 0 240 hardWords.contains nearF (((cellPieces 240).drop 3).take 1) = true := by decide +kernel
theorem cell_run241_s_0 : runs false 0 241 hardWords.contains nearF ((cellPieces 241).take 3) = true := by decide +kernel
theorem cell_run241_s_1 : runs false 0 241 hardWords.contains nearF (((cellPieces 241).drop 3).take 1) = true := by decide +kernel
theorem cell_run242_s_0 : runs false 0 242 hardWords.contains nearF ((cellPieces 242).take 2) = true := by decide +kernel
theorem cell_run242_s_1 : runs false 0 242 hardWords.contains nearF (((cellPieces 242).drop 2).take 2) = true := by decide +kernel
theorem cell_run243_s_0 : runs false 0 243 hardWords.contains nearF ((cellPieces 243).take 2) = true := by decide +kernel
theorem cell_run243_s_1 : runs false 0 243 hardWords.contains nearF (((cellPieces 243).drop 2).take 2) = true := by decide +kernel
theorem cell_run244_s_0 : runs false 0 244 hardWords.contains nearF ((cellPieces 244).take 4) = true := by decide +kernel
theorem cell_run245_s_0 : runs false 0 245 hardWords.contains nearF ((cellPieces 245).take 2) = true := by decide +kernel
theorem cell_run246_s_0 : runs false 0 246 hardWords.contains nearF ((cellPieces 246).take 2) = true := by decide +kernel
theorem cell_run247_s_0 : runs false 0 247 hardWords.contains nearF ((cellPieces 247).take 1) = true := by decide +kernel
theorem cell_run247_s_1 : runs false 0 247 hardWords.contains nearF (((cellPieces 247).drop 1).take 1) = true := by decide +kernel
theorem cell_run248_s_0 : runs false 0 248 hardWords.contains nearF ((cellPieces 248).take 4) = true := by decide +kernel
theorem cell_run249_s_0 : runs false 0 249 hardWords.contains nearF ((cellPieces 249).take 2) = true := by decide +kernel
theorem cell_run249_s_1 : runs false 0 249 hardWords.contains nearF (((cellPieces 249).drop 2).take 2) = true := by decide +kernel
theorem cell_run250_s_0 : runs false 0 250 hardWords.contains nearF ((cellPieces 250).take 4) = true := by decide +kernel
theorem cell_run251_s_0 : runs false 0 251 hardWords.contains nearF ((cellPieces 251).take 3) = true := by decide +kernel
theorem cell_run251_s_1 : runs false 0 251 hardWords.contains nearF (((cellPieces 251).drop 3).take 1) = true := by decide +kernel
theorem cell_run252_s_0 : runs false 0 252 hardWords.contains nearF ((cellPieces 252).take 4) = true := by decide +kernel
theorem cell_run253_s_0 : runs false 0 253 hardWords.contains nearF ((cellPieces 253).take 2) = true := by decide +kernel
theorem cell_run254_s_0 : runs false 0 254 hardWords.contains nearF ((cellPieces 254).take 1) = true := by decide +kernel
theorem cell_run254_s_1 : runs false 0 254 hardWords.contains nearF (((cellPieces 254).drop 1).take 1) = true := by decide +kernel
theorem cell_run255_s_0 : runs false 0 255 hardWords.contains nearF ((cellPieces 255).take 2) = true := by decide +kernel

end AsIf.K0
