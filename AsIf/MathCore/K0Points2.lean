import AsIf.MathCore.K0Runs

namespace AsIf.K0
open MathCore EFT.Lane BesselK
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem cell_run212_s_0 : runs false 0 212 hardWords.contains nearF ((cellPieces 212).take 2) = true := by decide +kernel
theorem cell_run213_s_0 : runs false 0 213 hardWords.contains nearF ((cellPieces 213).take 2) = true := by decide +kernel
theorem cell_run214_s_0 : runs false 0 214 hardWords.contains nearF ((cellPieces 214).take 2) = true := by decide +kernel
theorem cell_run215_s_0 : runs false 0 215 hardWords.contains nearF ((cellPieces 215).take 2) = true := by decide +kernel
theorem cell_run216_s_0 : runs false 0 216 hardWords.contains nearF ((cellPieces 216).take 4) = true := by decide +kernel
theorem cell_run217_s_0 : runs false 0 217 hardWords.contains nearF ((cellPieces 217).take 2) = true := by decide +kernel
theorem cell_run217_s_1 : runs false 0 217 hardWords.contains nearF (((cellPieces 217).drop 2).take 2) = true := by decide +kernel
theorem cell_run218_s_0 : runs false 0 218 hardWords.contains nearF ((cellPieces 218).take 4) = true := by decide +kernel
theorem cell_run219_s_0 : runs false 0 219 hardWords.contains nearF ((cellPieces 219).take 3) = true := by decide +kernel
theorem cell_run219_s_1 : runs false 0 219 hardWords.contains nearF (((cellPieces 219).drop 3).take 1) = true := by decide +kernel
theorem cell_run220_s_0 : runs false 0 220 hardWords.contains nearF ((cellPieces 220).take 3) = true := by decide +kernel
theorem cell_run220_s_1 : runs false 0 220 hardWords.contains nearF (((cellPieces 220).drop 3).take 1) = true := by decide +kernel
theorem cell_run221_s_0 : runs false 0 221 hardWords.contains nearF ((cellPieces 221).take 1) = true := by decide +kernel
theorem cell_run221_s_1 : runs false 0 221 hardWords.contains nearF (((cellPieces 221).drop 1).take 1) = true := by decide +kernel
theorem cell_run222_s_0 : runs false 0 222 hardWords.contains nearF ((cellPieces 222).take 2) = true := by decide +kernel
theorem cell_run223_s_0 : runs false 0 223 hardWords.contains nearF ((cellPieces 223).take 1) = true := by decide +kernel
theorem cell_run223_s_1 : runs false 0 223 hardWords.contains nearF (((cellPieces 223).drop 1).take 1) = true := by decide +kernel
theorem cell_run224_s_0 : runs false 0 224 hardWords.contains nearF ((cellPieces 224).take 4) = true := by decide +kernel
theorem cell_run225_s_0 : runs false 0 225 hardWords.contains nearF ((cellPieces 225).take 4) = true := by decide +kernel
theorem cell_run226_s_0 : runs false 0 226 hardWords.contains nearF ((cellPieces 226).take 3) = true := by decide +kernel
theorem cell_run226_s_1 : runs false 0 226 hardWords.contains nearF (((cellPieces 226).drop 3).take 1) = true := by decide +kernel
theorem cell_run227_s_0 : runs false 0 227 hardWords.contains nearF ((cellPieces 227).take 3) = true := by decide +kernel
theorem cell_run227_s_1 : runs false 0 227 hardWords.contains nearF (((cellPieces 227).drop 3).take 1) = true := by decide +kernel
theorem cell_run228_s_0 : runs false 0 228 hardWords.contains nearF ((cellPieces 228).take 3) = true := by decide +kernel
theorem cell_run228_s_1 : runs false 0 228 hardWords.contains nearF (((cellPieces 228).drop 3).take 1) = true := by decide +kernel
theorem cell_run229_s_0 : runs false 0 229 hardWords.contains nearF ((cellPieces 229).take 1) = true := by decide +kernel
theorem cell_run229_s_1 : runs false 0 229 hardWords.contains nearF (((cellPieces 229).drop 1).take 1) = true := by decide +kernel
theorem cell_run230_s_0 : runs false 0 230 hardWords.contains nearF ((cellPieces 230).take 2) = true := by decide +kernel
theorem cell_run231_s_0 : runs false 0 231 hardWords.contains nearF ((cellPieces 231).take 1) = true := by decide +kernel
theorem cell_run231_s_1 : runs false 0 231 hardWords.contains nearF (((cellPieces 231).drop 1).take 1) = true := by decide +kernel
theorem cell_run232_s_0 : runs false 0 232 hardWords.contains nearF ((cellPieces 232).take 3) = true := by decide +kernel
theorem cell_run232_s_1 : runs false 0 232 hardWords.contains nearF (((cellPieces 232).drop 3).take 1) = true := by decide +kernel
theorem cell_run233_s_0 : runs false 0 233 hardWords.contains nearF ((cellPieces 233).take 3) = true := by decide +kernel
theorem cell_run233_s_1 : runs false 0 233 hardWords.contains nearF (((cellPieces 233).drop 3).take 1) = true := by decide +kernel

end AsIf.K0
