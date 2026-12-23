import AsIf.MathCore.K0Runs

namespace AsIf.K0
open MathCore EFT.Lane BesselK
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem cell_run256_s_0 : runs false 0 256 hardWords.contains nearF ((cellPieces 256).take 4) = true := by decide +kernel
theorem cell_run257_s_0 : runs false 0 257 hardWords.contains nearF ((cellPieces 257).take 3) = true := by decide +kernel
theorem cell_run257_s_1 : runs false 0 257 hardWords.contains nearF (((cellPieces 257).drop 3).take 1) = true := by decide +kernel
theorem cell_run258_s_0 : runs false 0 258 hardWords.contains nearF ((cellPieces 258).take 4) = true := by decide +kernel
theorem cell_run259_s_0 : runs false 0 259 hardWords.contains nearF ((cellPieces 259).take 4) = true := by decide +kernel
theorem cell_run260_s_0 : runs false 0 260 hardWords.contains nearF ((cellPieces 260).take 4) = true := by decide +kernel
theorem cell_run261_s_0 : runs false 0 261 hardWords.contains nearF ((cellPieces 261).take 2) = true := by decide +kernel
theorem cell_run262_s_0 : runs false 0 262 hardWords.contains nearF ((cellPieces 262).take 2) = true := by decide +kernel
theorem cell_run263_s_0 : runs false 0 263 hardWords.contains nearF ((cellPieces 263).take 2) = true := by decide +kernel
theorem cell_run264_s_0 : runs false 0 264 hardWords.contains nearF ((cellPieces 264).take 4) = true := by decide +kernel
theorem cell_run265_s_0 : runs false 0 265 hardWords.contains nearF ((cellPieces 265).take 3) = true := by decide +kernel
theorem cell_run265_s_1 : runs false 0 265 hardWords.contains nearF (((cellPieces 265).drop 3).take 1) = true := by decide +kernel
theorem cell_run266_s_0 : runs false 0 266 hardWords.contains nearF ((cellPieces 266).take 4) = true := by decide +kernel
theorem cell_run267_s_0 : runs false 0 267 hardWords.contains nearF ((cellPieces 267).take 4) = true := by decide +kernel
theorem cell_run268_s_0 : runs false 0 268 hardWords.contains nearF ((cellPieces 268).take 4) = true := by decide +kernel
theorem cell_run269_s_0 : runs false 0 269 hardWords.contains nearF ((cellPieces 269).take 2) = true := by decide +kernel
theorem cell_run270_s_0 : runs false 0 270 hardWords.contains nearF ((cellPieces 270).take 1) = true := by decide +kernel
theorem cell_run270_s_1 : runs false 0 270 hardWords.contains nearF (((cellPieces 270).drop 1).take 1) = true := by decide +kernel
theorem cell_run271_s_0 : runs false 0 271 hardWords.contains nearF ((cellPieces 271).take 2) = true := by decide +kernel
theorem cell_run272_s_0 : runs false 0 272 hardWords.contains nearF ((cellPieces 272).take 4) = true := by decide +kernel
theorem cell_run273_s_0 : runs false 0 273 hardWords.contains nearF ((cellPieces 273).take 4) = true := by decide +kernel
theorem cell_run274_s_0 : runs false 0 274 hardWords.contains nearF ((cellPieces 274).take 4) = true := by decide +kernel
theorem cell_run275_s_0 : runs false 0 275 hardWords.contains nearF ((cellPieces 275).take 4) = true := by decide +kernel
theorem cell_run276_s_0 : runs false 0 276 hardWords.contains nearF ((cellPieces 276).take 4) = true := by decide +kernel
theorem cell_run277_s_0 : runs false 0 277 hardWords.contains nearF ((cellPieces 277).take 1) = true := by decide +kernel
theorem cell_run277_s_1 : runs false 0 277 hardWords.contains nearF (((cellPieces 277).drop 1).take 1) = true := by decide +kernel
theorem cell_run278_s_0 : runs false 0 278 hardWords.contains nearF ((cellPieces 278).take 2) = true := by decide +kernel
theorem cell_run279_s_0 : runs false 0 279 hardWords.contains nearF ((cellPieces 279).take 2) = true := by decide +kernel
theorem cell_run280_s_0 : runs false 0 280 hardWords.contains nearF ((cellPieces 280).take 4) = true := by decide +kernel
theorem cell_run281_s_0 : runs false 0 281 hardWords.contains nearF ((cellPieces 281).take 4) = true := by decide +kernel
theorem cell_run282_s_0 : runs false 0 282 hardWords.contains nearF ((cellPieces 282).take 4) = true := by decide +kernel

end AsIf.K0
