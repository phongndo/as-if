import AsIf.MathCore.BesselKTinyRuns

namespace AsIf.BesselK
open MathCore EFT.Lane Erf
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem tiny_clear256_s_0 : tinySlice 18 33 0 ((scaledPieces 256).take 4) = true := by decide +kernel
theorem tiny_clear257_s_0 : tinySlice 18 33 1 ((scaledPieces 257).take 4) = true := by decide +kernel
theorem tiny_clear258_s_0 : tinySlice 18 33 2 ((scaledPieces 258).take 4) = true := by decide +kernel
theorem tiny_clear259_s_0 : tinySlice 18 33 3 ((scaledPieces 259).take 2) = true := by decide +kernel
theorem tiny_clear260_s_0 : tinySlice 18 33 4 ((scaledPieces 260).take 2) = true := by decide +kernel
theorem tiny_clear261_s_0 : tinySlice 18 33 5 ((scaledPieces 261).take 2) = true := by decide +kernel
theorem tiny_clear262_s_0 : tinySlice 18 33 6 ((scaledPieces 262).take 2) = true := by decide +kernel
theorem tiny_clear263_s_0 : tinySlice 18 33 7 ((scaledPieces 263).take 2) = true := by decide +kernel
theorem tiny_clear264_s_0 : tinySlice 18 34 0 ((scaledPieces 264).take 4) = true := by decide +kernel
theorem tiny_clear265_s_0 : tinySlice 18 34 1 ((scaledPieces 265).take 4) = true := by decide +kernel
theorem tiny_clear266_s_0 : tinySlice 18 34 2 ((scaledPieces 266).take 4) = true := by decide +kernel
theorem tiny_clear267_s_0 : tinySlice 18 34 3 ((scaledPieces 267).take 2) = true := by decide +kernel
theorem tiny_clear268_s_0 : tinySlice 18 34 4 ((scaledPieces 268).take 2) = true := by decide +kernel
theorem tiny_clear269_s_0 : tinySlice 18 34 5 ((scaledPieces 269).take 2) = true := by decide +kernel
theorem tiny_clear270_s_0 : tinySlice 18 34 6 ((scaledPieces 270).take 2) = true := by decide +kernel
theorem tiny_clear271_s_0 : tinySlice 18 34 7 ((scaledPieces 271).take 2) = true := by decide +kernel
theorem tiny_clear272_s_0 : tinySlice 18 35 0 ((scaledPieces 272).take 4) = true := by decide +kernel
theorem tiny_clear273_s_0 : tinySlice 18 35 1 ((scaledPieces 273).take 4) = true := by decide +kernel
theorem tiny_clear274_s_0 : tinySlice 18 35 2 ((scaledPieces 274).take 4) = true := by decide +kernel
theorem tiny_clear275_s_0 : tinySlice 18 35 3 ((scaledPieces 275).take 2) = true := by decide +kernel
theorem tiny_clear276_s_0 : tinySlice 18 35 4 ((scaledPieces 276).take 2) = true := by decide +kernel
theorem tiny_clear277_s_0 : tinySlice 18 35 5 ((scaledPieces 277).take 2) = true := by decide +kernel
theorem tiny_clear278_s_0 : tinySlice 18 35 6 ((scaledPieces 278).take 2) = true := by decide +kernel
theorem tiny_clear279_s_0 : tinySlice 18 35 7 ((scaledPieces 279).take 2) = true := by decide +kernel
theorem tiny_clear280_s_0 : tinySlice 18 36 0 ((scaledPieces 280).take 4) = true := by decide +kernel
theorem tiny_clear281_s_0 : tinySlice 18 36 1 ((scaledPieces 281).take 4) = true := by decide +kernel
theorem tiny_clear282_s_0 : tinySlice 18 36 2 ((scaledPieces 282).take 4) = true := by decide +kernel
theorem tiny_clear283_s_0 : tinySlice 18 36 3 ((scaledPieces 283).take 2) = true := by decide +kernel
theorem tiny_clear284_s_0 : tinySlice 18 36 4 ((scaledPieces 284).take 2) = true := by decide +kernel
theorem tiny_clear285_s_0 : tinySlice 18 36 5 ((scaledPieces 285).take 2) = true := by decide +kernel
theorem tiny_clear286_s_0 : tinySlice 18 36 6 ((scaledPieces 286).take 2) = true := by decide +kernel
theorem tiny_clear287_s_0 : tinySlice 18 36 7 ((scaledPieces 287).take 2) = true := by decide +kernel
theorem tiny_clear288_s_0 : tinySlice 18 37 0 ((scaledPieces 288).take 4) = true := by decide +kernel
theorem tiny_clear289_s_0 : tinySlice 18 37 1 ((scaledPieces 289).take 4) = true := by decide +kernel
theorem tiny_clear290_s_0 : tinySlice 18 37 2 ((scaledPieces 290).take 4) = true := by decide +kernel
theorem tiny_clear291_s_0 : tinySlice 18 37 3 ((scaledPieces 291).take 2) = true := by decide +kernel
theorem tiny_clear292_s_0 : tinySlice 18 37 4 ((scaledPieces 292).take 2) = true := by decide +kernel
theorem tiny_clear293_s_0 : tinySlice 18 37 5 ((scaledPieces 293).take 2) = true := by decide +kernel
theorem tiny_clear294_s_0 : tinySlice 18 37 6 ((scaledPieces 294).take 2) = true := by decide +kernel
theorem tiny_clear295_s_0 : tinySlice 18 37 7 ((scaledPieces 295).take 2) = true := by decide +kernel
theorem tiny_clear296_s_0 : tinySlice 18 38 0 ((scaledPieces 296).take 4) = true := by decide +kernel
theorem tiny_clear297_s_0 : tinySlice 18 38 1 ((scaledPieces 297).take 4) = true := by decide +kernel
theorem tiny_clear298_s_0 : tinySlice 18 38 2 ((scaledPieces 298).take 4) = true := by decide +kernel
theorem tiny_clear299_s_0 : tinySlice 18 38 3 ((scaledPieces 299).take 2) = true := by decide +kernel
theorem tiny_clear300_s_0 : tinySlice 18 38 4 ((scaledPieces 300).take 2) = true := by decide +kernel
theorem tiny_clear301_s_0 : tinySlice 18 38 5 ((scaledPieces 301).take 2) = true := by decide +kernel
theorem tiny_clear302_s_0 : tinySlice 18 38 6 ((scaledPieces 302).take 2) = true := by decide +kernel
theorem tiny_clear303_s_0 : tinySlice 18 38 7 ((scaledPieces 303).take 2) = true := by decide +kernel
theorem tiny_clear304_s_0 : tinySlice 18 39 0 ((scaledPieces 304).take 4) = true := by decide +kernel
theorem tiny_clear305_s_0 : tinySlice 18 39 1 ((scaledPieces 305).take 4) = true := by decide +kernel
theorem tiny_clear306_s_0 : tinySlice 18 39 2 ((scaledPieces 306).take 4) = true := by decide +kernel
theorem tiny_clear307_s_0 : tinySlice 18 39 3 ((scaledPieces 307).take 2) = true := by decide +kernel
theorem tiny_clear308_s_0 : tinySlice 18 39 4 ((scaledPieces 308).take 2) = true := by decide +kernel
theorem tiny_clear309_s_0 : tinySlice 18 39 5 ((scaledPieces 309).take 2) = true := by decide +kernel
theorem tiny_clear310_s_0 : tinySlice 18 39 6 ((scaledPieces 310).take 2) = true := by decide +kernel
theorem tiny_clear311_s_0 : tinySlice 18 39 7 ((scaledPieces 311).take 2) = true := by decide +kernel
theorem tiny_clear312_s_0 : tinySlice 18 40 0 ((scaledPieces 312).take 4) = true := by decide +kernel
theorem tiny_clear313_s_0 : tinySlice 18 40 1 ((scaledPieces 313).take 4) = true := by decide +kernel
theorem tiny_clear314_s_0 : tinySlice 18 40 2 ((scaledPieces 314).take 4) = true := by decide +kernel
theorem tiny_clear315_s_0 : tinySlice 18 40 3 ((scaledPieces 315).take 2) = true := by decide +kernel
theorem tiny_clear316_s_0 : tinySlice 18 40 4 ((scaledPieces 316).take 2) = true := by decide +kernel
theorem tiny_clear317_s_0 : tinySlice 18 40 5 ((scaledPieces 317).take 2) = true := by decide +kernel
theorem tiny_clear318_s_0 : tinySlice 18 40 6 ((scaledPieces 318).take 2) = true := by decide +kernel
theorem tiny_clear319_s_0 : tinySlice 18 40 7 ((scaledPieces 319).take 2) = true := by decide +kernel
theorem tiny_clear320_s_0 : tinySlice 18 41 0 ((scaledPieces 320).take 4) = true := by decide +kernel
theorem tiny_clear321_s_0 : tinySlice 18 41 1 ((scaledPieces 321).take 4) = true := by decide +kernel
theorem tiny_clear322_s_0 : tinySlice 18 41 2 ((scaledPieces 322).take 4) = true := by decide +kernel
theorem tiny_clear323_s_0 : tinySlice 18 41 3 ((scaledPieces 323).take 2) = true := by decide +kernel
theorem tiny_clear324_s_0 : tinySlice 18 41 4 ((scaledPieces 324).take 2) = true := by decide +kernel
theorem tiny_clear325_s_0 : tinySlice 18 41 5 ((scaledPieces 325).take 2) = true := by decide +kernel
theorem tiny_clear326_s_0 : tinySlice 18 41 6 ((scaledPieces 326).take 2) = true := by decide +kernel
theorem tiny_clear327_s_0 : tinySlice 18 41 7 ((scaledPieces 327).take 2) = true := by decide +kernel
theorem tiny_clear328_s_0 : tinySlice 18 42 0 ((scaledPieces 328).take 4) = true := by decide +kernel
theorem tiny_clear329_s_0 : tinySlice 18 42 1 ((scaledPieces 329).take 4) = true := by decide +kernel
theorem tiny_clear330_s_0 : tinySlice 18 42 2 ((scaledPieces 330).take 4) = true := by decide +kernel
theorem tiny_clear331_s_0 : tinySlice 18 42 3 ((scaledPieces 331).take 2) = true := by decide +kernel
theorem tiny_clear332_s_0 : tinySlice 18 42 4 ((scaledPieces 332).take 2) = true := by decide +kernel
theorem tiny_clear333_s_0 : tinySlice 18 42 5 ((scaledPieces 333).take 2) = true := by decide +kernel
theorem tiny_clear334_s_0 : tinySlice 18 42 6 ((scaledPieces 334).take 2) = true := by decide +kernel
theorem tiny_clear335_s_0 : tinySlice 18 42 7 ((scaledPieces 335).take 2) = true := by decide +kernel

end AsIf.BesselK
