import AsIf.MathCore.BesselKTinyRuns

namespace AsIf.BesselK
open MathCore EFT.Lane Erf
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem tiny_clear169_s_0 : tinySlice 18 22 1 ((scaledPieces 169).take 4) = true := by decide +kernel
theorem tiny_clear170_s_0 : tinySlice 18 22 2 ((scaledPieces 170).take 4) = true := by decide +kernel
theorem tiny_clear171_s_0 : tinySlice 18 22 3 ((scaledPieces 171).take 2) = true := by decide +kernel
theorem tiny_clear172_s_0 : tinySlice 18 22 4 ((scaledPieces 172).take 2) = true := by decide +kernel
theorem tiny_clear173_s_0 : tinySlice 18 22 5 ((scaledPieces 173).take 2) = true := by decide +kernel
theorem tiny_clear174_s_0 : tinySlice 18 22 6 ((scaledPieces 174).take 2) = true := by decide +kernel
theorem tiny_clear175_s_0 : tinySlice 18 22 7 ((scaledPieces 175).take 2) = true := by decide +kernel
theorem tiny_clear176_s_0 : tinySlice 18 23 0 ((scaledPieces 176).take 4) = true := by decide +kernel
theorem tiny_clear177_s_0 : tinySlice 18 23 1 ((scaledPieces 177).take 4) = true := by decide +kernel
theorem tiny_clear178_s_0 : tinySlice 18 23 2 ((scaledPieces 178).take 4) = true := by decide +kernel
theorem tiny_clear179_s_0 : tinySlice 18 23 3 ((scaledPieces 179).take 2) = true := by decide +kernel
theorem tiny_clear180_s_0 : tinySlice 18 23 4 ((scaledPieces 180).take 2) = true := by decide +kernel
theorem tiny_clear181_s_0 : tinySlice 18 23 5 ((scaledPieces 181).take 2) = true := by decide +kernel
theorem tiny_clear182_s_0 : tinySlice 18 23 6 ((scaledPieces 182).take 2) = true := by decide +kernel
theorem tiny_clear183_s_0 : tinySlice 18 23 7 ((scaledPieces 183).take 2) = true := by decide +kernel
theorem tiny_clear184_s_0 : tinySlice 18 24 0 ((scaledPieces 184).take 4) = true := by decide +kernel
theorem tiny_clear185_s_0 : tinySlice 18 24 1 ((scaledPieces 185).take 4) = true := by decide +kernel
theorem tiny_clear186_s_0 : tinySlice 18 24 2 ((scaledPieces 186).take 4) = true := by decide +kernel
theorem tiny_clear187_s_0 : tinySlice 18 24 3 ((scaledPieces 187).take 2) = true := by decide +kernel
theorem tiny_clear188_s_0 : tinySlice 18 24 4 ((scaledPieces 188).take 2) = true := by decide +kernel
theorem tiny_clear189_s_0 : tinySlice 18 24 5 ((scaledPieces 189).take 2) = true := by decide +kernel
theorem tiny_clear190_s_0 : tinySlice 18 24 6 ((scaledPieces 190).take 2) = true := by decide +kernel
theorem tiny_clear191_s_0 : tinySlice 18 24 7 ((scaledPieces 191).take 2) = true := by decide +kernel
theorem tiny_clear192_s_0 : tinySlice 18 25 0 ((scaledPieces 192).take 4) = true := by decide +kernel
theorem tiny_clear193_s_0 : tinySlice 18 25 1 ((scaledPieces 193).take 4) = true := by decide +kernel
theorem tiny_clear194_s_0 : tinySlice 18 25 2 ((scaledPieces 194).take 4) = true := by decide +kernel
theorem tiny_clear195_s_0 : tinySlice 18 25 3 ((scaledPieces 195).take 2) = true := by decide +kernel
theorem tiny_clear196_s_0 : tinySlice 18 25 4 ((scaledPieces 196).take 2) = true := by decide +kernel
theorem tiny_clear197_s_0 : tinySlice 18 25 5 ((scaledPieces 197).take 2) = true := by decide +kernel
theorem tiny_clear198_s_0 : tinySlice 18 25 6 ((scaledPieces 198).take 2) = true := by decide +kernel
theorem tiny_clear199_s_0 : tinySlice 18 25 7 ((scaledPieces 199).take 2) = true := by decide +kernel
theorem tiny_clear200_s_0 : tinySlice 18 26 0 ((scaledPieces 200).take 4) = true := by decide +kernel
theorem tiny_clear201_s_0 : tinySlice 18 26 1 ((scaledPieces 201).take 4) = true := by decide +kernel
theorem tiny_clear202_s_0 : tinySlice 18 26 2 ((scaledPieces 202).take 4) = true := by decide +kernel
theorem tiny_clear203_s_0 : tinySlice 18 26 3 ((scaledPieces 203).take 2) = true := by decide +kernel
theorem tiny_clear204_s_0 : tinySlice 18 26 4 ((scaledPieces 204).take 2) = true := by decide +kernel
theorem tiny_clear205_s_0 : tinySlice 18 26 5 ((scaledPieces 205).take 2) = true := by decide +kernel
theorem tiny_clear206_s_0 : tinySlice 18 26 6 ((scaledPieces 206).take 2) = true := by decide +kernel
theorem tiny_clear207_s_0 : tinySlice 18 26 7 ((scaledPieces 207).take 2) = true := by decide +kernel
theorem tiny_clear208_s_0 : tinySlice 18 27 0 ((scaledPieces 208).take 4) = true := by decide +kernel
theorem tiny_clear209_s_0 : tinySlice 18 27 1 ((scaledPieces 209).take 4) = true := by decide +kernel
theorem tiny_clear210_s_0 : tinySlice 18 27 2 ((scaledPieces 210).take 4) = true := by decide +kernel
theorem tiny_clear211_s_0 : tinySlice 18 27 3 ((scaledPieces 211).take 2) = true := by decide +kernel
theorem tiny_clear212_s_0 : tinySlice 18 27 4 ((scaledPieces 212).take 2) = true := by decide +kernel
theorem tiny_clear213_s_0 : tinySlice 18 27 5 ((scaledPieces 213).take 2) = true := by decide +kernel
theorem tiny_clear214_s_0 : tinySlice 18 27 6 ((scaledPieces 214).take 2) = true := by decide +kernel
theorem tiny_clear215_s_0 : tinySlice 18 27 7 ((scaledPieces 215).take 2) = true := by decide +kernel
theorem tiny_clear216_s_0 : tinySlice 18 28 0 ((scaledPieces 216).take 4) = true := by decide +kernel
theorem tiny_clear217_s_0 : tinySlice 18 28 1 ((scaledPieces 217).take 4) = true := by decide +kernel
theorem tiny_clear218_s_0 : tinySlice 18 28 2 ((scaledPieces 218).take 4) = true := by decide +kernel
theorem tiny_clear219_s_0 : tinySlice 18 28 3 ((scaledPieces 219).take 2) = true := by decide +kernel
theorem tiny_clear220_s_0 : tinySlice 18 28 4 ((scaledPieces 220).take 2) = true := by decide +kernel
theorem tiny_clear221_s_0 : tinySlice 18 28 5 ((scaledPieces 221).take 2) = true := by decide +kernel
theorem tiny_clear222_s_0 : tinySlice 18 28 6 ((scaledPieces 222).take 2) = true := by decide +kernel
theorem tiny_clear223_s_0 : tinySlice 18 28 7 ((scaledPieces 223).take 2) = true := by decide +kernel
theorem tiny_clear224_s_0 : tinySlice 18 29 0 ((scaledPieces 224).take 4) = true := by decide +kernel
theorem tiny_clear225_s_0 : tinySlice 18 29 1 ((scaledPieces 225).take 4) = true := by decide +kernel
theorem tiny_clear226_s_0 : tinySlice 18 29 2 ((scaledPieces 226).take 4) = true := by decide +kernel
theorem tiny_clear227_s_0 : tinySlice 18 29 3 ((scaledPieces 227).take 2) = true := by decide +kernel
theorem tiny_clear228_s_0 : tinySlice 18 29 4 ((scaledPieces 228).take 2) = true := by decide +kernel
theorem tiny_clear229_s_0 : tinySlice 18 29 5 ((scaledPieces 229).take 2) = true := by decide +kernel
theorem tiny_clear230_s_0 : tinySlice 18 29 6 ((scaledPieces 230).take 2) = true := by decide +kernel
theorem tiny_clear231_s_0 : tinySlice 18 29 7 ((scaledPieces 231).take 2) = true := by decide +kernel
theorem tiny_clear232_s_0 : tinySlice 18 30 0 ((scaledPieces 232).take 4) = true := by decide +kernel
theorem tiny_clear233_s_0 : tinySlice 18 30 1 ((scaledPieces 233).take 4) = true := by decide +kernel
theorem tiny_clear234_s_0 : tinySlice 18 30 2 ((scaledPieces 234).take 4) = true := by decide +kernel
theorem tiny_clear235_s_0 : tinySlice 18 30 3 ((scaledPieces 235).take 2) = true := by decide +kernel
theorem tiny_clear236_s_0 : tinySlice 18 30 4 ((scaledPieces 236).take 2) = true := by decide +kernel
theorem tiny_clear237_s_0 : tinySlice 18 30 5 ((scaledPieces 237).take 2) = true := by decide +kernel
theorem tiny_clear238_s_0 : tinySlice 18 30 6 ((scaledPieces 238).take 2) = true := by decide +kernel
theorem tiny_clear239_s_0 : tinySlice 18 30 7 ((scaledPieces 239).take 2) = true := by decide +kernel
theorem tiny_clear240_s_0 : tinySlice 18 31 0 ((scaledPieces 240).take 4) = true := by decide +kernel
theorem tiny_clear241_s_0 : tinySlice 18 31 1 ((scaledPieces 241).take 4) = true := by decide +kernel
theorem tiny_clear242_s_0 : tinySlice 18 31 2 ((scaledPieces 242).take 4) = true := by decide +kernel
theorem tiny_clear243_s_0 : tinySlice 18 31 3 ((scaledPieces 243).take 2) = true := by decide +kernel
theorem tiny_clear244_s_0 : tinySlice 18 31 4 ((scaledPieces 244).take 2) = true := by decide +kernel
theorem tiny_clear245_s_0 : tinySlice 18 31 5 ((scaledPieces 245).take 2) = true := by decide +kernel
theorem tiny_clear246_s_0 : tinySlice 18 31 6 ((scaledPieces 246).take 2) = true := by decide +kernel
theorem tiny_clear247_s_0 : tinySlice 18 31 7 ((scaledPieces 247).take 2) = true := by decide +kernel
theorem tiny_clear248_s_0 : tinySlice 18 32 0 ((scaledPieces 248).take 4) = true := by decide +kernel
theorem tiny_clear249_s_0 : tinySlice 18 32 1 ((scaledPieces 249).take 4) = true := by decide +kernel
theorem tiny_clear250_s_0 : tinySlice 18 32 2 ((scaledPieces 250).take 4) = true := by decide +kernel
theorem tiny_clear251_s_0 : tinySlice 18 32 3 ((scaledPieces 251).take 2) = true := by decide +kernel
theorem tiny_clear252_s_0 : tinySlice 18 32 4 ((scaledPieces 252).take 2) = true := by decide +kernel
theorem tiny_clear253_s_0 : tinySlice 18 32 5 ((scaledPieces 253).take 2) = true := by decide +kernel
theorem tiny_clear254_s_0 : tinySlice 18 32 6 ((scaledPieces 254).take 2) = true := by decide +kernel
theorem tiny_clear255_s_0 : tinySlice 18 32 7 ((scaledPieces 255).take 2) = true := by decide +kernel

end AsIf.BesselK
