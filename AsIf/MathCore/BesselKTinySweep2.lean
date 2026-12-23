import AsIf.MathCore.BesselKTinyRuns

namespace AsIf.BesselK
open MathCore EFT.Lane Erf
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem tiny_clear87_s_0 : tinySlice 18 11 7 ((scaledPieces 87).take 2) = true := by decide +kernel
theorem tiny_clear88_s_0 : tinySlice 18 12 0 ((scaledPieces 88).take 4) = true := by decide +kernel
theorem tiny_clear89_s_0 : tinySlice 18 12 1 ((scaledPieces 89).take 4) = true := by decide +kernel
theorem tiny_clear90_s_0 : tinySlice 18 12 2 ((scaledPieces 90).take 4) = true := by decide +kernel
theorem tiny_clear91_s_0 : tinySlice 18 12 3 ((scaledPieces 91).take 2) = true := by decide +kernel
theorem tiny_clear92_s_0 : tinySlice 18 12 4 ((scaledPieces 92).take 2) = true := by decide +kernel
theorem tiny_clear93_s_0 : tinySlice 18 12 5 ((scaledPieces 93).take 2) = true := by decide +kernel
theorem tiny_clear94_s_0 : tinySlice 18 12 6 ((scaledPieces 94).take 2) = true := by decide +kernel
theorem tiny_clear95_s_0 : tinySlice 18 12 7 ((scaledPieces 95).take 2) = true := by decide +kernel
theorem tiny_clear96_s_0 : tinySlice 18 13 0 ((scaledPieces 96).take 4) = true := by decide +kernel
theorem tiny_clear97_s_0 : tinySlice 18 13 1 ((scaledPieces 97).take 4) = true := by decide +kernel
theorem tiny_clear98_s_0 : tinySlice 18 13 2 ((scaledPieces 98).take 4) = true := by decide +kernel
theorem tiny_clear99_s_0 : tinySlice 18 13 3 ((scaledPieces 99).take 2) = true := by decide +kernel
theorem tiny_clear100_s_0 : tinySlice 18 13 4 ((scaledPieces 100).take 2) = true := by decide +kernel
theorem tiny_clear101_s_0 : tinySlice 18 13 5 ((scaledPieces 101).take 2) = true := by decide +kernel
theorem tiny_clear102_s_0 : tinySlice 18 13 6 ((scaledPieces 102).take 2) = true := by decide +kernel
theorem tiny_clear103_s_0 : tinySlice 18 13 7 ((scaledPieces 103).take 2) = true := by decide +kernel
theorem tiny_clear104_s_0 : tinySlice 18 14 0 ((scaledPieces 104).take 4) = true := by decide +kernel
theorem tiny_clear105_s_0 : tinySlice 18 14 1 ((scaledPieces 105).take 4) = true := by decide +kernel
theorem tiny_clear106_s_0 : tinySlice 18 14 2 ((scaledPieces 106).take 4) = true := by decide +kernel
theorem tiny_clear107_s_0 : tinySlice 18 14 3 ((scaledPieces 107).take 2) = true := by decide +kernel
theorem tiny_clear108_s_0 : tinySlice 18 14 4 ((scaledPieces 108).take 2) = true := by decide +kernel
theorem tiny_clear109_s_0 : tinySlice 18 14 5 ((scaledPieces 109).take 2) = true := by decide +kernel
theorem tiny_clear110_s_0 : tinySlice 18 14 6 ((scaledPieces 110).take 2) = true := by decide +kernel
theorem tiny_clear111_s_0 : tinySlice 18 14 7 ((scaledPieces 111).take 2) = true := by decide +kernel
theorem tiny_clear112_s_0 : tinySlice 18 15 0 ((scaledPieces 112).take 4) = true := by decide +kernel
theorem tiny_clear113_s_0 : tinySlice 18 15 1 ((scaledPieces 113).take 4) = true := by decide +kernel
theorem tiny_clear114_s_0 : tinySlice 18 15 2 ((scaledPieces 114).take 4) = true := by decide +kernel
theorem tiny_clear115_s_0 : tinySlice 18 15 3 ((scaledPieces 115).take 2) = true := by decide +kernel
theorem tiny_clear116_s_0 : tinySlice 18 15 4 ((scaledPieces 116).take 2) = true := by decide +kernel
theorem tiny_clear117_s_0 : tinySlice 18 15 5 ((scaledPieces 117).take 2) = true := by decide +kernel
theorem tiny_clear118_s_0 : tinySlice 18 15 6 ((scaledPieces 118).take 2) = true := by decide +kernel
theorem tiny_clear119_s_0 : tinySlice 18 15 7 ((scaledPieces 119).take 2) = true := by decide +kernel
theorem tiny_clear120_s_0 : tinySlice 18 16 0 ((scaledPieces 120).take 4) = true := by decide +kernel
theorem tiny_clear121_s_0 : tinySlice 18 16 1 ((scaledPieces 121).take 4) = true := by decide +kernel
theorem tiny_clear122_s_0 : tinySlice 18 16 2 ((scaledPieces 122).take 4) = true := by decide +kernel
theorem tiny_clear123_s_0 : tinySlice 18 16 3 ((scaledPieces 123).take 2) = true := by decide +kernel
theorem tiny_clear124_s_0 : tinySlice 18 16 4 ((scaledPieces 124).take 2) = true := by decide +kernel
theorem tiny_clear125_s_0 : tinySlice 18 16 5 ((scaledPieces 125).take 2) = true := by decide +kernel
theorem tiny_clear126_s_0 : tinySlice 18 16 6 ((scaledPieces 126).take 2) = true := by decide +kernel
theorem tiny_clear127_s_0 : tinySlice 18 16 7 ((scaledPieces 127).take 2) = true := by decide +kernel
theorem tiny_clear128_s_0 : tinySlice 18 17 0 ((scaledPieces 128).take 4) = true := by decide +kernel
theorem tiny_clear129_s_0 : tinySlice 18 17 1 ((scaledPieces 129).take 4) = true := by decide +kernel
theorem tiny_clear130_s_0 : tinySlice 18 17 2 ((scaledPieces 130).take 4) = true := by decide +kernel
theorem tiny_clear131_s_0 : tinySlice 18 17 3 ((scaledPieces 131).take 2) = true := by decide +kernel
theorem tiny_clear132_s_0 : tinySlice 18 17 4 ((scaledPieces 132).take 2) = true := by decide +kernel
theorem tiny_clear133_s_0 : tinySlice 18 17 5 ((scaledPieces 133).take 2) = true := by decide +kernel
theorem tiny_clear134_s_0 : tinySlice 18 17 6 ((scaledPieces 134).take 2) = true := by decide +kernel
theorem tiny_clear135_s_0 : tinySlice 18 17 7 ((scaledPieces 135).take 2) = true := by decide +kernel
theorem tiny_clear136_s_0 : tinySlice 18 18 0 ((scaledPieces 136).take 4) = true := by decide +kernel
theorem tiny_clear137_s_0 : tinySlice 18 18 1 ((scaledPieces 137).take 4) = true := by decide +kernel
theorem tiny_clear138_s_0 : tinySlice 18 18 2 ((scaledPieces 138).take 4) = true := by decide +kernel
theorem tiny_clear139_s_0 : tinySlice 18 18 3 ((scaledPieces 139).take 2) = true := by decide +kernel
theorem tiny_clear140_s_0 : tinySlice 18 18 4 ((scaledPieces 140).take 2) = true := by decide +kernel
theorem tiny_clear141_s_0 : tinySlice 18 18 5 ((scaledPieces 141).take 2) = true := by decide +kernel
theorem tiny_clear142_s_0 : tinySlice 18 18 6 ((scaledPieces 142).take 2) = true := by decide +kernel
theorem tiny_clear143_s_0 : tinySlice 18 18 7 ((scaledPieces 143).take 2) = true := by decide +kernel
theorem tiny_clear144_s_0 : tinySlice 18 19 0 ((scaledPieces 144).take 4) = true := by decide +kernel
theorem tiny_clear145_s_0 : tinySlice 18 19 1 ((scaledPieces 145).take 4) = true := by decide +kernel
theorem tiny_clear146_s_0 : tinySlice 18 19 2 ((scaledPieces 146).take 4) = true := by decide +kernel
theorem tiny_clear147_s_0 : tinySlice 18 19 3 ((scaledPieces 147).take 2) = true := by decide +kernel
theorem tiny_clear148_s_0 : tinySlice 18 19 4 ((scaledPieces 148).take 2) = true := by decide +kernel
theorem tiny_clear149_s_0 : tinySlice 18 19 5 ((scaledPieces 149).take 2) = true := by decide +kernel
theorem tiny_clear150_s_0 : tinySlice 18 19 6 ((scaledPieces 150).take 2) = true := by decide +kernel
theorem tiny_clear151_s_0 : tinySlice 18 19 7 ((scaledPieces 151).take 2) = true := by decide +kernel
theorem tiny_clear152_s_0 : tinySlice 18 20 0 ((scaledPieces 152).take 4) = true := by decide +kernel
theorem tiny_clear153_s_0 : tinySlice 18 20 1 ((scaledPieces 153).take 4) = true := by decide +kernel
theorem tiny_clear154_s_0 : tinySlice 18 20 2 ((scaledPieces 154).take 4) = true := by decide +kernel
theorem tiny_clear155_s_0 : tinySlice 18 20 3 ((scaledPieces 155).take 2) = true := by decide +kernel
theorem tiny_clear156_s_0 : tinySlice 18 20 4 ((scaledPieces 156).take 2) = true := by decide +kernel
theorem tiny_clear157_s_0 : tinySlice 18 20 5 ((scaledPieces 157).take 2) = true := by decide +kernel
theorem tiny_clear158_s_0 : tinySlice 18 20 6 ((scaledPieces 158).take 2) = true := by decide +kernel
theorem tiny_clear159_s_0 : tinySlice 18 20 7 ((scaledPieces 159).take 2) = true := by decide +kernel
theorem tiny_clear160_s_0 : tinySlice 18 21 0 ((scaledPieces 160).take 4) = true := by decide +kernel
theorem tiny_clear161_s_0 : tinySlice 18 21 1 ((scaledPieces 161).take 4) = true := by decide +kernel
theorem tiny_clear162_s_0 : tinySlice 18 21 2 ((scaledPieces 162).take 4) = true := by decide +kernel
theorem tiny_clear163_s_0 : tinySlice 18 21 3 ((scaledPieces 163).take 2) = true := by decide +kernel
theorem tiny_clear164_s_0 : tinySlice 18 21 4 ((scaledPieces 164).take 2) = true := by decide +kernel
theorem tiny_clear165_s_0 : tinySlice 18 21 5 ((scaledPieces 165).take 2) = true := by decide +kernel
theorem tiny_clear166_s_0 : tinySlice 18 21 6 ((scaledPieces 166).take 2) = true := by decide +kernel
theorem tiny_clear167_s_0 : tinySlice 18 21 7 ((scaledPieces 167).take 2) = true := by decide +kernel
theorem tiny_clear168_s_0 : tinySlice 18 22 0 ((scaledPieces 168).take 4) = true := by decide +kernel

end AsIf.BesselK
