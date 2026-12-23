import AsIf.MathCore.BesselKTinyRuns

namespace AsIf.BesselK
open MathCore EFT.Lane Erf
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem tiny_clear0_s_0 : tinySlice 18 1 0 ((scaledPieces 0).take 4) = true := by decide +kernel
theorem tiny_clear1_s_0 : tinySlice 18 1 1 ((scaledPieces 1).take 4) = true := by decide +kernel
theorem tiny_clear2_s_0 : tinySlice 18 1 2 ((scaledPieces 2).take 4) = true := by decide +kernel
theorem tiny_clear3_s_0 : tinySlice 18 1 3 ((scaledPieces 3).take 2) = true := by decide +kernel
theorem tiny_clear4_s_0 : tinySlice 18 1 4 ((scaledPieces 4).take 2) = true := by decide +kernel
theorem tiny_clear5_s_0 : tinySlice 18 1 5 ((scaledPieces 5).take 2) = true := by decide +kernel
theorem tiny_clear6_s_0 : tinySlice 18 1 6 ((scaledPieces 6).take 2) = true := by decide +kernel
theorem tiny_clear7_s_0 : tinySlice 18 1 7 ((scaledPieces 7).take 2) = true := by decide +kernel
theorem tiny_clear8_s_0 : tinySlice 18 2 0 ((scaledPieces 8).take 4) = true := by decide +kernel
theorem tiny_clear9_s_0 : tinySlice 18 2 1 ((scaledPieces 9).take 4) = true := by decide +kernel
theorem tiny_clear10_s_0 : tinySlice 18 2 2 ((scaledPieces 10).take 4) = true := by decide +kernel
theorem tiny_clear11_s_0 : tinySlice 18 2 3 ((scaledPieces 11).take 2) = true := by decide +kernel
theorem tiny_clear12_s_0 : tinySlice 18 2 4 ((scaledPieces 12).take 2) = true := by decide +kernel
theorem tiny_clear13_s_0 : tinySlice 18 2 5 ((scaledPieces 13).take 2) = true := by decide +kernel
theorem tiny_clear14_s_0 : tinySlice 18 2 6 ((scaledPieces 14).take 2) = true := by decide +kernel
theorem tiny_clear15_s_0 : tinySlice 18 2 7 ((scaledPieces 15).take 2) = true := by decide +kernel
theorem tiny_clear16_s_0 : tinySlice 18 3 0 ((scaledPieces 16).take 4) = true := by decide +kernel
theorem tiny_clear17_s_0 : tinySlice 18 3 1 ((scaledPieces 17).take 4) = true := by decide +kernel
theorem tiny_clear18_s_0 : tinySlice 18 3 2 ((scaledPieces 18).take 4) = true := by decide +kernel
theorem tiny_clear19_s_0 : tinySlice 18 3 3 ((scaledPieces 19).take 2) = true := by decide +kernel
theorem tiny_clear20_s_0 : tinySlice 18 3 4 ((scaledPieces 20).take 2) = true := by decide +kernel
theorem tiny_clear21_s_0 : tinySlice 18 3 5 ((scaledPieces 21).take 2) = true := by decide +kernel
theorem tiny_clear22_s_0 : tinySlice 18 3 6 ((scaledPieces 22).take 2) = true := by decide +kernel
theorem tiny_clear23_s_0 : tinySlice 18 3 7 ((scaledPieces 23).take 2) = true := by decide +kernel
theorem tiny_clear24_s_0 : tinySlice 18 4 0 ((scaledPieces 24).take 4) = true := by decide +kernel
theorem tiny_clear25_s_0 : tinySlice 18 4 1 ((scaledPieces 25).take 4) = true := by decide +kernel
theorem tiny_clear26_s_0 : tinySlice 18 4 2 ((scaledPieces 26).take 4) = true := by decide +kernel
theorem tiny_clear27_s_0 : tinySlice 18 4 3 ((scaledPieces 27).take 2) = true := by decide +kernel
theorem tiny_clear28_s_0 : tinySlice 18 4 4 ((scaledPieces 28).take 2) = true := by decide +kernel
theorem tiny_clear29_s_0 : tinySlice 18 4 5 ((scaledPieces 29).take 2) = true := by decide +kernel
theorem tiny_clear30_s_0 : tinySlice 18 4 6 ((scaledPieces 30).take 2) = true := by decide +kernel
theorem tiny_clear31_s_0 : tinySlice 18 4 7 ((scaledPieces 31).take 2) = true := by decide +kernel
theorem tiny_clear32_s_0 : tinySlice 18 5 0 ((scaledPieces 32).take 4) = true := by decide +kernel
theorem tiny_clear33_s_0 : tinySlice 18 5 1 ((scaledPieces 33).take 4) = true := by decide +kernel
theorem tiny_clear34_s_0 : tinySlice 18 5 2 ((scaledPieces 34).take 4) = true := by decide +kernel
theorem tiny_clear35_s_0 : tinySlice 18 5 3 ((scaledPieces 35).take 2) = true := by decide +kernel
theorem tiny_clear36_s_0 : tinySlice 18 5 4 ((scaledPieces 36).take 2) = true := by decide +kernel
theorem tiny_clear37_s_0 : tinySlice 18 5 5 ((scaledPieces 37).take 2) = true := by decide +kernel
theorem tiny_clear38_s_0 : tinySlice 18 5 6 ((scaledPieces 38).take 2) = true := by decide +kernel
theorem tiny_clear39_s_0 : tinySlice 18 5 7 ((scaledPieces 39).take 2) = true := by decide +kernel
theorem tiny_clear40_s_0 : tinySlice 18 6 0 ((scaledPieces 40).take 4) = true := by decide +kernel
theorem tiny_clear41_s_0 : tinySlice 18 6 1 ((scaledPieces 41).take 4) = true := by decide +kernel
theorem tiny_clear42_s_0 : tinySlice 18 6 2 ((scaledPieces 42).take 4) = true := by decide +kernel
theorem tiny_clear43_s_0 : tinySlice 18 6 3 ((scaledPieces 43).take 2) = true := by decide +kernel
theorem tiny_clear44_s_0 : tinySlice 18 6 4 ((scaledPieces 44).take 2) = true := by decide +kernel
theorem tiny_clear45_s_0 : tinySlice 18 6 5 ((scaledPieces 45).take 2) = true := by decide +kernel
theorem tiny_clear46_s_0 : tinySlice 18 6 6 ((scaledPieces 46).take 2) = true := by decide +kernel
theorem tiny_clear47_s_0 : tinySlice 18 6 7 ((scaledPieces 47).take 2) = true := by decide +kernel
theorem tiny_clear48_s_0 : tinySlice 18 7 0 ((scaledPieces 48).take 4) = true := by decide +kernel
theorem tiny_clear49_s_0 : tinySlice 18 7 1 ((scaledPieces 49).take 4) = true := by decide +kernel
theorem tiny_clear50_s_0 : tinySlice 18 7 2 ((scaledPieces 50).take 4) = true := by decide +kernel
theorem tiny_clear51_s_0 : tinySlice 18 7 3 ((scaledPieces 51).take 2) = true := by decide +kernel
theorem tiny_clear52_s_0 : tinySlice 18 7 4 ((scaledPieces 52).take 2) = true := by decide +kernel
theorem tiny_clear53_s_0 : tinySlice 18 7 5 ((scaledPieces 53).take 2) = true := by decide +kernel
theorem tiny_clear54_s_0 : tinySlice 18 7 6 ((scaledPieces 54).take 2) = true := by decide +kernel
theorem tiny_clear55_s_0 : tinySlice 18 7 7 ((scaledPieces 55).take 2) = true := by decide +kernel
theorem tiny_clear56_s_0 : tinySlice 18 8 0 ((scaledPieces 56).take 4) = true := by decide +kernel
theorem tiny_clear57_s_0 : tinySlice 18 8 1 ((scaledPieces 57).take 4) = true := by decide +kernel
theorem tiny_clear58_s_0 : tinySlice 18 8 2 ((scaledPieces 58).take 4) = true := by decide +kernel
theorem tiny_clear59_s_0 : tinySlice 18 8 3 ((scaledPieces 59).take 2) = true := by decide +kernel
theorem tiny_clear60_s_0 : tinySlice 18 8 4 ((scaledPieces 60).take 2) = true := by decide +kernel
theorem tiny_clear61_s_0 : tinySlice 18 8 5 ((scaledPieces 61).take 2) = true := by decide +kernel
theorem tiny_clear62_s_0 : tinySlice 18 8 6 ((scaledPieces 62).take 2) = true := by decide +kernel
theorem tiny_clear63_s_0 : tinySlice 18 8 7 ((scaledPieces 63).take 2) = true := by decide +kernel
theorem tiny_clear64_s_0 : tinySlice 18 9 0 ((scaledPieces 64).take 4) = true := by decide +kernel
theorem tiny_clear65_s_0 : tinySlice 18 9 1 ((scaledPieces 65).take 4) = true := by decide +kernel
theorem tiny_clear66_s_0 : tinySlice 18 9 2 ((scaledPieces 66).take 4) = true := by decide +kernel
theorem tiny_clear67_s_0 : tinySlice 18 9 3 ((scaledPieces 67).take 2) = true := by decide +kernel
theorem tiny_clear68_s_0 : tinySlice 18 9 4 ((scaledPieces 68).take 2) = true := by decide +kernel
theorem tiny_clear69_s_0 : tinySlice 18 9 5 ((scaledPieces 69).take 2) = true := by decide +kernel
theorem tiny_clear70_s_0 : tinySlice 18 9 6 ((scaledPieces 70).take 2) = true := by decide +kernel
theorem tiny_clear71_s_0 : tinySlice 18 9 7 ((scaledPieces 71).take 2) = true := by decide +kernel
theorem tiny_clear72_s_0 : tinySlice 18 10 0 ((scaledPieces 72).take 4) = true := by decide +kernel
theorem tiny_clear73_s_0 : tinySlice 18 10 1 ((scaledPieces 73).take 4) = true := by decide +kernel
theorem tiny_clear74_s_0 : tinySlice 18 10 2 ((scaledPieces 74).take 4) = true := by decide +kernel
theorem tiny_clear75_s_0 : tinySlice 18 10 3 ((scaledPieces 75).take 2) = true := by decide +kernel
theorem tiny_clear76_s_0 : tinySlice 18 10 4 ((scaledPieces 76).take 2) = true := by decide +kernel
theorem tiny_clear77_s_0 : tinySlice 18 10 5 ((scaledPieces 77).take 2) = true := by decide +kernel
theorem tiny_clear78_s_0 : tinySlice 18 10 6 ((scaledPieces 78).take 2) = true := by decide +kernel
theorem tiny_clear79_s_0 : tinySlice 18 10 7 ((scaledPieces 79).take 2) = true := by decide +kernel
theorem tiny_clear80_s_0 : tinySlice 18 11 0 ((scaledPieces 80).take 4) = true := by decide +kernel
theorem tiny_clear81_s_0 : tinySlice 18 11 1 ((scaledPieces 81).take 4) = true := by decide +kernel
theorem tiny_clear82_s_0 : tinySlice 18 11 2 ((scaledPieces 82).take 4) = true := by decide +kernel
theorem tiny_clear83_s_0 : tinySlice 18 11 3 ((scaledPieces 83).take 2) = true := by decide +kernel
theorem tiny_clear84_s_0 : tinySlice 18 11 4 ((scaledPieces 84).take 2) = true := by decide +kernel
theorem tiny_clear85_s_0 : tinySlice 18 11 5 ((scaledPieces 85).take 2) = true := by decide +kernel
theorem tiny_clear86_s_0 : tinySlice 18 11 6 ((scaledPieces 86).take 2) = true := by decide +kernel

end AsIf.BesselK
