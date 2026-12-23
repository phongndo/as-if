import AsIf.MathCore.I0eRuns

namespace AsIf.I0e
open BesselI
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem small_slice130_0 : cellLanes 146 5 15 83 (smallSlice 0 130 ((smallPieces 130).take 1)) = true := by decide +kernel
theorem small_slice130_1 : cellLanes 146 5 15 83 (smallSlice 0 130 (((smallPieces 130).drop 1).take 1)) = true := by decide +kernel
theorem small_slice130_2 : cellLanes 146 5 15 83 (smallSlice 0 130 (((smallPieces 130).drop 2).take 1)) = true := by decide +kernel
theorem small_slice130_3 : cellLanes 146 5 15 83 (smallSlice 0 130 (((smallPieces 130).drop 3).take 1)) = true := by decide +kernel
theorem wide_slice0_0 : cellLanes 138 5 14 79 (wideSlice 0 0 ((widePieces 0).take 1)) = true := by decide +kernel
theorem wide_slice1_0 : cellLanes 138 5 14 79 (wideSlice 0 1 ((widePieces 1).take 1)) = true := by decide +kernel
theorem wide_slice2_0 : cellLanes 138 5 14 79 (wideSlice 0 2 ((widePieces 2).take 2)) = true := by decide +kernel
theorem wide_slice3_0 : cellLanes 146 5 15 83 (wideSlice 0 3 ((widePieces 3).take 1)) = true := by decide +kernel
theorem wide_slice4_0 : cellLanes 146 5 15 83 (wideSlice 0 4 ((widePieces 4).take 1)) = true := by decide +kernel
theorem wide_slice5_0 : cellLanes 146 5 15 83 (wideSlice 0 5 ((widePieces 5).take 1)) = true := by decide +kernel
theorem wide_slice6_0 : cellLanes 146 5 15 83 (wideSlice 0 6 ((widePieces 6).take 1)) = true := by decide +kernel
theorem wide_slice7_0 : cellLanes 146 5 15 83 (wideSlice 0 7 ((widePieces 7).take 1)) = true := by decide +kernel
theorem wide_slice8_0 : cellLanes 138 5 14 79 (wideSlice 0 8 ((widePieces 8).take 1)) = true := by decide +kernel
theorem wide_slice9_0 : cellLanes 138 5 14 79 (wideSlice 0 9 ((widePieces 9).take 1)) = true := by decide +kernel
theorem wide_slice10_0 : cellLanes 138 5 14 79 (wideSlice 0 10 ((widePieces 10).take 1)) = true := by decide +kernel
theorem wide_slice11_0 : cellLanes 146 5 15 83 (wideSlice 0 11 ((widePieces 11).take 1)) = true := by decide +kernel
theorem wide_slice12_0 : cellLanes 146 5 15 83 (wideSlice 0 12 ((widePieces 12).take 1)) = true := by decide +kernel
theorem wide_slice13_0 : cellLanes 146 5 15 83 (wideSlice 0 13 ((widePieces 13).take 1)) = true := by decide +kernel
theorem wide_slice14_0 : cellLanes 146 5 15 83 (wideSlice 0 14 ((widePieces 14).take 1)) = true := by decide +kernel
theorem wide_slice15_0 : cellLanes 146 5 15 83 (wideSlice 0 15 ((widePieces 15).take 1)) = true := by decide +kernel
theorem wide_slice16_0 : cellLanes 138 5 14 79 (wideSlice 0 16 ((widePieces 16).take 1)) = true := by decide +kernel
theorem wide_slice17_0 : cellLanes 138 5 14 79 (wideSlice 0 17 ((widePieces 17).take 1)) = true := by decide +kernel
theorem wide_slice18_0 : cellLanes 138 5 14 79 (wideSlice 0 18 ((widePieces 18).take 2)) = true := by decide +kernel
theorem wide_slice19_0 : cellLanes 146 5 15 83 (wideSlice 0 19 ((widePieces 19).take 1)) = true := by decide +kernel
theorem wide_slice20_0 : cellLanes 146 5 15 83 (wideSlice 0 20 ((widePieces 20).take 1)) = true := by decide +kernel
theorem wide_slice21_0 : cellLanes 146 5 15 83 (wideSlice 0 21 ((widePieces 21).take 1)) = true := by decide +kernel
theorem wide_slice22_0 : cellLanes 146 5 15 83 (wideSlice 0 22 ((widePieces 22).take 1)) = true := by decide +kernel
theorem wide_slice23_0 : cellLanes 146 5 15 83 (wideSlice 0 23 ((widePieces 23).take 1)) = true := by decide +kernel
theorem wide_slice24_0 : cellLanes 138 5 14 79 (wideSlice 0 24 ((widePieces 24).take 1)) = true := by decide +kernel
theorem wide_slice25_0 : cellLanes 138 5 14 79 (wideSlice 0 25 ((widePieces 25).take 1)) = true := by decide +kernel
theorem wide_slice26_0 : cellLanes 138 5 14 79 (wideSlice 0 26 ((widePieces 26).take 1)) = true := by decide +kernel
theorem wide_slice27_0 : cellLanes 146 5 15 83 (wideSlice 0 27 ((widePieces 27).take 1)) = true := by decide +kernel
theorem wide_slice28_0 : cellLanes 146 5 15 83 (wideSlice 0 28 ((widePieces 28).take 1)) = true := by decide +kernel
theorem wide_slice29_0 : cellLanes 146 5 15 83 (wideSlice 0 29 ((widePieces 29).take 1)) = true := by decide +kernel
theorem wide_slice30_0 : cellLanes 146 5 15 83 (wideSlice 0 30 ((widePieces 30).take 1)) = true := by decide +kernel
theorem wide_slice31_0 : cellLanes 146 5 15 83 (wideSlice 0 31 ((widePieces 31).take 1)) = true := by decide +kernel
theorem wide_slice32_0 : cellLanes 138 5 14 79 (wideSlice 0 32 ((widePieces 32).take 1)) = true := by decide +kernel
theorem wide_slice33_0 : cellLanes 138 5 14 79 (wideSlice 0 33 ((widePieces 33).take 1)) = true := by decide +kernel
theorem wide_slice34_0 : cellLanes 138 5 14 79 (wideSlice 0 34 ((widePieces 34).take 2)) = true := by decide +kernel

end AsIf.I0e
