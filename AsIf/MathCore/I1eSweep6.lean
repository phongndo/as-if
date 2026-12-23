import AsIf.MathCore.I1eRuns

namespace AsIf.I1e
open BesselI
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem small_slice121_5 : cellLanes 116 4 15 68 (smallSlice 1 121 (((smallPieces 121).drop 6).take 1)) = true := by decide +kernel
theorem small_slice121_6 : cellLanes 116 4 15 68 (smallSlice 1 121 (((smallPieces 121).drop 7).take 2)) = true := by decide +kernel
theorem small_slice122_0 : cellLanes 116 4 15 68 (smallSlice 1 122 ((smallPieces 122).take 2)) = true := by decide +kernel
theorem small_slice122_1 : cellLanes 116 4 15 68 (smallSlice 1 122 (((smallPieces 122).drop 2).take 1)) = true := by decide +kernel
theorem small_slice122_2 : cellLanes 116 4 15 68 (smallSlice 1 122 (((smallPieces 122).drop 3).take 1)) = true := by decide +kernel
theorem small_slice122_3 : cellLanes 116 4 15 68 (smallSlice 1 122 (((smallPieces 122).drop 4).take 1)) = true := by decide +kernel
theorem small_slice122_4 : cellLanes 116 4 15 68 (smallSlice 1 122 (((smallPieces 122).drop 5).take 1)) = true := by decide +kernel
theorem small_slice122_5 : cellLanes 116 4 15 68 (smallSlice 1 122 (((smallPieces 122).drop 6).take 1)) = true := by decide +kernel
theorem small_slice122_6 : cellLanes 116 4 15 68 (smallSlice 1 122 (((smallPieces 122).drop 7).take 2)) = true := by decide +kernel
theorem small_slice123_0 : cellLanes 116 4 15 68 (smallSlice 1 123 ((smallPieces 123).take 2)) = true := by decide +kernel
theorem small_slice123_1 : cellLanes 116 4 15 68 (smallSlice 1 123 (((smallPieces 123).drop 2).take 1)) = true := by decide +kernel
theorem small_slice123_2 : cellLanes 116 4 15 68 (smallSlice 1 123 (((smallPieces 123).drop 3).take 1)) = true := by decide +kernel
theorem small_slice123_3 : cellLanes 116 4 15 68 (smallSlice 1 123 (((smallPieces 123).drop 4).take 1)) = true := by decide +kernel
theorem small_slice123_4 : cellLanes 116 4 15 68 (smallSlice 1 123 (((smallPieces 123).drop 5).take 1)) = true := by decide +kernel
theorem small_slice123_5 : cellLanes 116 4 15 68 (smallSlice 1 123 (((smallPieces 123).drop 6).take 1)) = true := by decide +kernel
theorem small_slice123_6 : cellLanes 116 4 15 68 (smallSlice 1 123 (((smallPieces 123).drop 7).take 2)) = true := by decide +kernel
theorem small_slice124_0 : cellLanes 116 4 15 68 (smallSlice 1 124 ((smallPieces 124).take 2)) = true := by decide +kernel
theorem small_slice124_1 : cellLanes 116 4 15 68 (smallSlice 1 124 (((smallPieces 124).drop 2).take 1)) = true := by decide +kernel
theorem small_slice124_2 : cellLanes 116 4 15 68 (smallSlice 1 124 (((smallPieces 124).drop 3).take 1)) = true := by decide +kernel
theorem small_slice124_3 : cellLanes 116 4 15 68 (smallSlice 1 124 (((smallPieces 124).drop 4).take 1)) = true := by decide +kernel
theorem small_slice124_4 : cellLanes 116 4 15 68 (smallSlice 1 124 (((smallPieces 124).drop 5).take 1)) = true := by decide +kernel
theorem small_slice124_5 : cellLanes 116 4 15 68 (smallSlice 1 124 (((smallPieces 124).drop 6).take 1)) = true := by decide +kernel
theorem small_slice124_6 : cellLanes 116 4 15 68 (smallSlice 1 124 (((smallPieces 124).drop 7).take 2)) = true := by decide +kernel
theorem small_slice125_0 : cellLanes 138 5 14 79 (smallSlice 1 125 ((smallPieces 125).take 1)) = true := by decide +kernel
theorem small_slice125_1 : cellLanes 138 5 14 79 (smallSlice 1 125 (((smallPieces 125).drop 1).take 1)) = true := by decide +kernel
theorem small_slice125_2 : cellLanes 138 5 14 79 (smallSlice 1 125 (((smallPieces 125).drop 2).take 2)) = true := by decide +kernel
theorem small_slice125_3 : cellLanes 146 5 15 83 (smallSlice 1 125 (((smallPieces 125).drop 4).take 1)) = true := by decide +kernel
theorem small_slice125_4 : cellLanes 146 5 15 83 (smallSlice 1 125 (((smallPieces 125).drop 5).take 1)) = true := by decide +kernel
theorem small_slice125_5 : cellLanes 146 5 15 83 (smallSlice 1 125 (((smallPieces 125).drop 6).take 1)) = true := by decide +kernel
theorem small_slice125_6 : cellLanes 146 5 15 83 (smallSlice 1 125 (((smallPieces 125).drop 7).take 1)) = true := by decide +kernel
theorem small_slice125_7 : cellLanes 146 5 15 83 (smallSlice 1 125 (((smallPieces 125).drop 8).take 1)) = true := by decide +kernel
theorem small_slice126_0 : cellLanes 146 5 15 83 (smallSlice 1 126 ((smallPieces 126).take 1)) = true := by decide +kernel
theorem small_slice126_1 : cellLanes 146 5 15 83 (smallSlice 1 126 (((smallPieces 126).drop 1).take 1)) = true := by decide +kernel
theorem small_slice126_2 : cellLanes 146 5 15 83 (smallSlice 1 126 (((smallPieces 126).drop 2).take 1)) = true := by decide +kernel

end AsIf.I1e
