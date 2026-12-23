import AsIf.MathCore.I1eRuns

namespace AsIf.I1e
open BesselI
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem small_slice100_0 : cellLanes 138 5 14 79 (smallSlice 1 100 ((smallPieces 100).take 1)) = true := by decide +kernel
theorem small_slice100_1 : cellLanes 116 4 15 68 (smallSlice 1 100 (((smallPieces 100).drop 1).take 1)) = true := by decide +kernel
theorem small_slice100_2 : cellLanes 116 4 15 68 (smallSlice 1 100 (((smallPieces 100).drop 2).take 1)) = true := by decide +kernel
theorem small_slice100_3 : cellLanes 116 4 15 68 (smallSlice 1 100 (((smallPieces 100).drop 3).take 1)) = true := by decide +kernel
theorem small_slice100_4 : cellLanes 116 4 15 68 (smallSlice 1 100 (((smallPieces 100).drop 4).take 1)) = true := by decide +kernel
theorem small_slice100_5 : cellLanes 116 4 15 68 (smallSlice 1 100 (((smallPieces 100).drop 5).take 1)) = true := by decide +kernel
theorem small_slice100_6 : cellLanes 116 4 15 68 (smallSlice 1 100 (((smallPieces 100).drop 6).take 1)) = true := by decide +kernel
theorem small_slice100_7 : cellLanes 116 4 15 68 (smallSlice 1 100 (((smallPieces 100).drop 7).take 1)) = true := by decide +kernel
theorem small_slice100_8 : cellLanes 116 4 15 68 (smallSlice 1 100 (((smallPieces 100).drop 8).take 1)) = true := by decide +kernel
theorem small_slice101_0 : cellLanes 138 5 14 79 (smallSlice 1 101 ((smallPieces 101).take 1)) = true := by decide +kernel
theorem small_slice101_1 : cellLanes 116 4 15 68 (smallSlice 1 101 (((smallPieces 101).drop 1).take 1)) = true := by decide +kernel
theorem small_slice101_2 : cellLanes 116 4 15 68 (smallSlice 1 101 (((smallPieces 101).drop 2).take 1)) = true := by decide +kernel
theorem small_slice101_3 : cellLanes 116 4 15 68 (smallSlice 1 101 (((smallPieces 101).drop 3).take 1)) = true := by decide +kernel
theorem small_slice101_4 : cellLanes 116 4 15 68 (smallSlice 1 101 (((smallPieces 101).drop 4).take 1)) = true := by decide +kernel
theorem small_slice101_5 : cellLanes 116 4 15 68 (smallSlice 1 101 (((smallPieces 101).drop 5).take 1)) = true := by decide +kernel
theorem small_slice101_6 : cellLanes 116 4 15 68 (smallSlice 1 101 (((smallPieces 101).drop 6).take 1)) = true := by decide +kernel
theorem small_slice101_7 : cellLanes 116 4 15 68 (smallSlice 1 101 (((smallPieces 101).drop 7).take 1)) = true := by decide +kernel
theorem small_slice101_8 : cellLanes 116 4 15 68 (smallSlice 1 101 (((smallPieces 101).drop 8).take 2)) = true := by decide +kernel
theorem small_slice102_0 : cellLanes 138 5 14 79 (smallSlice 1 102 ((smallPieces 102).take 1)) = true := by decide +kernel
theorem small_slice102_1 : cellLanes 116 4 15 68 (smallSlice 1 102 (((smallPieces 102).drop 1).take 1)) = true := by decide +kernel
theorem small_slice102_2 : cellLanes 116 4 15 68 (smallSlice 1 102 (((smallPieces 102).drop 2).take 1)) = true := by decide +kernel
theorem small_slice102_3 : cellLanes 116 4 15 68 (smallSlice 1 102 (((smallPieces 102).drop 3).take 4)) = true := by decide +kernel
theorem small_slice102_4 : cellLanes 116 4 15 68 (smallSlice 1 102 (((smallPieces 102).drop 7).take 2)) = true := by decide +kernel
theorem small_slice102_5 : cellLanes 116 4 15 68 (smallSlice 1 102 (((smallPieces 102).drop 9).take 1)) = true := by decide +kernel
theorem small_slice102_6 : cellLanes 116 4 15 68 (smallSlice 1 102 (((smallPieces 102).drop 10).take 1)) = true := by decide +kernel
theorem small_slice102_7 : cellLanes 116 4 15 68 (smallSlice 1 102 (((smallPieces 102).drop 11).take 1)) = true := by decide +kernel
theorem small_slice103_0 : cellLanes 138 5 14 79 (smallSlice 1 103 ((smallPieces 103).take 1)) = true := by decide +kernel
theorem small_slice103_1 : cellLanes 116 4 15 68 (smallSlice 1 103 (((smallPieces 103).drop 1).take 1)) = true := by decide +kernel
theorem small_slice103_2 : cellLanes 116 4 15 68 (smallSlice 1 103 (((smallPieces 103).drop 2).take 1)) = true := by decide +kernel
theorem small_slice103_3 : cellLanes 116 4 15 68 (smallSlice 1 103 (((smallPieces 103).drop 3).take 1)) = true := by decide +kernel
theorem small_slice103_4 : cellLanes 116 4 15 68 (smallSlice 1 103 (((smallPieces 103).drop 4).take 1)) = true := by decide +kernel
theorem small_slice103_5 : cellLanes 116 4 15 68 (smallSlice 1 103 (((smallPieces 103).drop 5).take 1)) = true := by decide +kernel
theorem small_slice103_6 : cellLanes 116 4 15 68 (smallSlice 1 103 (((smallPieces 103).drop 6).take 1)) = true := by decide +kernel
theorem small_slice103_7 : cellLanes 116 4 15 68 (smallSlice 1 103 (((smallPieces 103).drop 7).take 1)) = true := by decide +kernel
theorem small_slice103_8 : cellLanes 116 4 15 68 (smallSlice 1 103 (((smallPieces 103).drop 8).take 1)) = true := by decide +kernel
theorem small_slice104_0 : cellLanes 138 5 14 79 (smallSlice 1 104 ((smallPieces 104).take 1)) = true := by decide +kernel
theorem small_slice104_1 : cellLanes 116 4 15 68 (smallSlice 1 104 (((smallPieces 104).drop 1).take 1)) = true := by decide +kernel

end AsIf.I1e
