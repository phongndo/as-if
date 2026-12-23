import AsIf.MathCore.I0eRuns

namespace AsIf.I0e
open BesselI
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem small_slice101_0 : cellLanes 116 4 15 68 (smallSlice 0 101 ((smallPieces 101).take 1)) = true := by decide +kernel
theorem small_slice101_1 : cellLanes 116 4 15 68 (smallSlice 0 101 (((smallPieces 101).drop 1).take 1)) = true := by decide +kernel
theorem small_slice101_2 : cellLanes 116 4 15 68 (smallSlice 0 101 (((smallPieces 101).drop 2).take 1)) = true := by decide +kernel
theorem small_slice101_3 : cellLanes 116 4 15 68 (smallSlice 0 101 (((smallPieces 101).drop 3).take 1)) = true := by decide +kernel
theorem small_slice101_4 : cellLanes 116 4 15 68 (smallSlice 0 101 (((smallPieces 101).drop 4).take 1)) = true := by decide +kernel
theorem small_slice101_5 : cellLanes 116 4 15 68 (smallSlice 0 101 (((smallPieces 101).drop 5).take 1)) = true := by decide +kernel
theorem small_slice101_6 : cellLanes 116 4 15 68 (smallSlice 0 101 (((smallPieces 101).drop 6).take 1)) = true := by decide +kernel
theorem small_slice101_7 : cellLanes 116 4 15 68 (smallSlice 0 101 (((smallPieces 101).drop 7).take 5)) = true := by decide +kernel
theorem small_slice102_0 : cellLanes 116 4 15 68 (smallSlice 0 102 ((smallPieces 102).take 3)) = true := by decide +kernel
theorem small_slice102_1 : cellLanes 116 4 15 68 (smallSlice 0 102 (((smallPieces 102).drop 3).take 1)) = true := by decide +kernel
theorem small_slice102_2 : cellLanes 116 4 15 68 (smallSlice 0 102 (((smallPieces 102).drop 4).take 1)) = true := by decide +kernel
theorem small_slice102_3 : cellLanes 116 4 15 68 (smallSlice 0 102 (((smallPieces 102).drop 5).take 1)) = true := by decide +kernel
theorem small_slice102_4 : cellLanes 116 4 15 68 (smallSlice 0 102 (((smallPieces 102).drop 6).take 1)) = true := by decide +kernel
theorem small_slice102_5 : cellLanes 116 4 15 68 (smallSlice 0 102 (((smallPieces 102).drop 7).take 1)) = true := by decide +kernel
theorem small_slice102_6 : cellLanes 116 4 15 68 (smallSlice 0 102 (((smallPieces 102).drop 8).take 1)) = true := by decide +kernel
theorem small_slice102_7 : cellLanes 116 4 15 68 (smallSlice 0 102 (((smallPieces 102).drop 9).take 1)) = true := by decide +kernel
theorem small_slice103_0 : cellLanes 116 4 15 68 (smallSlice 0 103 ((smallPieces 103).take 1)) = true := by decide +kernel
theorem small_slice103_1 : cellLanes 116 4 15 68 (smallSlice 0 103 (((smallPieces 103).drop 1).take 1)) = true := by decide +kernel
theorem small_slice103_2 : cellLanes 116 4 15 68 (smallSlice 0 103 (((smallPieces 103).drop 2).take 1)) = true := by decide +kernel
theorem small_slice103_3 : cellLanes 116 4 15 68 (smallSlice 0 103 (((smallPieces 103).drop 3).take 3)) = true := by decide +kernel
theorem small_slice103_4 : cellLanes 116 4 15 68 (smallSlice 0 103 (((smallPieces 103).drop 6).take 1)) = true := by decide +kernel
theorem small_slice103_5 : cellLanes 116 4 15 68 (smallSlice 0 103 (((smallPieces 103).drop 7).take 1)) = true := by decide +kernel
theorem small_slice103_6 : cellLanes 116 4 15 68 (smallSlice 0 103 (((smallPieces 103).drop 8).take 1)) = true := by decide +kernel
theorem small_slice103_7 : cellLanes 116 4 15 68 (smallSlice 0 103 (((smallPieces 103).drop 9).take 1)) = true := by decide +kernel
theorem small_slice104_0 : cellLanes 116 4 15 68 (smallSlice 0 104 ((smallPieces 104).take 1)) = true := by decide +kernel
theorem small_slice104_1 : cellLanes 116 4 15 68 (smallSlice 0 104 (((smallPieces 104).drop 1).take 1)) = true := by decide +kernel
theorem small_slice104_2 : cellLanes 116 4 15 68 (smallSlice 0 104 (((smallPieces 104).drop 2).take 1)) = true := by decide +kernel
theorem small_slice104_3 : cellLanes 116 4 15 68 (smallSlice 0 104 (((smallPieces 104).drop 3).take 1)) = true := by decide +kernel
theorem small_slice104_4 : cellLanes 116 4 15 68 (smallSlice 0 104 (((smallPieces 104).drop 4).take 1)) = true := by decide +kernel
theorem small_slice104_5 : cellLanes 116 4 15 68 (smallSlice 0 104 (((smallPieces 104).drop 5).take 1)) = true := by decide +kernel
theorem small_slice104_6 : cellLanes 116 4 15 68 (smallSlice 0 104 (((smallPieces 104).drop 6).take 1)) = true := by decide +kernel
theorem small_slice104_7 : cellLanes 116 4 15 68 (smallSlice 0 104 (((smallPieces 104).drop 7).take 1)) = true := by decide +kernel
theorem small_slice105_0 : cellLanes 116 4 15 68 (smallSlice 0 105 ((smallPieces 105).take 1)) = true := by decide +kernel
theorem small_slice105_1 : cellLanes 116 4 15 68 (smallSlice 0 105 (((smallPieces 105).drop 1).take 1)) = true := by decide +kernel
theorem small_slice105_2 : cellLanes 116 4 15 68 (smallSlice 0 105 (((smallPieces 105).drop 2).take 1)) = true := by decide +kernel

end AsIf.I0e
