import AsIf.MathCore.TrigammaPoint
import AsIf.MathCore.TrigammaSlices

/-! Sweeps of `trigammaf` from -2^23 to -1/2, part 19, and the listed inputs. A script wrote this file. -/

namespace AsIf.Trigamma
open Digamma (Marks Tree unitN unitS byValue)

set_option Elab.async false
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000

def lane3_8Cuts : Marks := [([], []),
  ([], [(1482416, 1093172569, 5), (1516988, 1092669673, 3), (1554897, 1092404559, 1)]),
  ([(6, .cols .cell (.cols .cell .cell))], [(2596026, 1092444225, 1)]),
  ([], [(3598219, 1092885663, 4)]),
  ([], [(4634576, 1093082797, 5)]),
  ([], [(5712814, 1092683693, 3)]),
  ([], []),
  ([], [(7822326, 1092579351, 2), (7851765, 1092428556, 0)])]

theorem lane3_8Sweep : slices ⟨90, 247, 255, 138, 9, 20, 377, byLoss 113⟩ (poles 90 9) (bulk 90 12 10) (slow 90 13 2) 5 14 9 5 16383 0 8 393216 17
  524288 [(0, 12), (0, 13), (0, 14)] [(14, 8)] [] lane3_8Cuts 0 8 = true :=
  by decide +kernel

theorem lane3_8Table : hardAll true 67 (0) [] = true :=
  by decide +kernel

theorem lane3_8Codes0 : codesOn true 67 (0) 0 9 lane3_8Cuts = true :=
  by decide +kernel

theorem lane3_8Codes : codes true 67 (0) lane3_8Cuts = true :=
  codes_all (n := 9) lane3_8Codes0 (by decide +kernel)

def lane3_9Cuts : Marks := [([], [(623671, 1093338909, 1), (635265, 1093598454, 1)]),
  ([], [(1583453, 1092385220, 7), (1633736, 1092727293, 4), (1634424, 1092735487, 4), (1648764, 1092929608, 3), (1655900, 1093043419, 2)]),
  ([], [(2633494, 1092397811, 7)]),
  ([], [(3704796, 1092505562, 5)]),
  ([], [(4789500, 1092880759, 3)]),
  ([], []),
  ([], []),
  ([], [])]

theorem lane3_9Sweep : slices ⟨90, 247, 255, 138, 9, 20, 377, byLoss 113⟩ (poles 90 9) (bulk 90 12 10) (slow 90 13 2) 5 14 9 5 16383 0 8 524288 17
  655360 [(0, 14)] [(14, 8)] [] lane3_9Cuts 0 8 = true :=
  by decide +kernel

theorem lane3_9Table : hardAll true 67 (0) [] = true :=
  by decide +kernel

theorem lane3_9Codes0 : codesOn true 67 (0) 0 10 lane3_9Cuts = true :=
  by decide +kernel

theorem lane3_9Codes : codes true 67 (0) lane3_9Cuts = true :=
  codes_all (n := 10) lane3_9Codes0 (by decide +kernel)

end AsIf.Trigamma
